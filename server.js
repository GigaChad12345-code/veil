#!/usr/bin/env node
/**
 * Veil: a private, loopback-only web proxy with a minimal browser front end.
 * Node.js 18+, no dependencies. Writes nothing to disk and logs nothing.
 *
 *   node server.js               serve on http://127.0.0.1:8765
 *   node server.js --port 8800   use another port
 *   node server.js --no-js       render pages with scripts disabled
 *   node server.js --open        also open the start page
 *
 * Keep index.html in the same folder as this file.
 * Address format: /p/<http|https>/<host[:port]>/<path>?<query>
 */

'use strict';

const fs = require('fs');
const http = require('http');
const https = require('https');
const net = require('net');
const dns = require('dns').promises;
const zlib = require('zlib');
const { join } = require('path');
const { spawn } = require('child_process');
const { promisify } = require('util');

const gunzip = promisify(zlib.gunzip);

const TIMEOUT_MS = 15000;
const MAX_PAGE = 20 * 1024 * 1024;
const MAX_UPLOAD = 2 * 1024 * 1024;
const ALLOWED_PORTS = new Set([80, 443, 8080, 8443]);
const DEFAULT_PORT = { http: 80, https: 443 };
const REDIRECTS = new Set([301, 302, 303, 307, 308]);
const XML_TYPES = new Set(['image/svg+xml', 'application/xml', 'text/xml']);
const UA = 'Mozilla/5.0 (X11; Linux x86_64; rv:128.0) Gecko/20100101 Firefox/128.0';
const ACCEPT = 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8';
const HOST_RE = /^[a-z0-9_-]+(?:\.[a-z0-9_-]+)*$/;
const PROXY_RE = /^\/p\/(https?)\/([a-z0-9_.-]+(?::\d{1,5})?)(\/.*)?/i;
const BAD_CHARS_RE = /[\s\x00-\x1f\x7f]/;
const TOO_LARGE = 'That page is too large for Veil.';
const UNREACHABLE = "Couldn't reach that site.";

// Trackers and ad networks. Requests to them are answered with 204 and counted.
const TRACKERS = [
  'google-analytics.com', 'googletagmanager.com', 'doubleclick.net',
  'googlesyndication.com', 'googleadservices.com', 'facebook.net',
  'hotjar.com', 'segment.io', 'segment.com', 'mixpanel.com',
  'amplitude.com', 'scorecardresearch.com', 'quantserve.com', 'criteo.com',
  'criteo.net', 'taboola.com', 'outbrain.com', 'adnxs.com', 'chartbeat.com',
  'clarity.ms', 'bat.bing.com', 'newrelic.com', 'nr-data.net', 'branch.io',
  'appsflyer.com', 'adsrvr.org',
];

const SECURITY_HEADERS = {
  'X-Content-Type-Options': 'nosniff',
  'Referrer-Policy': 'no-referrer',
  'X-Frame-Options': 'DENY',
  'Cross-Origin-Resource-Policy': 'same-origin',
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Permissions-Policy':
    'camera=(), microphone=(), geolocation=(), payment=(), usb=(), serial=(), ' +
    'bluetooth=(), hid=(), midi=(), magnetometer=(), gyroscope=(), accelerometer=(), display-capture=()',
  'Cache-Control': 'no-store',
};
// Upstream response headers that survive. Everything else is dropped (whitelist).
const KEEP_HEADERS = ['content-disposition', 'content-language'];

const CSP_PAGE =
  "default-src 'none'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; " +
  "img-src 'self' data: blob:; font-src 'self' data:; media-src 'self' blob:; " +
  "connect-src 'self'; frame-src 'self'; child-src 'self' blob:; worker-src 'self' blob:; " +
  "manifest-src 'self'; form-action 'self'; base-uri 'none'; object-src 'none'; " +
  "frame-ancestors 'none'";
const CSP_PAGE_NOJS = CSP_PAGE.replace("script-src 'self' 'unsafe-inline'", "script-src 'none'");
const CSP_INERT = "default-src 'none'; style-src 'unsafe-inline'; sandbox";
const CSP_START =
  "default-src 'none'; style-src 'unsafe-inline'; form-action 'self'; " +
  "base-uri 'none'; frame-ancestors 'none'";

const URL_ATTRS = new Set([
  'href', 'src', 'action', 'formaction', 'poster', 'background', 'xlink:href',
  'data-src', 'data-href', 'data-original', 'data-lazy-src',
]);
const SRCSET_ATTRS = new Set(['srcset', 'data-srcset', 'imagesrcset']);
const DROP_ATTRS = new Set(['integrity', 'ping']); // SRI breaks once URLs change; ping is a tracker
const SKIP_URL_RE = /^(javascript:|data:|mailto:|tel:|sms:|blob:|about:)/i;

const TAG_RE = /<[a-zA-Z][^>]*>/g;
const ATTR_RE = /(?<![\w:-])([\w:-]+)(\s*=\s*)("[^"]*"|'[^']*'|[^\s"'<>`]+)/g;
const BLOCK_RE = /<(script|style)\b[^>]*>[\s\S]*?<\/\1\s*>/gi;
const BASE_RE = /<base\b[^>]*>/gi;
const STRIP_META_RE =
  /<meta\b[^>]*(?:http-equiv|name)\s*=\s*["']?(?:content-security-policy|referrer)[^>]*>/gi;
const META_URL_RE = /(url\s*=\s*)([^"'\s;>]+)/gi;
const CSS_URL_RE = /url\(\s*(['"]?)(.*?)\1\s*\)/gis;
const CSS_IMPORT_RE = /@import\s+(['"])(.+?)\1/gi;

const NAMED_ENTITIES = new Map([
  ['amp', '&'], ['lt', '<'], ['gt', '>'], ['quot', '"'], ['apos', "'"], ['nbsp', ' '],
]);

const BANNER_CSS =
  '#veil-bar{position:fixed;left:50%;bottom:14px;transform:translateX(-50%);z-index:2147483647;' +
  'display:flex;align-items:center;gap:10px;max-width:calc(100vw - 32px);padding:5px;' +
  'background:rgba(14,15,18,.86);-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px);' +
  'color:#c9ccd4;border:1px solid rgba(255,255,255,.08);border-radius:999px;' +
  'box-shadow:0 8px 28px rgba(0,0,0,.35);font:12px/1 system-ui,-apple-system,sans-serif;white-space:nowrap}' +
  '#veil-bar a{display:grid;place-items:center;width:24px;height:24px;border-radius:50%;' +
  'background:rgba(255,255,255,.07);color:#c9ccd4;text-decoration:none}' +
  '#veil-bar .veil-host{max-width:42vw;overflow:hidden;text-overflow:ellipsis;padding:0 4px}' +
  '#veil-bar .veil-n{padding:0 10px 0 4px;color:#7ee2a8;font-variant-numeric:tabular-nums}';

// Injected into every proxied HTML page before any site script runs. Storage is
// memory-only per page load, cookies and service workers are disabled, and
// dynamically created URLs are routed back through the proxy.
const SHIM = String.raw`(function () {
  var BASE = __BASE__;
  var PROXIED = /^\/p\/https?\//;

  function px(u) {
    try {
      var s = String(u);
      if (PROXIED.test(s) || s.charAt(0) === '#') return s;
      var a = new URL(s, BASE);
      if ((a.protocol !== 'http:' && a.protocol !== 'https:') || a.username || a.password ||
          a.hostname.indexOf(':') !== -1) return s;
      return '/p/' + a.protocol.slice(0, -1) + '/' + a.hostname +
             (a.port ? ':' + a.port : '') + a.pathname + a.search + a.hash;
    } catch (e) { return u; }
  }

  function memoryStore() {
    var m = Object.create(null);
    return {
      get length() { return Object.keys(m).length; },
      key: function (i) { var k = Object.keys(m); return i < k.length ? k[i] : null; },
      getItem: function (k) { k = String(k); return k in m ? m[k] : null; },
      setItem: function (k, v) { m[String(k)] = String(v); },
      removeItem: function (k) { delete m[String(k)]; },
      clear: function () { m = Object.create(null); }
    };
  }
  ['localStorage', 'sessionStorage'].forEach(function (n) {
    try { Object.defineProperty(window, n, { value: memoryStore(), configurable: true }); } catch (e) {}
  });
  ['indexedDB', 'caches'].forEach(function (n) {
    try { Object.defineProperty(window, n, { value: undefined, configurable: true }); } catch (e) {}
  });
  try {
    Object.defineProperty(Document.prototype, 'cookie', {
      configurable: true, get: function () { return ''; }, set: function () {}
    });
  } catch (e) {}
  try {
    if (navigator.serviceWorker) Object.defineProperty(navigator.serviceWorker, 'register', {
      value: function () { return Promise.reject(new Error('Service workers are disabled by Veil')); }
    });
  } catch (e) {}
  try { navigator.sendBeacon = function () { return true; }; } catch (e) {}

  var nativeFetch = window.fetch;
  if (nativeFetch) window.fetch = function (input, init) {
    if (typeof input === 'string' || input instanceof URL) input = px(input);
    else if (input && typeof input.url === 'string') input = new Request(px(input.url), input);
    return nativeFetch.call(window, input, init);
  };
  var nativeOpen = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function (method, url) {
    var args = Array.prototype.slice.call(arguments);
    if (args.length > 1) args[1] = px(args[1]);
    return nativeOpen.apply(this, args);
  };

  function navWrap(fn) {
    return function (state, title, url) {
      if (url != null) {
        try { var up = new URL(String(url), BASE); BASE = up.href; url = px(up.href); } catch (e) {}
      }
      return fn.call(history, state, title, url);
    };
  }
  history.pushState = navWrap(history.pushState);
  history.replaceState = navWrap(history.replaceState);

  function guard(ctor, prop) {
    if (!ctor) return;
    var d = Object.getOwnPropertyDescriptor(ctor.prototype, prop);
    if (!d || !d.set) return;
    Object.defineProperty(ctor.prototype, prop, {
      configurable: true, enumerable: d.enumerable, get: d.get,
      set: function (v) { d.set.call(this, px(v)); }
    });
  }
  [['HTMLImageElement', 'src'], ['HTMLScriptElement', 'src'], ['HTMLIFrameElement', 'src'],
   ['HTMLSourceElement', 'src'], ['HTMLMediaElement', 'src'], ['HTMLLinkElement', 'href'],
   ['HTMLAnchorElement', 'href'], ['HTMLFormElement', 'action']].forEach(function (p) {
    try { guard(window[p[0]], p[1]); } catch (e) {}
  });
  var nativeSet = Element.prototype.setAttribute;
  Element.prototype.setAttribute = function (name, value) {
    if (/^(src|href|action|poster)$/i.test(String(name))) value = px(value);
    return nativeSet.call(this, name, value);
  };
})();`;

const state = {
  index: '',
  noJs: false,
  allowedHosts: new Set(),
  allowedOrigins: new Set(),
};

class ProxyError extends Error {
  constructor(status, message) {
    super(message);
    this.status = status;
  }
}

// ---------------------------------------------------------------- addressing

function isTracker(host) {
  return TRACKERS.some(t => host === t || host.endsWith('.' + t));
}

/** Map an absolute upstream URL onto Veil's /p/ address space (null if unsupported). */
function toProxy(absolute, stats) {
  let url;
  try {
    url = new URL(absolute);
  } catch {
    return null;
  }
  if (url.protocol !== 'http:' && url.protocol !== 'https:') return null;
  if (!url.hostname || url.username || url.password) return null;
  const host = url.hostname; // already lowercased and punycoded by URL
  if (host.includes(':')) return null; // IPv6 literals are not proxied
  if (stats && isTracker(host)) stats.blocked++;
  const scheme = url.protocol.slice(0, -1);
  const netloc = url.port ? `${host}:${url.port}` : host; // URL drops default ports
  return `/p/${scheme}/${netloc}${url.pathname}${url.search}`;
}

function splitHost(hostport, scheme) {
  const i = hostport.indexOf(':');
  const host = (i === -1 ? hostport : hostport.slice(0, i)).toLowerCase();
  const portText = i === -1 ? '' : hostport.slice(i + 1);
  const port = portText ? Number(portText) : DEFAULT_PORT[scheme];
  if (!ALLOWED_PORTS.has(port)) throw new ProxyError(403, `Port ${port} isn't allowed.`);
  if (host.length > 253 || !HOST_RE.test(host)) throw new ProxyError(400, 'That address is malformed.');
  if (host === 'localhost' || /\.(localhost|local|internal|home\.arpa)$/.test(host)) {
    throw new ProxyError(403, 'Local addresses are blocked.');
  }
  return { host, port };
}

/** Turn what the person typed into a URL: an address, or a search. */
function normalize(text) {
  const t = text.trim();
  if (!t) return null;
  if (/^https?:\/\//i.test(t)) return t;
  if (!/\s/.test(t) && t.includes('.') && !t.startsWith('.')) return `https://${t}`;
  return `https://html.duckduckgo.com/html/?${new URLSearchParams({ q: t })}`;
}

// ---------------------------------------------------------------- rewriting

function escapeHtml(s) {
  return s.replace(/[&<>"']/g, c => {
    switch (c) {
      case '&': return '&amp;';
      case '<': return '&lt;';
      case '>': return '&gt;';
      case '"': return '&quot;';
      default: return '&#x27;';
    }
  });
}

function unescapeHtml(s) {
  return s.replace(/&(#[xX][0-9a-fA-F]+|#[0-9]+|[a-zA-Z]+);?/g, (m, e) => {
    if (e[0] === '#') {
      const cp = e[1].toLowerCase() === 'x' ? parseInt(e.slice(2), 16) : parseInt(e.slice(1), 10);
      return cp > 0 && cp <= 0x10ffff ? String.fromCodePoint(cp) : m;
    }
    const named = NAMED_ENTITIES.get(e.toLowerCase());
    return named === undefined ? m : named;
  });
}

/** Rewrite one URL reference against a base. Returns the original value if it can't be proxied. */
function px(value, base, stats) {
  const v = value.trim();
  if (!v || v[0] === '#' || SKIP_URL_RE.test(v)) return value;
  let absolute;
  try {
    absolute = new URL(v, base).href;
  } catch {
    return value;
  }
  return toProxy(absolute, stats) || value;
}

function pxSrcset(value, base, stats) {
  return value
    .trim()
    .split(/\s*,\s+/)
    .map(c => c.trim())
    .filter(Boolean)
    .map(candidate => {
      const i = candidate.search(/\s/);
      const url = i === -1 ? candidate : candidate.slice(0, i);
      const rest = i === -1 ? '' : candidate.slice(i).trim();
      return px(url, base, stats) + (rest ? ' ' + rest : '');
    })
    .join(', ');
}

function pxCss(text, base, stats) {
  return text
    .replace(CSS_URL_RE, (_, q, u) => `url(${q}${px(u, base, stats)}${q})`)
    .replace(CSS_IMPORT_RE, (_, q, u) => `@import ${q}${px(u, base, stats)}${q}`);
}

function rewriteAttr(whole, name0, eq, raw, base, stats) {
  const name = name0.toLowerCase();
  if (DROP_ATTRS.has(name)) return '';
  if (!URL_ATTRS.has(name) && !SRCSET_ATTRS.has(name) && name !== 'style') return whole;
  const q = raw[0] === '"' || raw[0] === "'" ? raw[0] : '';
  const value = unescapeHtml(q ? raw.slice(1, -1) : raw);
  let next;
  if (name === 'style') next = pxCss(value, base, stats);
  else if (SRCSET_ATTRS.has(name)) next = pxSrcset(value, base, stats);
  else next = px(value, base, stats);
  if (next === value) return whole;
  return `${name0}${eq}${q}${escapeHtml(next)}${q}`;
}

function rewriteAttrs(text, base, stats) {
  return text.replace(ATTR_RE, (w, n, e, r) => rewriteAttr(w, n, e, r, base, stats));
}

function rewriteMarkup(text, base, stats) {
  return text.replace(TAG_RE, tag => {
    let t = tag;
    if (t.slice(0, 5).toLowerCase() === '<meta' && t.toLowerCase().includes('refresh')) {
      t = t.replace(META_URL_RE, (_, pre, u) => pre + px(u, base, stats));
    }
    return rewriteAttrs(t, base, stats);
  });
}

function rewriteBlock(block, tagName, base, stats) {
  const cut = block.indexOf('>') + 1;
  const open = rewriteAttrs(block.slice(0, cut), base, stats);
  const body = tagName === 'style' ? pxCss(block.slice(cut), base, stats) : block.slice(cut);
  return open + body;
}

function banner(base, stats) {
  const u = new URL(base);
  let where = u.hostname + u.pathname;
  if (where.length > 64) where = where.slice(0, 63) + '…';
  const n = stats.blocked;
  const note = `${n} tracker${n === 1 ? '' : 's'} blocked`;
  return (
    '<div id="veil-bar">' +
    '<a href="/" title="Start page">&#8962;</a>' +
    `<span class="veil-host">${escapeHtml(where)}</span>` +
    `<span class="veil-n">${note}</span>` +
    `</div><style>${BANNER_CSS}</style>`
  );
}

function inject(doc, base, stats, js) {
  let head = '<meta charset="utf-8"><meta name="referrer" content="no-referrer">';
  if (js) {
    const baseJson = JSON.stringify(base).replace(/</g, '\\u003c');
    head += `<script>${SHIM.replace('__BASE__', () => baseJson)}</script>`;
  }
  let at = 0;
  const open = /<head\b[^>]*>/i.exec(doc);
  if (open) {
    at = open.index + open[0].length;
  } else {
    const doctype = /^\s*<!doctype[^>]*>/i.exec(doc);
    if (doctype) at = doctype[0].length;
  }
  const result = doc.slice(0, at) + head + doc.slice(at);
  let end = -1;
  for (const m of result.matchAll(/<\/body>/gi)) end = m.index;
  const bar = banner(base, stats);
  return end === -1 ? result + bar : result.slice(0, end) + bar + result.slice(end);
}

function rewriteHtml(doc, base, stats, js) {
  doc = doc.replace(BASE_RE, '').replace(STRIP_META_RE, '');
  let out = '';
  let pos = 0;
  for (const m of doc.matchAll(BLOCK_RE)) {
    out += rewriteMarkup(doc.slice(pos, m.index), base, stats);
    out += rewriteBlock(m[0], m[1].toLowerCase(), base, stats);
    pos = m.index + m[0].length;
  }
  out += rewriteMarkup(doc.slice(pos), base, stats);
  return inject(out, base, stats, js);
}

function decodeBody(buf, contentType) {
  const fromHeader = /charset=\s*["']?([\w.:-]+)/i.exec(contentType || '');
  const fromMeta = fromHeader
    ? null
    : /<meta[^>]+charset\s*=\s*["']?\s*([\w.:-]+)/i.exec(buf.subarray(0, 4096).toString('latin1'));
  const label = (fromHeader && fromHeader[1]) || (fromMeta && fromMeta[1]) || 'utf-8';
  try {
    return new TextDecoder(label).decode(buf);
  } catch {
    return new TextDecoder('utf-8').decode(buf);
  }
}

// ---------------------------------------------------------------- network

/** Public-internet check for IPv4. Anything private, reserved, or multicast is refused. */
function isPublicV4(ip) {
  const [a, b, c] = ip.split('.').map(Number);
  if (a === 0 || a === 10 || a === 127 || a >= 224) return false;
  if (a === 100 && b >= 64 && b <= 127) return false; // carrier-grade NAT
  if (a === 169 && b === 254) return false; // link-local
  if (a === 172 && b >= 16 && b <= 31) return false;
  if (a === 192 && ((b === 0 && (c === 0 || c === 2)) || (b === 88 && c === 99) || b === 168)) return false;
  if (a === 198 && (b === 18 || b === 19)) return false;
  if (a === 198 && b === 51 && c === 100) return false;
  if (a === 203 && b === 0 && c === 113) return false;
  return true;
}

/** Expand an IPv6 address into eight 16-bit groups. */
function v6Groups(ip) {
  let s = ip.toLowerCase();
  const dot = s.lastIndexOf('.');
  if (dot !== -1) {
    const colon = s.lastIndexOf(':', dot);
    const [a, b, c, d] = s.slice(colon + 1).split('.').map(Number);
    s = `${s.slice(0, colon + 1)}${((a << 8) | b).toString(16)}:${((c << 8) | d).toString(16)}`;
  }
  const [head, tail] = s.split('::');
  const h = head ? head.split(':') : [];
  const t = tail ? tail.split(':') : [];
  const fill = 8 - h.length - t.length;
  return [...h, ...Array(fill).fill('0'), ...t].map(x => parseInt(x, 16));
}

/** Public-internet check for IPv6: only global unicast (2000::/3), minus documentation, Teredo and 6to4. */
function isPublicV6(ip) {
  const g = v6Groups(ip);
  if (g.slice(0, 5).every(x => x === 0) && g[5] === 0xffff) {
    return isPublicV4(`${g[6] >> 8}.${g[6] & 255}.${g[7] >> 8}.${g[7] & 255}`);
  }
  if (g.every(x => x === 0)) return false; // ::
  if (g.slice(0, 7).every(x => x === 0) && g[7] === 1) return false; // ::1
  if ((g[0] & 0xe000) !== 0x2000) return false; // outside 2000::/3
  if (g[0] === 0x2001 && (g[1] === 0x0db8 || g[1] === 0)) return false; // documentation, Teredo
  if (g[0] === 0x2002) return false; // 6to4
  return true;
}

function isPublic(address) {
  const version = net.isIP(address);
  if (version === 4) return isPublicV4(address);
  if (version === 6) return isPublicV6(address);
  return false;
}

/** Resolve once and refuse unless every address is public. The result is pinned for the connection. */
async function resolvePublic(host) {
  let records;
  try {
    records = await dns.lookup(host, { all: true });
  } catch {
    throw new ProxyError(502, "That host doesn't exist.");
  }
  if (!records.length || !records.every(r => isPublic(r.address))) {
    throw new ProxyError(403, 'Veil only connects to public internet addresses.');
  }
  return records[0];
}

/**
 * One HTTP(S) request to a fixed, already-validated address. The hostname stays real,
 * so SNI and certificate checks use it. Agents are off, so nothing is reused across sites.
 */
function pinnedRequest({ scheme, host, port, target, method, body, address, family, headers }) {
  const outgoing = {
    'User-Agent': UA,
    Accept: headers.accept || ACCEPT,
    'Accept-Language': 'en-US,en;q=0.5',
    'Accept-Encoding': 'gzip, identity',
    DNT: '1',
    'Sec-GPC': '1',
    'Upgrade-Insecure-Requests': '1',
    Connection: 'close',
  };
  if (body) {
    outgoing['Content-Type'] = headers['content-type'] || 'application/x-www-form-urlencoded';
    outgoing['Content-Length'] = body.length;
  }
  const lookup = (_name, options, callback) =>
    options && options.all
      ? callback(null, [{ address, family }])
      : callback(null, address, family);

  return new Promise((resolve, reject) => {
    const client = scheme === 'https' ? https : http;
    const req = client.request(
      {
        hostname: host,
        port,
        path: target,
        method,
        headers: outgoing,
        agent: false,
        lookup,
        timeout: TIMEOUT_MS,
        minVersion: 'TLSv1.2',
      },
      res => {
        const chunks = [];
        let size = 0;
        res.on('data', chunk => {
          size += chunk.length;
          if (size > MAX_PAGE) {
            reject(new ProxyError(413, TOO_LARGE));
            req.destroy();
          } else {
            chunks.push(chunk);
          }
        });
        res.on('end', () => {
          if (size <= MAX_PAGE) {
            resolve({ status: res.statusCode, headers: res.headers, body: Buffer.concat(chunks) });
          }
        });
        res.on('error', () => reject(new ProxyError(502, UNREACHABLE)));
        res.on('aborted', () => reject(new ProxyError(502, UNREACHABLE)));
      }
    );
    req.on('timeout', () => req.destroy(new Error('timeout')));
    req.on('error', () => reject(new ProxyError(502, UNREACHABLE)));
    if (body) req.write(body);
    req.end();
  });
}

async function fetchUpstream({ scheme, host, port, target, method, body, headers }) {
  const { address, family } = await resolvePublic(host);
  const reply = await pinnedRequest({
    scheme, host, port, target, method, body, address, family, headers,
  });
  let payload = reply.body;
  const encoding = (reply.headers['content-encoding'] || '').trim().toLowerCase();
  if (encoding === 'gzip' || encoding === 'x-gzip') {
    if (payload.length > 0) {
      try {
        payload = await gunzip(payload, { maxOutputLength: MAX_PAGE });
      } catch (err) {
        const tooLarge = err.code === 'ERR_BUFFER_TOO_LARGE';
        throw new ProxyError(tooLarge ? 413 : 502, tooLarge ? TOO_LARGE : "Couldn't read that page.");
      }
    }
  } else if (encoding && encoding !== 'identity') {
    throw new ProxyError(502, "The site used an encoding Veil can't read.");
  }
  return { status: reply.status, headers: reply.headers, body: payload };
}

// ---------------------------------------------------------------- server

function errorPage(message) {
  return (
    "<!doctype html><html lang=en><meta charset=utf-8>" +
    "<meta name=viewport content='width=device-width,initial-scale=1'><title>Veil</title>" +
    "<style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#0b0c0e;" +
    "color:#d7d9de;font:15px/1.5 system-ui,sans-serif}main{text-align:center;max-width:460px;padding:0 20px}" +
    "h2{font-weight:500}p{color:#6b7080}a{color:#8fa6ff}</style>" +
    `<main><h2>Can't open this page</h2><p>${escapeHtml(message)}</p>` +
    "<p><a href='/'>Back to start</a></p></main>"
  );
}

function send(res, status, body, ctype, csp, extra = []) {
  const headers = { 'Content-Type': ctype, ...SECURITY_HEADERS };
  if (csp) headers['Content-Security-Policy'] = csp;
  const bodiless = status === 204 || status === 304;
  if (!bodiless) headers['Content-Length'] = Buffer.byteLength(body);
  for (const [k, v] of extra) headers[k] = v;
  res.writeHead(status, headers);
  res.end(bodiless ? undefined : body);
}

/** Only our own origin may talk to us: blocks DNS rebinding and cross-site requests. */
function checkRequest(req) {
  const host = (req.headers.host || '').toLowerCase();
  if (!state.allowedHosts.has(host)) throw new ProxyError(403, 'Veil only answers on your own machine.');
  const origin = req.headers.origin;
  if (origin && !state.allowedOrigins.has(origin)) throw new ProxyError(403, 'Cross-origin request refused.');
  const site = (req.headers['sec-fetch-site'] || '').toLowerCase();
  if (site && site !== 'same-origin' && site !== 'none') throw new ProxyError(403, 'Cross-site request refused.');
}

function readBody(req) {
  if (Number(req.headers['content-length'] || 0) > MAX_UPLOAD) {
    return Promise.reject(new ProxyError(413, 'That upload is too large.'));
  }
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', chunk => {
      size += chunk.length;
      if (size > MAX_UPLOAD) {
        reject(new ProxyError(413, 'That upload is too large.'));
        req.destroy();
      } else {
        chunks.push(chunk);
      }
    });
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', () => reject(new ProxyError(400, 'The upload was interrupted.')));
  });
}

function go(res, search) {
  const text = new URLSearchParams(search).get('q') || '';
  const target = normalize(text);
  const dest = target ? toProxy(target) : null;
  send(res, 303, '', 'text/plain; charset=utf-8', CSP_START, [['Location', dest || '/']]);
}

const titleCase = k => k.split('-').map(s => s[0].toUpperCase() + s.slice(1)).join('-');

async function proxy(req, res, pathname, search) {
  const m = PROXY_RE.exec(pathname);
  if (!m) throw new ProxyError(404, "That isn't a valid Veil address.");
  const scheme = m[1].toLowerCase();
  const { host, port } = splitHost(m[2], scheme);
  const urlPath = m[3] || '/';
  const target = search ? `${urlPath}?${search}` : urlPath;
  if (BAD_CHARS_RE.test(target)) throw new ProxyError(400, 'That address is malformed.');

  if (isTracker(host)) {
    send(res, 204, '', 'text/plain; charset=utf-8', CSP_INERT, [['X-Veil', 'tracker-blocked']]);
    return;
  }

  const body = req.method === 'POST' ? await readBody(req) : null;
  const upstream = await fetchUpstream({
    scheme, host, port, target, method: req.method, body, headers: req.headers,
  });

  let base;
  try {
    base = new URL(`${scheme}://${host}${port === DEFAULT_PORT[scheme] ? '' : `:${port}`}${target}`).href;
  } catch {
    throw new ProxyError(400, 'That address is malformed.');
  }

  const { status, headers, body: payload } = upstream;
  if (REDIRECTS.has(status) && headers.location) {
    let dest = null;
    try {
      dest = toProxy(new URL(headers.location, base).href);
    } catch {
      dest = null;
    }
    if (!dest) throw new ProxyError(502, "The site redirected to an address Veil won't open.");
    send(res, status, '', 'text/plain; charset=utf-8', CSP_INERT, [['Location', dest]]);
    return;
  }

  const extra = KEEP_HEADERS.filter(k => headers[k]).map(k => [titleCase(k), headers[k]]);
  const ctype = headers['content-type'] || 'application/octet-stream';
  const mime = ctype.split(';')[0].trim().toLowerCase();

  if (mime === 'text/html' || mime === 'application/xhtml+xml') {
    const doc = rewriteHtml(decodeBody(payload, ctype), base, { blocked: 0 }, !state.noJs);
    send(res, status, doc, 'text/html; charset=utf-8', state.noJs ? CSP_PAGE_NOJS : CSP_PAGE, extra);
    return;
  }
  if (mime === 'text/css') {
    const css = pxCss(decodeBody(payload, ctype), base, { blocked: 0 });
    send(res, status, css, 'text/css; charset=utf-8', null, extra);
    return;
  }
  // Scripts and images get no CSP: a CSP header on a worker script would break it.
  send(res, status, payload, ctype, XML_TYPES.has(mime) ? CSP_INERT : null, extra);
}

async function handle(req, res) {
  try {
    checkRequest(req);
    if (req.method !== 'GET' && req.method !== 'POST') throw new ProxyError(405, 'Method not allowed here.');
    const raw = req.url || '/';
    const q = raw.indexOf('?');
    const pathname = q === -1 ? raw : raw.slice(0, q);
    const search = q === -1 ? '' : raw.slice(q + 1);

    if (req.method === 'POST' && !pathname.startsWith('/p/')) {
      throw new ProxyError(405, 'Method not allowed here.');
    }
    if (pathname === '/') return send(res, 200, state.index, 'text/html; charset=utf-8', CSP_START);
    if (pathname === '/go') return go(res, search);
    if (pathname.startsWith('/p/')) return await proxy(req, res, pathname, search);
    throw new ProxyError(404, 'Nothing lives at this address.');
  } catch (err) {
    if (res.headersSent) {
      res.destroy();
      return;
    }
    const status = err instanceof ProxyError ? err.status : 500;
    const message = err instanceof ProxyError ? err.message : 'Veil hit an internal error.';
    send(res, status, errorPage(message), 'text/html; charset=utf-8', CSP_START);
  }
}

// ---------------------------------------------------------------- CLI

function parseArgs(argv) {
  const opts = { port: 8800, noJs: false, open: false };
  for (let i = 2; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === '--port') opts.port = Number(argv[++i]);
    else if (arg === '--no-js') opts.noJs = true;
    else if (arg === '--open') opts.open = true;
    else if (arg === '--help' || arg === '-h') {
      console.log('Usage: node server.js [--port N] [--no-js] [--open]');
      process.exit(0);
    } else {
      console.error(`Unknown option: ${arg}`);
      process.exit(2);
    }
  }
  if (!Number.isInteger(opts.port) || opts.port < 1 || opts.port > 65535) {
    console.error('Port must be a number from 1 to 65535.');
    process.exit(2);
  }
  return opts;
}

function openBrowser(url) {
  const [cmd, args] =
    process.platform === 'darwin' ? ['open', [url]]
      : process.platform === 'win32' ? ['cmd', ['/c', 'start', '', url]]
        : ['xdg-open', [url]];
  try {
    const child = spawn(cmd, args, { stdio: 'ignore', detached: true });
    child.on('error', () => {});
    child.unref();
  } catch {
    // No opener available; the URL is printed at startup.
  }
}

function main(argv) {
  const opts = parseArgs(argv);
  try {
    state.index = fs.readFileSync(join(__dirname, 'index.html'), 'utf8');
  } catch {
    console.error('index.html must be in the same folder as server.js.');
    process.exit(1);
  }
  state.noJs = opts.noJs;
  state.allowedHosts = new Set([`127.0.0.1:${opts.port}`, `localhost:${opts.port}`]);
  state.allowedOrigins = new Set([...state.allowedHosts].map(h => `http://${h}`));

  const server = http.createServer((req, res) => {
    handle(req, res);
  });
  server.on('clientError', (err, socket) => {
    socket.end('HTTP/1.1 400 Bad Request\r\n\r\n');
  });
  server.on('error', err => {
    console.error(
      err.code === 'EADDRINUSE'
        ? `Port ${opts.port} is already in use. Try: node server.js --port 8800`
        : `Veil could not start: ${err.message}`
    );
    process.exit(1);
  });
  server.listen(opts.port, '127.0.0.1', () => {
    const url = `http://127.0.0.1:${opts.port}/`;
    console.log(`Veil is running at ${url}  (Ctrl+C to stop)`);
    if (opts.open) openBrowser(url);
  });
}

if (require.main === module) main(process.argv);

module.exports = {
  toProxy, normalize, splitHost, rewriteHtml, pxCss,
  isPublicV4, isPublicV6, pinnedRequest,
};