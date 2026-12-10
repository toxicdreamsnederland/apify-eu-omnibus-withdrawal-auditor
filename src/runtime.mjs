/**
 * Self-contained Apify Cloud / Local Dual-Mode Runtime + IP-Pinned SSRF/DNS/Stream Guard.
 * Pins validated public IPs onto sockets, decodes embedded IPv4-in-IPv6 forms,
 * enforces per-item & run wall-clock deadlines, and pushes results on confirmed charges.
 */
import dns from 'node:dns/promises';
import http from 'node:http';
import https from 'node:https';
import net from 'node:net';
import fs from 'node:fs';
import path from 'node:path';

function parseIpv6Groups(rawIp) {
  const ip = String(rawIp || '').trim().toLowerCase().split('%')[0];
  if (!ip.includes(':')) return null;
  const halves = ip.split('::');
  if (halves.length > 2) return null;

  const parsePart = (part) => {
    if (!part) return [];
    const tokens = part.split(':');
    const out = [];
    for (let i = 0; i < tokens.length; i++) {
      const tok = tokens[i];
      if (tok.includes('.') && i === tokens.length - 1) {
        const oct = tok.split('.').map(Number);
        if (oct.length !== 4 || oct.some((n) => !Number.isInteger(n) || n < 0 || n > 255)) return null;
        out.push((oct[0] << 8) | oct[1], (oct[2] << 8) | oct[3]);
      } else {
        if (!/^[0-9a-f]{1,4}$/i.test(tok)) return null;
        out.push(parseInt(tok, 16));
      }
    }
    return out;
  };

  const left = parsePart(halves[0]);
  const right = halves.length === 2 ? parsePart(halves[1]) : [];
  if (!left || !right) return null;

  if (halves.length === 1) {
    return left.length === 8 ? left : null;
  }
  const missing = 8 - (left.length + right.length);
  if (missing < 1) return null;
  return [...left, ...Array(missing).fill(0), ...right];
}

function groupsToIpv4(hi16, lo16) {
  return `${(hi16 >> 8) & 0xff}.${hi16 & 0xff}.${(lo16 >> 8) & 0xff}.${lo16 & 0xff}`;
}

export function isPrivateOrReservedIp(rawIp) {
  let ip = String(rawIp || '').trim().toLowerCase();
  if (!ip) return true;
  if (ip.startsWith('[') && ip.endsWith(']')) ip = ip.slice(1, -1);
  if (ip.includes('%')) ip = ip.split('%')[0];

  if (net.isIPv4(ip)) {
    const parts = ip.split('.').map(Number);
    if (parts.length !== 4 || parts.some((n) => !Number.isInteger(n) || n < 0 || n > 255)) return true;
    const [a, b, c] = parts;
    if (a === 0) return true; // 0.0.0.0/8
    if (a === 10) return true; // 10.0.0.0/8
    if (a === 100 && b >= 64 && b <= 127) return true; // CGNAT 100.64.0.0/10
    if (a === 127) return true; // Loopback 127.0.0.0/8
    if (a === 169 && b === 254) return true; // Link-local & cloud metadata 169.254.0.0/16
    if (a === 172 && b >= 16 && b <= 31) return true; // Private 172.16.0.0/12
    if (a === 192 && b === 0 && (c === 0 || c === 2)) return true; // 192.0.0.0/24 & TEST-NET-1
    if (a === 192 && b === 31 && c === 196) return true; // AS112-v4 192.31.196.0/24
    if (a === 192 && b === 52 && c === 193) return true; // AMT 192.52.193.0/24
    if (a === 192 && b === 88 && c === 99) return true; // 6to4 relay 192.88.99.0/24
    if (a === 192 && b === 175 && c === 48) return true; // AS112 direct delegation 192.175.48.0/24
    if (a === 192 && b === 168) return true; // Private 192.168.0.0/16
    if (a === 198 && (b === 18 || b === 19)) return true; // Benchmarking 198.18.0.0/15
    if (a === 198 && b === 51 && c === 100) return true; // TEST-NET-2 198.51.100.0/24
    if (a === 203 && b === 0 && c === 113) return true; // TEST-NET-3 203.0.113.0/24
    if (a >= 224) return true; // Multicast & Reserved 224.0.0.0/4+
    return false;
  }

  const g = parseIpv6Groups(ip);
  if (!g) return true;
  if (g.every((x) => x === 0)) return true; // :: unspecified
  if (g[0] === 0 && g[1] === 0 && g[2] === 0 && g[3] === 0 && g[4] === 0 && g[5] === 0 && g[6] === 0 && g[7] === 1) return true; // ::1

  if ((g[0] & 0xffc0) === 0xfe80) return true; // fe80::/10 link-local
  if ((g[0] & 0xffc0) === 0xfec0) return true; // fec0::/10 deprecated site-local
  if ((g[0] & 0xfe00) === 0xfc00) return true; // fc00::/7 ULA
  if ((g[0] & 0xff00) === 0xff00) return true; // ff00::/8 multicast
  if (g[0] === 0x2001 && (g[1] & 0xfe00) === 0) return true; // 2001::/23 IETF protocol assignments (0x0000-0x01ff, includes Teredo, benchmarking, ORCHID)
  if (g[0] === 0x2001 && g[1] === 0x0db8) return true; // 2001:db8::/32 documentation
  if (g[0] === 0x3fff && g[1] < 0x1000) return true; // 3fff::/20 RFC 9637 documentation
  if (g[0] === 0x5f00) return true; // 5f00::/16 SRv6 SIDs
  if (g[0] === 0x0100 && g[1] === 0 && g[2] === 0 && g[3] === 0) return true; // 100::/64 discard

  // IPv4-mapped ::ffff:0:0/96 (both dotted and normalized hex like ::ffff:7f00:1)
  if (g[0] === 0 && g[1] === 0 && g[2] === 0 && g[3] === 0 && g[4] === 0 && g[5] === 0xffff) {
    return isPrivateOrReservedIp(groupsToIpv4(g[6], g[7]));
  }
  // IPv4-compatible ::/96 (hex like ::7f00:1)
  if (g[0] === 0 && g[1] === 0 && g[2] === 0 && g[3] === 0 && g[4] === 0 && g[5] === 0) {
    return isPrivateOrReservedIp(groupsToIpv4(g[6], g[7]));
  }
  // IPv4-translated ::ffff:0:0:0/96
  if (g[0] === 0 && g[1] === 0 && g[2] === 0 && g[3] === 0 && g[4] === 0xffff && g[5] === 0) {
    return isPrivateOrReservedIp(groupsToIpv4(g[6], g[7]));
  }
  // NAT64 well-known 64:ff9b::/96 & local-use 64:ff9b:1::/48
  if (g[0] === 0x0064 && g[1] === 0xff9b) {
    if (g[2] === 0x0001) return true;
    if (g[2] === 0 && g[3] === 0 && g[4] === 0 && g[5] === 0) {
      return isPrivateOrReservedIp(groupsToIpv4(g[6], g[7]));
    }
  }
  // Teredo 2001::/32 (tunneling with inverted embedded IPv4)
  if (g[0] === 0x2001 && g[1] === 0x0000) return true;
  // 6to4 2002::/16 (embeds IPv4 in g[1], g[2])
  if (g[0] === 0x2002) {
    return isPrivateOrReservedIp(groupsToIpv4(g[1], g[2]));
  }
  return false;
}

export function isBlockedHost(rawUrl) {
  if (typeof rawUrl !== 'string' || rawUrl.length === 0 || rawUrl.length > 2048) {
    return { blocked: true, reason: 'URL is empty or exceeds 2048 character limit' };
  }
  let u;
  try {
    u = new URL(rawUrl);
  } catch {
    return { blocked: true, reason: 'Invalid URL syntax' };
  }
  if (!['http:', 'https:'].includes(u.protocol)) {
    return { blocked: true, reason: `Unsupported protocol ${u.protocol}` };
  }
  if (u.username || u.password) {
    return { blocked: true, reason: 'URL credentials (userinfo) are blocked' };
  }
  if (u.port && !['80', '443', '8080', '8443'].includes(u.port)) {
    return { blocked: true, reason: `Blocked non-standard web port :${u.port}` };
  }
  const host = u.hostname.toLowerCase().replace(/^\[|\]$/g, '');
  if (!host || host === 'localhost' || host.endsWith('.local') || host.endsWith('.internal') || host.endsWith('.localhost')) {
    return { blocked: true, reason: `Private or local host blocked (${host})` };
  }
  if (net.isIP(host) && isPrivateOrReservedIp(host)) {
    return { blocked: true, reason: `Private/reserved IP literal blocked (${host})` };
  }
  return { blocked: false, url: u.toString(), host };
}

export async function assertPublicUrlAndDns(rawUrl, { customDnsLookup = null, bypassDnsForMockExample = false, dnsTimeoutMs = 3000 } = {}) {
  const hostCheck = isBlockedHost(rawUrl);
  if (hostCheck.blocked) return hostCheck;
  if (net.isIP(hostCheck.host)) return { ...hostCheck, resolvedIps: [hostCheck.host] };

  if (process.env.APIFY_IS_AT_HOME !== '1' && bypassDnsForMockExample && !customDnsLookup && hostCheck.host.endsWith('.example')) {
    return { ...hostCheck, resolvedIps: ['93.184.216.34'] };
  }

  const lookupFn = customDnsLookup || ((h) => dns.lookup(h, { all: true }));
  const effectiveDnsTimeout = Math.max(50, Math.min(3000, Number(dnsTimeoutMs) || 3000));
  let timerId = null;
  let records;
  try {
    records = await Promise.race([
      lookupFn(hostCheck.host),
      new Promise((_, rej) => {
        timerId = setTimeout(() => rej(new Error(`DNS lookup timeout (${effectiveDnsTimeout}ms)`)), effectiveDnsTimeout);
      })
    ]);
  } catch (err) {
    return { blocked: true, reason: `DNS resolution failed for ${hostCheck.host}: ${err.message}` };
  } finally {
    if (timerId) clearTimeout(timerId);
  }

  const ips = Array.isArray(records) ? records.map((r) => (typeof r === 'string' ? r : r?.address)).filter(Boolean) : [];
  if (ips.length === 0) {
    return { blocked: true, reason: `No DNS A/AAAA records found for ${hostCheck.host}` };
  }
  for (const ip of ips) {
    if (isPrivateOrReservedIp(ip)) {
      return { blocked: true, reason: `DNS resolved ${hostCheck.host} to blocked private/reserved IP (${ip})` };
    }
  }
  const orderedIps = [...ips].sort((x, y) => (net.isIPv4(x) ? 0 : 1) - (net.isIPv4(y) ? 0 : 1));
  return { ...hostCheck, resolvedIps: orderedIps };
}

/**
 * Performs an IP-pinned HTTP(S) request via node:http/https so socket connections
 * strictly reuse the already-validated DNS IP (preventing DNS-rebinding TOCTOU).
 */
export function pinnedHttpRequest(targetUrl, pinnedIp, { headers = {}, timeoutMs = 8000, maxBytes = 1_500_000 } = {}) {
  return new Promise((resolve, reject) => {
    const u = new URL(targetUrl);
    const mod = u.protocol === 'https:' ? https : http;
    const family = net.isIP(pinnedIp) || 4;
    let settled = false;
    let req = null;

    const finish = (err, val) => {
      if (settled) return;
      settled = true;
      clearTimeout(wallTimer);
      if (err) return reject(err);
      resolve(val);
    };

    const wallTimer = setTimeout(() => {
      const err = new Error(`Hard wall-clock HTTP deadline exceeded (${timeoutMs}ms)`);
      if (req) req.destroy(err);
      finish(err);
    }, Math.max(10, timeoutMs));

    req = mod.request(
      u,
      {
        method: 'GET',
        headers: { 'Accept-Encoding': 'identity', ...headers },
        agent: false,
        timeout: timeoutMs,
        autoSelectFamily: false,
        lookup: (_hostname, opts, cb) => {
          if (typeof opts === 'function') return opts(null, pinnedIp, family);
          if (opts && opts.all) return cb(null, [{ address: pinnedIp, family }]);
          return cb(null, pinnedIp, family);
        }
      },
      (res) => {
        const status = Number(res.statusCode || 0);
        if (status >= 300 && status < 400) {
          const hdrs = res.headers;
          res.destroy();
          return finish(null, { status, headers: hdrs, bodyText: '' });
        }
        const ct = String(res.headers['content-type'] || '').toLowerCase();
        if (ct && !/(text\/html|application\/xhtml|text\/plain|application\/json|application\/xml|\+xml)/i.test(ct)) {
          res.destroy();
          return finish(new Error(`Unsupported content-type (${ct})`));
        }
        const chunks = [];
        let total = 0;
        res.on('data', (chunk) => {
          total += chunk.byteLength;
          if (total > maxBytes) {
            const err = new Error(`Response body exceeded ${maxBytes} byte cap`);
            res.destroy();
            return finish(err);
          }
          chunks.push(chunk);
        });
        res.on('end', () => {
          finish(null, { status, headers: res.headers, bodyText: Buffer.concat(chunks).toString('utf8') });
        });
        res.on('error', (err) => finish(err));
      }
    );
    req.on('timeout', () => {
      req.destroy(new Error(`HTTP idle timeout after ${timeoutMs}ms`));
    });
    req.on('error', (err) => finish(err));
    req.end();
  });
}

async function readBoundedTextMock(resp, maxBytes) {
  if (resp.body && typeof resp.body.getReader === 'function') {
    const reader = resp.body.getReader();
    const chunks = [];
    let total = 0;
    try {
      while (true) {
        const { done, value } = await reader.read();
        if (done) break;
        total += value.byteLength;
        if (total > maxBytes) {
          await reader.cancel().catch(() => {});
          throw new Error(`Response body exceeded ${maxBytes} byte cap`);
        }
        chunks.push(value);
      }
      return Buffer.concat(chunks).toString('utf8');
    } finally {
      reader.releaseLock();
    }
  }
  const raw = await resp.text();
  if (Buffer.byteLength(raw, 'utf8') > maxBytes) {
    throw new Error(`Response body exceeded ${maxBytes} byte cap`);
  }
  return raw;
}

export async function safePublicFetch(
  rawUrl,
  {
    maxHops = 4,
    maxBytes = 1_500_000,
    totalDeadlineMs = 15000,
    headers = {},
    customFetcher = null,
    customDnsLookup = null
  } = {}
) {
  const deadlineAt = Date.now() + totalDeadlineMs;
  let currentUrl = rawUrl;
  const bypassDnsForMockExample = process.env.APIFY_IS_AT_HOME !== '1' && Boolean(customFetcher);

  for (let hop = 0; hop <= maxHops; hop++) {
    const remainingMs = deadlineAt - Date.now();
    if (remainingMs <= 0) {
      return { blocked: false, status: 0, url: rawUrl, finalUrl: currentUrl, html: '', error: `Per-item deadline (${totalDeadlineMs}ms) exceeded` };
    }

    const check = await assertPublicUrlAndDns(currentUrl, { customDnsLookup, bypassDnsForMockExample, dnsTimeoutMs: Math.min(3000, remainingMs) });
    if (check.blocked) {
      return { blocked: true, error: check.reason, url: currentUrl, finalUrl: currentUrl, status: 0, html: '' };
    }

    const postDnsRemainingMs = Math.max(50, deadlineAt - Date.now());
    const hopTimeout = Math.min(8000, postDnsRemainingMs);
    if (!customFetcher) {
      let resp = null;
      let lastNetErr = null;
      for (const pinnedIp of check.resolvedIps) {
        const rem = deadlineAt - Date.now();
        if (rem <= 200 && lastNetErr) break;
        const perIpTimeout = Math.min(hopTimeout, Math.max(200, rem));
        try {
          resp = await pinnedHttpRequest(check.url, pinnedIp, { headers, timeoutMs: perIpTimeout, maxBytes });
          lastNetErr = null;
          break;
        } catch (err) {
          lastNetErr = err;
          if (/Unsupported content-type|byte cap/i.test(String(err.message || ''))) throw err;
        }
      }
      if (lastNetErr) throw lastNetErr;
      if (resp.status >= 300 && resp.status < 400) {
        const loc = resp.headers?.location;
        if (!loc) return { blocked: false, status: resp.status, url: check.url, finalUrl: check.url, html: '', error: `HTTP ${resp.status} redirect missing Location` };
        if (hop >= maxHops) return { blocked: false, status: resp.status, url: check.url, finalUrl: check.url, html: '', error: `Exceeded max ${maxHops} redirect hops` };
        const nextUrlObj = new URL(Array.isArray(loc) ? loc[0] : loc, check.url);
        if (new URL(check.url).protocol === 'https:' && nextUrlObj.protocol === 'http:') {
          return { blocked: true, status: resp.status, url: check.url, finalUrl: nextUrlObj.toString(), html: '', error: 'HTTPS -> HTTP protocol downgrade redirect blocked' };
        }
        currentUrl = nextUrlObj.toString();
        continue;
      }
      return { blocked: false, status: resp.status, ok: resp.status >= 200 && resp.status < 300, url: check.url, finalUrl: check.url, html: resp.bodyText, error: null };
    }

    let hopTimer = null;
    const resp = await Promise.race([
      customFetcher(check.url, { redirect: 'manual', credentials: 'omit', headers }),
      new Promise((_, rej) => {
        hopTimer = setTimeout(() => rej(new Error(`Hard wall-clock HTTP deadline exceeded (${hopTimeout}ms)`)), hopTimeout);
      })
    ]).finally(() => {
      if (hopTimer) clearTimeout(hopTimer);
    });
    const status = Number(resp.status || 0);
    if (status >= 300 && status < 400) {
      if (resp.body && typeof resp.body.cancel === 'function') await resp.body.cancel().catch(() => {});
      const location = resp.headers?.get ? resp.headers.get('location') : resp.location;
      if (!location) return { blocked: false, status, url: check.url, finalUrl: resp.url || check.url, html: '', error: `HTTP ${status} redirect missing Location` };
      if (hop >= maxHops) return { blocked: false, status, url: check.url, finalUrl: resp.url || check.url, html: '', error: `Exceeded max ${maxHops} redirect hops` };
      const nextUrlObj = new URL(location, check.url);
      if (new URL(check.url).protocol === 'https:' && nextUrlObj.protocol === 'http:') {
        return { blocked: true, status, url: check.url, finalUrl: nextUrlObj.toString(), html: '', error: 'HTTPS -> HTTP protocol downgrade redirect blocked' };
      }
      currentUrl = nextUrlObj.toString();
      continue;
    }

    const resolvedUrl = resp.url || check.url;
    if (resolvedUrl !== check.url) {
      const postCheck = await assertPublicUrlAndDns(resolvedUrl, { customDnsLookup, bypassDnsForMockExample, dnsTimeoutMs: Math.min(3000, Math.max(50, deadlineAt - Date.now())) });
      if (postCheck.blocked) {
        return { blocked: true, error: postCheck.reason, url: check.url, finalUrl: resolvedUrl, status, html: '' };
      }
    }

    const ct = resp.headers?.get ? String(resp.headers.get('content-type') || '').toLowerCase() : '';
    if (ct && !/(text\/html|application\/xhtml|text\/plain|application\/json|application\/xml|\+xml)/i.test(ct)) {
      return { blocked: false, status, url: check.url, finalUrl: resolvedUrl, html: '', error: `Unsupported content-type (${ct})` };
    }

    const html = await readBoundedTextMock(resp, maxBytes);
    return { blocked: false, status, ok: status >= 200 && status < 300, url: check.url, finalUrl: resolvedUrl, html, error: null };
  }

  return { blocked: false, status: 0, url: rawUrl, finalUrl: currentUrl, html: '', error: 'Redirect loop exceeded' };
}

export async function createActorSession(baseDir, { eventPriceUsd = 0 } = {}) {
  const startedAt = Date.now();
  const maxChargeEnv = Number(process.env.ACTOR_MAX_TOTAL_CHARGE_USD || 0);
  const maxTotalChargeUsd = Number.isFinite(maxChargeEnv) && maxChargeEnv > 0 ? maxChargeEnv : Infinity;
  let totalChargedUsd = 0;

  if (process.env.APIFY_IS_AT_HOME === '1') {
    const { Actor } = await import('apify');
    await Actor.init();
    const input = (await Actor.getInput()) || {};
    return {
      mode: 'apify_cloud',
      input,
      hasBudgetFor(count = 1) {
        return totalChargedUsd + Number(count || 1) * Number(eventPriceUsd || 0) <= maxTotalChargeUsd + 1e-9;
      },
      async charge(eventName, count = 1) {
        const deltaUsd = Number(count || 1) * Number(eventPriceUsd || 0);
        if (totalChargedUsd + deltaUsd > maxTotalChargeUsd + 1e-9) {
          return { charged: false, chargedCount: 0, eventChargeLimitReached: true };
        }
        const res = await Actor.charge({ eventName, count });
        const chargedCount = Number(res?.chargedCount ?? 0);
        totalChargedUsd += chargedCount * Number(eventPriceUsd || 0);
        if (chargedCount === 0 && !res?.eventChargeLimitReached) {
          const cm = typeof Actor.getChargingManager === 'function' ? Actor.getChargingManager() : null;
          const isPpe = cm?.getPricingInfo ? Boolean(cm.getPricingInfo()?.isPayPerEvent) : true;
          if (!isPpe) {
            return { charged: true, chargedCount: 0, unbilledTestRun: true, eventChargeLimitReached: false };
          }
        }
        return {
          charged: chargedCount > 0,
          chargedCount,
          eventChargeLimitReached: Boolean(res?.eventChargeLimitReached)
        };
      },
      async pushData(item) {
        return Actor.pushData(item);
      },
      async exit(meta = {}) {
        await Actor.setValue('RUN_METRICS', {
          ...meta,
          totalChargedUsd: Number(totalChargedUsd.toFixed(6)),
          durationMs: Date.now() - startedAt,
          peakRssMb: Math.round(process.memoryUsage().rss / (1024 * 1024))
        });
        if (meta.failed) {
          await Actor.fail(meta.error || 'Actor execution failed');
          return;
        }
        await Actor.exit();
      }
    };
  }

  let input = {};
  if (process.env.APIFY_INPUT_JSON) {
    input = JSON.parse(process.env.APIFY_INPUT_JSON);
  } else {
    const inputPath = path.join(baseDir, 'storage', 'key_value_stores', 'default', 'INPUT.json');
    if (fs.existsSync(inputPath)) {
      input = JSON.parse(fs.readFileSync(inputPath, 'utf8'));
    }
  }

  const chargedEvents = {};
  const dataset = [];
  return {
    mode: 'local_deterministic',
    input,
    hasBudgetFor(count = 1) {
      return totalChargedUsd + Number(count || 1) * Number(eventPriceUsd || 0) <= maxTotalChargeUsd + 1e-9;
    },
    async charge(eventName, count = 1) {
      const deltaUsd = Number(count || 1) * Number(eventPriceUsd || 0);
      if (totalChargedUsd + deltaUsd > maxTotalChargeUsd + 1e-9) {
        return { charged: false, chargedCount: 0, eventChargeLimitReached: true };
      }
      totalChargedUsd += deltaUsd;
      const n = Number(count || 1);
      chargedEvents[eventName] = (chargedEvents[eventName] || 0) + n;
      return { charged: true, chargedCount: n, eventChargeLimitReached: false, eventName };
    },
    async pushData(item) {
      dataset.push(item);
    },
    async exit(meta = {}) {
      const dsDir = path.join(baseDir, 'storage', 'datasets', 'default');
      fs.mkdirSync(dsDir, { recursive: true });
      fs.writeFileSync(path.join(dsDir, '000000001.json'), JSON.stringify(dataset, null, 2), 'utf8');
      const metrics = {
        ...meta,
        chargedEvents,
        totalChargedUsd: Number(totalChargedUsd.toFixed(6)),
        itemsCount: dataset.length,
        durationMs: Math.max(1, Date.now() - startedAt),
        peakRssMb: Math.round(process.memoryUsage().rss / (1024 * 1024))
      };
      fs.writeFileSync(path.join(dsDir, '_run_metrics.json'), JSON.stringify(metrics, null, 2), 'utf8');
      return { dataset, metrics };
    }
  };
}
