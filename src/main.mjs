import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createActorSession, safePublicFetch } from './runtime.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ACTOR_ROOT = path.resolve(__dirname, '..');
const HARD_CAP_STORES = 100;
const MAX_CONSECUTIVE_FAILURES = 4;
const MAX_UNCHARGED_FAILURES = 4;
const MAX_RUN_MS = 180_000;
const PER_STORE_DEADLINE_MS = 8_000;
const COVERAGE_NOTE =
  'Automated technical HTML indicator scan on the supplied public URL only (Directive (EU) 2023/2673 applies to B2C distance contracts; authenticated account cancellation flows are not traversed; technical audit only, not formal legal advice).';

const WITHDRAWAL_ACTION_RE =
  /(overeenkomst\s+herroepen|herroepingsknop|herroepingsformulier|withdraw\s+from\s+contract|cancel\s+contract|vertrag\s+widerrufen|widerrufsbutton|exercer\s+(?:votre\s+)?droit\s+de\s+r[eé]tractation|formulaire\s+de\s+r[eé]tractation|annuler\s+ma\s+commande|href=["'][^"'<>]{0,160}\/(herroepen|cancel-contract|widerruf-formular)[^"'<>]{0,80}["'])/i;
const WITHDRAWAL_POLICY_RE =
  /(herroepingsrecht|retourbeleid|right\s+of\s+withdrawal|widerrufsbelehrung|droit\s+de\s+r[eé]tractation|href=["'][^"'<>]{0,160}(herroep|retour|withdraw|widerruf|return-policy|cancellation)[^"'<>]{0,120}["'])/i;
const DISCOUNT_MARKUP_RE =
  /(<(?:del|s)\b[^<>]{0,200}>|line-through|\bwas-price\b|\bcompare-at\b|\bvan-prijs\b|\bstreichpreis\b)/i;
const OMNIBUS_30D_RE =
  /(laagste\s+prijs\s+(?:in\s+de\s+)?(?:afgelopen\s+)?30\s+dag|lowest\s+(?:prior\s+)?price\s+(?:in\s+(?:the\s+)?(?:last|past)\s+)?30\s+day|30[- ]day\s+lowest\s+price|niedrigster\s+gesamtpreis.{0,60}30\s+tag|prix\s+ant[eé]rieur\s+(?:le\s+plus\s+bas\s+)?30\s+jour)/i;
const BOT_CHALLENGE_200_RE =
  /(cf-challenge|__cf_chl_|just\s+a\s+moment\.\.\.|attention\s+required!\s*\|\s*cloudflare|enable\s+javascript\s+and\s+cookies\s+to\s+continue)/i;
const COMPANY_REG_RE = /\b(KvK|HRB|HRA|SIREN|SIRET|Company\s+No\.?|Ondernemingsnummer)\b/i;
const VAT_ID_RE = /\b(NL\d{9}B\d{2}|DE\d{9}|BE0?\d{9}|FR[A-Z0-9]{2}\d{9}|ES[A-Z0-9]\d{7}[A-Z0-9])\b/i;

export function analyzeStorefrontComplianceSignals(html) {
  const slice = String(html || '').slice(0, 250_000);
  const hasElectronicWithdrawalSignal = WITHDRAWAL_ACTION_RE.test(slice);
  const hasWithdrawalPolicyLink = WITHDRAWAL_POLICY_RE.test(slice);
  const discountIndicatorsFound = DISCOUNT_MARKUP_RE.test(slice);
  const hasOmnibusPriorPriceSignal = discountIndicatorsFound ? OMNIBUS_30D_RE.test(slice) : null;
  const hasCompanyRegSignal = COMPANY_REG_RE.test(slice);
  const hasVatIdSignal = VAT_ID_RE.test(slice);

  const gaps = [];
  if (!hasElectronicWithdrawalSignal) gaps.push('MISSING_2023_2673_WITHDRAWAL_FUNCTION');
  if (!hasWithdrawalPolicyLink) gaps.push('MISSING_WITHDRAWAL_POLICY_LINK');
  if (discountIndicatorsFound && hasOmnibusPriorPriceSignal === false) gaps.push('DISCOUNT_WITHOUT_OMNIBUS_30D_REFERENCE');
  if (!hasCompanyRegSignal) gaps.push('MISSING_TRADE_REGISTER_SIGNAL');
  if (!hasVatIdSignal) gaps.push('MISSING_EU_VAT_ID_SIGNAL');

  const complianceIndicatorScore = Math.max(0, 100 - gaps.length * 20);
  return {
    complianceIndicatorScore,
    hasElectronicWithdrawalSignal,
    hasWithdrawalPolicyLink,
    discountIndicatorsFound,
    hasOmnibusPriorPriceSignal,
    hasCompanyRegSignal,
    hasVatIdSignal,
    gaps
  };
}

function unbilledRow({ domain, url, httpStatus = 0, gaps = [], error = null }) {
  return {
    domain,
    url,
    httpStatus,
    billed: false,
    complianceIndicatorScore: 0,
    hasElectronicWithdrawalSignal: false,
    hasWithdrawalPolicyLink: false,
    discountIndicatorsFound: false,
    hasOmnibusPriorPriceSignal: false,
    hasCompanyRegSignal: false,
    hasVatIdSignal: false,
    gaps,
    coverageNote: COVERAGE_NOTE,
    error,
    auditedAt: new Date().toISOString()
  };
}

export async function runActor({ customFetcher = null, customDnsLookup = null } = {}) {
  const session = await createActorSession(ACTOR_ROOT, { eventPriceUsd: 0.035 });
  const runStartedAt = Date.now();
  let processed = 0;
  let consecutiveFailures = 0;
  let totalUnchargedFailures = 0;
  let cap = 25;
  let queueLen = 0;
  let totalUniqueCount = 0;
  let runErr = null;

  try {
    const { storefrontUrls = [], maxStores = 25 } = session.input || {};
    cap = Math.max(1, Math.min(HARD_CAP_STORES, Number(maxStores) || 25));

    const seen = new Set();
    const queue = [];
    for (const raw of Array.isArray(storefrontUrls) ? storefrontUrls : []) {
      if (typeof raw !== 'string' || !raw.trim()) continue;
      const trimmed = raw.trim();
      const candidate = /^[a-z][a-z0-9+.-]*:/i.test(trimmed) ? trimmed : `https://${trimmed}`;
      let normKey = candidate.replace(/\/+$/, '');
      try {
        const u = new URL(candidate);
        normKey = `${u.protocol}//${u.hostname.toLowerCase()}${u.port ? ':' + u.port : ''}${u.pathname.replace(/\/+$/, '') || '/'}${u.search}`;
      } catch {}
      if (seen.has(normKey)) continue;
      seen.add(normKey);
      totalUniqueCount++;
      if (queue.length < cap) {
        queue.push({ raw, candidate, tooLong: candidate.length > 2048 });
      }
    }
    queueLen = queue.length;

    for (const entry of queue) {
      if (Date.now() - runStartedAt > MAX_RUN_MS) break;
      if (!session.hasBudgetFor(1)) break;

      processed++;
      let domainName = entry.raw.slice(0, 120);
      try {
        domainName = new URL(entry.candidate).hostname.toLowerCase();
      } catch {}

      if (entry.tooLong) {
        consecutiveFailures++;
        totalUnchargedFailures++;
        await session.pushData(
          unbilledRow({
            domain: domainName,
            url: entry.candidate.slice(0, 200),
            gaps: ['INVALID_OR_BLOCKED_HOST'],
            error: 'URL exceeds 2048 character cap (rejected, not truncated)'
          })
        );
        if (consecutiveFailures >= MAX_CONSECUTIVE_FAILURES || totalUnchargedFailures >= MAX_UNCHARGED_FAILURES) break;
        continue;
      }

      try {
        const remMs = Math.max(100, MAX_RUN_MS - (Date.now() - runStartedAt));
        const fetchRes = await safePublicFetch(entry.candidate, {
          maxHops: 4,
          maxBytes: 1_500_000,
          totalDeadlineMs: Math.min(PER_STORE_DEADLINE_MS, remMs),
          headers: { 'User-Agent': 'DynoNode-EU-Omnibus-Auditor/1.0 (+https://dynonode.com)' },
          customFetcher,
          customDnsLookup
        });

        if (fetchRes.blocked || fetchRes.error) {
          consecutiveFailures++;
          totalUnchargedFailures++;
          await session.pushData(
            unbilledRow({
              domain: domainName,
              url: fetchRes.finalUrl || entry.candidate,
              httpStatus: fetchRes.status || 0,
              gaps: [fetchRes.blocked ? 'INVALID_OR_BLOCKED_HOST' : 'FETCH_ERROR'],
              error: fetchRes.error
            })
          );
          if (consecutiveFailures >= MAX_CONSECUTIVE_FAILURES || totalUnchargedFailures >= MAX_UNCHARGED_FAILURES) break;
          continue;
        }

        if (!fetchRes.ok) {
          consecutiveFailures++;
          totalUnchargedFailures++;
          await session.pushData(
            unbilledRow({
              domain: domainName,
              url: fetchRes.finalUrl || entry.candidate,
              httpStatus: fetchRes.status || 0,
              gaps: ['HTTP_NON_2XX_UNBILLED'],
              error: `HTTP ${fetchRes.status} (zero charge — non-2xx or bot-challenge response)`
            })
          );
          if (consecutiveFailures >= MAX_CONSECUTIVE_FAILURES || totalUnchargedFailures >= MAX_UNCHARGED_FAILURES) break;
          continue;
        }

        if (BOT_CHALLENGE_200_RE.test(String(fetchRes.html || '').slice(0, 32_000))) {
          consecutiveFailures++;
          totalUnchargedFailures++;
          await session.pushData(
            unbilledRow({
              domain: domainName,
              url: fetchRes.finalUrl || entry.candidate,
              httpStatus: fetchRes.status,
              gaps: ['HTTP_BOT_CHALLENGE_UNBILLED'],
              error: 'WAF / JavaScript bot-challenge interstitial detected on HTTP 2xx (zero charge)'
            })
          );
          if (consecutiveFailures >= MAX_CONSECUTIVE_FAILURES || totalUnchargedFailures >= MAX_UNCHARGED_FAILURES) break;
          continue;
        }

        consecutiveFailures = 0;
        const resolvedDomain = new URL(fetchRes.finalUrl).hostname.toLowerCase();
        const signals = analyzeStorefrontComplianceSignals(fetchRes.html);
        const chargeRes = await session.charge('store-compliance-audited', 1);
        if (chargeRes.charged) {
          await session.pushData({
            domain: resolvedDomain,
            url: fetchRes.finalUrl,
            httpStatus: fetchRes.status,
            billed: !chargeRes.unbilledTestRun,
            ...signals,
            coverageNote: COVERAGE_NOTE,
            error: null,
            auditedAt: new Date().toISOString()
          });
        } else if (!chargeRes.eventChargeLimitReached) {
          await session.pushData(
            unbilledRow({
              domain: resolvedDomain,
              url: fetchRes.finalUrl,
              httpStatus: fetchRes.status,
              gaps: ['CHARGE_DECLINED_UNBILLED'],
              error: 'PPE charge returned 0 without charge limit flag; result unbilled'
            })
          );
        }
        if (chargeRes.eventChargeLimitReached) break;
      } catch (err) {
        consecutiveFailures++;
        totalUnchargedFailures++;
        await session.pushData(
          unbilledRow({
            domain: domainName,
            url: entry.candidate,
            gaps: ['UNREACHABLE_STOREFRONT'],
            error: err.message
          })
        );
        if (consecutiveFailures >= MAX_CONSECUTIVE_FAILURES || totalUnchargedFailures >= MAX_UNCHARGED_FAILURES) break;
      }
    }
  } catch (err) {
    runErr = err;
  }

  const exitOut = await session.exit({
    actor: 'eu-omnibus-withdrawal-checkout-auditor',
    processed,
    cap,
    totalUniqueInputs: totalUniqueCount,
    skippedDueToCapOrBreaker: Math.max(0, totalUniqueCount - processed),
    totalUnchargedFailures,
    failed: Boolean(runErr),
    error: runErr ? runErr.message : null
  });
  if (runErr) throw runErr;
  return exitOut;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  runActor().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
