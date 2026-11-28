'use strict';
/* Trade Signals Server – speed + reliability edition
   © Hande Shubam
   Runs 24/7, sends phone alerts (ntfy / Telegram)
*/

const http = require('http');
const fs = require('fs');
const path = require('path');

const ENV = process.env;
const PORT = +ENV.PORT || 3000;
const MIN_SCORE = +ENV.MIN_SCORE || 90;
const DATA_DIR = ENV.DATA_DIR || path.join(__dirname, 'data');

const BIN = [
  ENV.BINANCE_REST || 'https://data-api.binance.vision',
  ENV.BINANCE_REST2 || 'https://api.binance.com'
];
const BYB = ENV.BYBIT_REST || 'https://api.bybit.com';

const U = u => {
  if (!ENV.MOCK_BASE) return u;
  const x = new URL(u);
  return ENV.MOCK_BASE + '/' + x.host + x.pathname + x.search;
};
const sleep = ms => new Promise(r => setTimeout(r, ms));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

const clamp = (n, a, b) => Math.max(a, Math.min(b, n));
const fmt = (n, d = 2) => n == null || !isFinite(n) ? '-' : Number(n).toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });
const fmtP = n => n == null || !isFinite(n) ? '-' : (n >= 0 ? '+' : '') + n.toFixed(2) + '%';

const TFSEC = { '1m': 60, '5m': 300, '15m': 900, '1h': 3600, '4h': 14400, '1d': 86400 };
const BYBIT_IV = { '1m': '1', '5m': '5', '15m': '15', '1h': '60', '4h': '240', '1d': 'D' };

const MARKETS = {
  crypto: [
    { s: 'BTCUSDT', n: 'BTC', sub: 'Bitcoin' },
    { s: 'ETHUSDT', n: 'ETH', sub: 'Ethereum' }
  ],
  gold: [
    { s: 'XAUTUSDT', n: 'XAUT', sub: 'Tether Gold', gold: true },
    { s: 'PAXGUSDT', n: 'PAXG', sub: 'Pax Gold', gold: true }
  ]
};
const ALL = [...MARKETS.crypto, ...MARKETS.gold];
const GOLD_SET = new Set(['XAUT', 'PAXG']);
const flip = s => s === 'L' ? 'S' : s === 'S' ? 'L' : s;

/* ---------- Indicators (kept lean) ---------- */
function emaArr(vals, n) {
  const out = new Array(vals.length).fill(NaN);
  if (vals.length < n) return out;
  const k = 2 / (n + 1);
  let s = 0;
  for (let i = 0; i < n; i++) s += vals[i];
  let e = s / n; out[n - 1] = e;
  for (let i = n; i < vals.length; i++) { e = vals[i] * k + e * (1 - k); out[i] = e; }
  return out;
}
function rsiArr(cs, n = 14) {
  const out = new Array(cs.length).fill(NaN);
  if (cs.length <= n) return out;
  let g = 0, l = 0;
  for (let i = 1; i <= n; i++) {
    const d = cs[i].close - cs[i - 1].close;
    if (d >= 0) g += d; else l -= d;
  }
  g /= n; l /= n;
  out[n] = l === 0 ? 100 : 100 - 100 / (1 + g / l);
  for (let i = n + 1; i < cs.length; i++) {
    const d = cs[i].close - cs[i - 1].close;
    g = (g * (n - 1) + (d > 0 ? d : 0)) / n;
    l = (l * (n - 1) + (d < 0 ? -d : 0)) / n;
    out[i] = l === 0 ? 100 : 100 - 100 / (1 + g / l);
  }
  return out;
}
function trArr(cs) {
  return cs.map((c, i) => i === 0 ? c.high - c.low
    : Math.max(c.high - c.low, Math.abs(c.high - cs[i - 1].close), Math.abs(c.low - cs[i - 1].close)));
}
function atrArr(cs, n = 14) {
  const out = new Array(cs.length).fill(NaN);
  if (cs.length <= n) return out;
  const tr = trArr(cs);
  let a = 0;
  for (let i = 1; i <= n; i++) a += tr[i];
  a /= n; out[n] = a;
  for (let i = n + 1; i < cs.length; i++) { a = (a * (n - 1) + tr[i]) / n; out[i] = a; }
  return out;
}
function adxArr(cs, n = 14) {
  const out = new Array(cs.length).fill(NaN);
  if (cs.length < n * 2 + 1) return out;
  const tr = trArr(cs), pdm = [0], mdm = [0];
  for (let i = 1; i < cs.length; i++) {
    const up = cs[i].high - cs[i - 1].high, dn = cs[i - 1].low - cs[i].low;
    pdm.push(up > dn && up > 0 ? up : 0);
    mdm.push(dn > up && dn > 0 ? dn : 0);
  }
  let sTr = 0, sP = 0, sM = 0;
  for (let i = 1; i <= n; i++) { sTr += tr[i]; sP += pdm[i]; sM += mdm[i]; }
  const dx = new Array(cs.length).fill(NaN);
  const calcDx = () => {
    const pdi = sTr ? 100 * sP / sTr : 0, mdi = sTr ? 100 * sM / sTr : 0;
    return pdi + mdi ? 100 * Math.abs(pdi - mdi) / (pdi + mdi) : 0;
  };
  dx[n] = calcDx();
  for (let i = n + 1; i < cs.length; i++) {
    sTr = sTr - sTr / n + tr[i]; sP = sP - sP / n + pdm[i]; sM = sM - sM / n + mdm[i];
    dx[i] = calcDx();
  }
  let adx = 0;
  for (let i = n; i < n * 2; i++) adx += dx[i];
  adx /= n; out[n * 2 - 1] = adx;
  for (let i = n * 2; i < cs.length; i++) { adx = (adx * (n - 1) + dx[i]) / n; out[i] = adx; }
  return out;
}
const lastNum = a => { for (let i = a.length - 1; i >= 0; i--) if (isFinite(a[i])) return a[i]; return null; };
const calcATR = (cs, n = 14) => lastNum(atrArr(cs, n));
const calcADX = (cs, n = 14) => lastNum(adxArr(cs, n));

function indicators(cs) {
  const vol = cs.map(c => c.volume || 0), vma = new Array(cs.length).fill(NaN);
  let run = 0;
  for (let i = 0; i < cs.length; i++) {
    run += vol[i]; if (i >= 20) run -= vol[i - 20];
    if (i >= 19) vma[i] = run / 20;
  }
  return {
    ema20: emaArr(cs.map(c => c.close), 20),
    ema50: emaArr(cs.map(c => c.close), 50),
    rsi: rsiArr(cs, 14),
    atr: atrArr(cs, 14),
    adx: adxArr(cs, 14),
    vma
  };
}

/* ---------- Candle patterns (qualified only) ---------- */
function shapesAt(cs, i, ind) {
  const out = [];
  if (i < 2) return out;
  const c = cs[i], p = cs[i - 1], q = cs[i - 2];
  const rng = c.high - c.low; if (!(rng > 0)) return out;
  const body = Math.abs(c.close - c.open), top = Math.max(c.open, c.close), bot = Math.min(c.open, c.close);
  const up = c.high - top, dn = bot - c.low;
  const bull = c.close > c.open, bear = c.close < c.open;
  const pBody = Math.abs(p.close - p.open), pBull = p.close > p.open, pBear = p.close < p.open;
  const a = ind && isFinite(ind.atr[i]) ? ind.atr[i] : rng;
  const push = (side, name) => out.push({ side, name });

  if (bull && pBear && c.close >= p.open && c.open <= p.close && body > pBody * 1.05) push('L', 'Bullish Engulfing');
  if (bear && pBull && c.close <= p.open && c.open >= p.close && body > pBody * 1.05) push('S', 'Bearish Engulfing');
  if (dn >= body * 2 && up <= body * 0.6 && dn >= rng * 0.55) push('L', 'Hammer');
  if (up >= body * 2 && dn <= body * 0.6 && up >= rng * 0.55) push('S', 'Shooting Star');
  const qBody = Math.abs(q.close - q.open);
  if (q.close < q.open && qBody > a * 0.5 && pBody < qBody * 0.5 && bull && c.close > (q.open + q.close) / 2) push('L', 'Morning Star');
  if (q.close > q.open && qBody > a * 0.5 && pBody < qBody * 0.5 && bear && c.close < (q.open + q.close) / 2) push('S', 'Evening Star');
  if (bull && body >= rng * 0.9 && body >= a * 1.0) push('L', 'Bullish Marubozu');
  if (bear && body >= rng * 0.9 && body >= a * 1.0) push('S', 'Bearish Marubozu');
  return out;
}
function qualified(cs, ind, i) {
  const res = [];
  if (i < 50 || !isFinite(ind.ema20[i]) || !isFinite(ind.ema50[i]) || !isFinite(ind.rsi[i]) || !isFinite(ind.atr[i])) return res;
  const vr = isFinite(ind.vma[i]) && ind.vma[i] > 0 ? (cs[i].volume || 0) / ind.vma[i] : 1;
  const adx = isFinite(ind.adx[i]) ? ind.adx[i] : 0;
  if (vr < 0.8 || adx < 14) return res;
  const tr = ind.ema20[i] > ind.ema50[i] ? 1 : -1, rsi = ind.rsi[i];
  shapesAt(cs, i, ind).forEach(s => {
    if (s.side === 'L' && !((tr > 0 && rsi < 62) || rsi < 32)) return;
    if (s.side === 'S' && !((tr < 0 && rsi > 38) || rsi > 68)) return;
    res.push({ side: s.side, name: s.name, vol: vr });
  });
  return res;
}

/* ---------- News scoring (kept) ---------- */
const RULES = [
  [/(approve[sd]?|approval|greenlight).{0,35}(etf|bitcoin|btc|ether|eth|crypto|gold)/i, 'Regulation', 2.9],
  [/\b(reject(s|ed)?|denied|bans?|banned|crackdown)\b.{0,35}\b(etf|bitcoin|btc|crypto|gold)\b/i, 'Regulation', -2.9],
  [/\b(sec|cftc)\b.{0,25}\b(sues?|sued|charges?|lawsuit|enforcement)\b/i, 'Regulation', -2.3],
  [/\b(rate cuts?|dovish|qe|stimulus)\b/i, 'Macro', 2.0],
  [/\b(rate hikes?|hawkish|qt|tightening)\b/i, 'Macro', -2.0],
  [/(cpi|inflation).{0,18}(cool|falls?|lower|miss)/i, 'Macro', 1.7],
  [/(cpi|inflation).{0,18}(hot|rises?|higher|beat)/i, 'Macro', -1.7],
  [/(blackrock|fidelity|microstrategy).{0,22}(buy|bought|inflow|accumulate)/i, 'Flow', 2.1],
  [/(etf).{0,12}(inflow|record|surge)/i, 'Flow', 1.9],
  [/(etf).{0,12}(outflow|bleed)/i, 'Flow', -1.9],
  [/\b(hack(ed|s)?|exploit(ed|s)?|breach(ed)?|stolen|rug.?pull)\b/i, 'Security', -3.1],
  [/(all-?time high|\bath\b|record high)/i, 'Price', 1.8],
  [/(crash|plunge|liquidat)/i, 'Price', -2.1],
  [/(xaut|tether.?gold|paxg|tokeni[sz]ed gold)/i, 'Gold', 2.5],
  [/(gold|xau|bullion).{0,28}(rally|surge|breakout|\bath\b|inflow|etf)/i, 'Gold', 2.3],
  [/(gold|xau).{0,28}(crash|plunge|outflow|dump)/i, 'Gold', -2.1],
  [/(central bank).{0,22}(gold|buy|bought|reserve)/i, 'Gold', 2.1]
];
const GEO = [
  [/\b(wars?|invasion|missiles?|airstrikes?|escalat\w*|nuclear threat)\b/i, -2.4],
  [/(ceasefire|peace (deal|talks|agreement)|truce|de-?escalat\w*)/i, 2.2],
  [/(tariffs?|trade war|sanctions?|embargo)/i, -2.0],
  [/(trade deal|tariffs? (cut|removed|lifted))/i, 1.9]
];
const RUMOR = /rumou?r|reportedly|allegedly|sources? say|speculat|\bcould\b|\bmay\b|\bmight\b|expected to|considering|in talks|potential/i;
const CONF = /official(ly)?|confirm(s|ed)?|announce[sd]?|approv(es|ed)|signed|filed|ruling|data shows|released/i;

function score(title) {
  let s = 0, pos = 0, neg = 0; const tags = [];
  for (const [re, tag, w] of RULES) {
    if (re.test(title)) { s += w; if (w > 0) pos += w; else neg += w; if (!tags.includes(tag)) tags.push(tag); }
  }
  if (RUMOR.test(title)) s *= 0.5;
  if (CONF.test(title)) s *= 1.3;
  let geo = false;
  for (const [re, w] of GEO) {
    if (re.test(title)) { s += w; if (w > 0) pos += w; else neg += w; geo = true; if (!tags.includes('World')) tags.push('World'); }
  }
  if (geo) {
    if (RUMOR.test(title)) s *= 0.7;
    if (CONF.test(title)) s *= 1.2;
  }
  const conf = clamp(Math.round(50 + Math.abs(s) * 13), 0, 99);
  const side = s > 0.7 ? 'L' : s < -0.7 ? 'S' : 'U';
  return { score: conf, side, tags, raw: s, pos, neg, geo, confirmed: CONF.test(title) && !RUMOR.test(title) };
}

/* ---------- State ---------- */
const S = {
  prices: {}, mtf: {}, atrCache: {}, atr15Cache: {}, bt: {}, pats: [], rawNews: [], news: [],
  trades: {}, seenNews: [], sent: {}, log: [], started: Date.now(),
  last: { px: 0, scan: 0, mtf: 0, bt: 0, evalAt: 0 }, errors: {}
};
const flowWin = {}; ALL.forEach(m => { flowWin[m.s] = new Map(); });
const FLOW_SEC = 120;

function loadState() {
  try {
    const j = JSON.parse(fs.readFileSync(path.join(DATA_DIR, 'state.json'), 'utf8'));
    S.trades = j.trades || {}; S.bt = j.bt || {};
    S.rawNews = (j.rawNews || []).filter(n => n && Date.now() - (n.ts || 0) < 24 * 3600e3);
    S.seenNews = j.seenNews || []; S.sent = j.sent || {}; S.log = j.log || [];
    log('state restored:', Object.keys(S.trades).length, 'trades');
  } catch { log('fresh start'); }
}
let saving = false;
function saveState() {
  if (saving) return; saving = true;
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    const keys = Object.keys(S.trades).sort((a, b) => S.trades[a].ts - S.trades[b].ts);
    while (keys.length > 300) delete S.trades[keys.shift()];
    const tmp = path.join(DATA_DIR, 'state.tmp');
    fs.writeFileSync(tmp, JSON.stringify({
      trades: S.trades, bt: S.bt,
      rawNews: S.rawNews.slice(0, 300),
      seenNews: S.seenNews.slice(-500),
      sent: S.sent, log: S.log.slice(-60)
    }));
    fs.renameSync(tmp, path.join(DATA_DIR, 'state.json'));
  } catch (e) { log('save failed', e.message); }
  finally { saving = false; }
}

/* ---------- HTTP helpers ---------- */
async function fj(url, ms = 6000, text = false) {
  const c = new AbortController(), t = setTimeout(() => c.abort(), ms);
  try {
    const r = await fetch(U(url), { signal: c.signal, headers: { 'user-agent': 'TradeSignals/1.0' } });
    if (!r.ok) throw new Error('HTTP ' + r.status);
    return text ? await r.text() : await r.json();
  } finally { clearTimeout(t); }
}

/* ---------- Phone alerts ---------- */
async function push(title, body, urgent = true) {
  S.log.push({ t: Date.now(), title, body }); if (S.log.length > 60) S.log.shift();
  log('ALERT', title, '|', body.replace(/\n/g, ' / '));
  const jobs = [];
  if (ENV.NTFY_TOPIC) {
    jobs.push(fetch(U((ENV.NTFY_SERVER || 'https://ntfy.sh') + '/'), {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({
        topic: ENV.NTFY_TOPIC, title, message: body,
        priority: urgent ? 5 : 3,
        tags: [urgent ? 'rotating_light' : 'zap']
      })
    }).then(r => { if (!r.ok) throw new Error('ntfy ' + r.status); }));
  }
  if (ENV.TELEGRAM_BOT_TOKEN && ENV.TELEGRAM_CHAT_ID) {
    jobs.push(fetch(U(`https://api.telegram.org/bot${ENV.TELEGRAM_BOT_TOKEN}/sendMessage`), {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ chat_id: ENV.TELEGRAM_CHAT_ID, text: title + '\n' + body })
    }).then(r => { if (!r.ok) throw new Error('telegram ' + r.status); }));
  }
  const res = await Promise.allSettled(jobs);
  res.forEach(r => { if (r.status === 'rejected') log('alert failed:', r.reason && r.reason.message); });
  return res.some(r => r.status === 'fulfilled');
}

/* ---------- Candles ---------- */
const candleCache = {};
async function rawCandles(sym, tf, limit) {
  for (const b of BIN) {
    try {
      const j = await fj(`${b}/api/v3/klines?symbol=${sym}&interval=${tf}&limit=${limit}`);
      if (Array.isArray(j) && j.length)
        return j.map(k => ({ time: Math.floor(k[0] / 1000), open: +k[1], high: +k[2], low: +k[3], close: +k[4], volume: +k[5] }));
    } catch {}
  }
  const j = await fj(`${BYB}/v5/market/kline?category=spot&symbol=${sym}&interval=${BYBIT_IV[tf]}&limit=${Math.min(limit, 1000)}`);
  const l = j && j.result && j.result.list;
  if (!l || !l.length) throw new Error('no candles for ' + sym);
  return l.map(k => ({ time: Math.floor(+k[0] / 1000), open: +k[1], high: +k[2], low: +k[3], close: +k[4], volume: +k[5] })).reverse();
}
async function loadCandles(sym, tf, limit = 300) {
  const key = sym + '|' + tf, c = candleCache[key], ttl = tf === '1m' ? 12000 : 25000;
  if (c && c.limit >= limit && Date.now() - c.at < ttl) return c.data.slice(-limit);
  const want = Math.max(limit, c ? c.limit : 0);
  const raw = await rawCandles(sym, tf, want);
  const out = [];
  raw.forEach(k => {
    if (![k.time, k.open, k.high, k.low, k.close].every(isFinite)) return;
    if (out.length && k.time <= out[out.length - 1].time) {
      if (k.time === out[out.length - 1].time) out[out.length - 1] = k;
      return;
    }
    out.push(k);
  });
  candleCache[key] = { at: Date.now(), limit: want, data: out };
  return out.slice(-limit);
}

/* ---------- Live prices + order flow ---------- */
async function getTrades(sym) {
  for (const b of BIN) {
    try {
      const j = await fj(`${b}/api/v3/aggTrades?symbol=${sym}&limit=400`, 4000);
      if (Array.isArray(j) && j.length)
        return j.map(x => ({ id: 'b' + x.a, p: +x.p, q: +x.q, T: x.T, buy: !x.m }));
    } catch {}
  }
  try {
    const j = await fj(`${BYB}/v5/market/recent-trade?category=spot&symbol=${sym}&limit=50`, 4000);
    const l = j && j.result && j.result.list;
    if (l && l.length)
      return l.map(x => ({ id: 'y' + x.execId, p: +x.price, q: +x.size, T: +x.time, buy: x.side === 'Buy' }));
  } catch {}
  return null;
}
function getFlowRatio(sym) {
  const w = flowWin[sym], cut = Date.now() - FLOW_SEC * 1000;
  let b = 0, s = 0;
  if (w) for (const v of w.values()) if (v.T >= cut) { if (v.buy) b += v.usd; else s += v.usd; }
  const tot = b + s;
  return { buy: b, sell: s, tot, buyPct: tot > 0 ? b / tot * 100 : 50 };
}
let busyPx = false;
async function pollMarket() {
  if (busyPx) return; busyPx = true;
  try {
    await Promise.all(ALL.map(async m => {
      const tr = await getTrades(m.s);
      if (!tr) { S.errors[m.s] = Date.now(); return; }
      const w = flowWin[m.s], cut = Date.now() - FLOW_SEC * 1000;
      let newest = tr[0];
      tr.forEach(x => {
        if (x.T > newest.T) newest = x;
        if (x.T >= cut && !w.has(x.id)) w.set(x.id, { T: x.T, usd: x.p * x.q, buy: x.buy });
      });
      for (const [k, v] of w) if (v.T < cut) w.delete(k);
      S.prices[m.s] = { px: newest.p, ts: Date.now() };
      trackTrades(m.s);
    }));
    S.last.px = Date.now();
  } finally { busyPx = false; }
}

/* ---------- MTF + ATR ---------- */
const trendDir = cs => {
  const ind = indicators(cs), i = cs.length - 1;
  if (!isFinite(ind.ema20[i]) || !isFinite(ind.ema50[i])) return 0;
  const c = cs[i].close;
  return c > ind.ema50[i] && ind.ema20[i] > ind.ema50[i] ? 1 :
         c < ind.ema50[i] && ind.ema20[i] < ind.ema50[i] ? -1 : 0;
};
async function refreshMTF() {
  await Promise.all(ALL.map(async m => {
    const st = S.mtf[m.s] || (S.mtf[m.s] = {});
    for (const tf of ['15m', '1h', '4h', '1d']) {
      try {
        const cs = (await loadCandles(m.s, tf, 180)).slice(0, -1);
        if (cs.length < 55) continue;
        st[tf] = trendDir(cs);
        if (tf === '1h') {
          const a = calcATR(cs); if (a > 0) S.atrCache[m.s] = a;
          st.adx1h = calcADX(cs);
        }
        if (tf === '15m') {
          const a = calcATR(cs); if (a > 0) S.atr15Cache[m.s] = a;
        }
      } catch (e) { S.errors['mtf ' + m.s + tf] = e.message; }
    }
  }));
  S.last.mtf = Date.now();
}

/* ---------- Patterns + backtest ---------- */
function backtestCandles(cs, horizon) {
  const ind = indicators(cs), res = { L: { n: 0, w: 0 }, S: { n: 0, w: 0 } };
  for (let i = 50; i < cs.length - 1;) {
    let took = false;
    qualified(cs, ind, i).forEach(p => {
      const a = ind.atr[i]; if (!(a > 0)) return;
      const d = p.side === 'L' ? 1 : -1, e = cs[i].close;
      const sl = e - d * a * 1.5, tp = e + d * a * 2.25;
      let outcome = null;
      for (let j = i + 1; j <= Math.min(i + horizon, cs.length - 1); j++) {
        if (d > 0 ? cs[j].low <= sl : cs[j].high >= sl) { outcome = 0; break; }
        if (d > 0 ? cs[j].high >= tp : cs[j].low <= tp) { outcome = 1; break; }
      }
      if (outcome != null) { res[p.side].n++; res[p.side].w += outcome; took = true; }
    });
    i += took ? 4 : 1;
  }
  return res;
}
async function runBacktest() {
  for (const m of ALL) for (const tf of ['15m', '1h']) {
    try {
      const cs = await loadCandles(m.s, tf, 800);
      S.bt[m.s + '|' + tf] = { ...backtestCandles(cs.slice(0, -1), tf === '15m' ? 96 : 24), ts: Date.now() };
    } catch (e) { S.errors['bt ' + m.s + tf] = e.message; }
  }
  S.last.bt = Date.now(); saveState();
}
async function scanSymbolPatterns(m, tf) {
  const cs = await loadCandles(m.s, tf, 100);
  const closed = cs.slice(0, -1);
  const atr = calcATR(closed);
  if (atr > 0) { if (tf === '1h') S.atrCache[m.s] = atr; else S.atr15Cache[m.s] = atr; }
  const b = S.bt[m.s + '|' + tf];
  const lookback = tf === '15m' ? 20 : 10;
  const hits = [];
  if (b && closed.length > 50) {
    const ind = indicators(closed);
    for (let i = Math.max(50, closed.length - lookback); i < closed.length; i++) {
      const used = new Set();
      qualified(closed, ind, i).forEach(p => {
        if (used.has(p.side)) return; used.add(p.side);
        const st = b[p.side];
        if (!st || st.n < 10 || st.w / st.n < 0.42) return;
        const edge = st.w / st.n;
        const adxNow = isFinite(ind.adx[i]) ? ind.adx[i] : 0;
        const baseScore = Math.round(clamp(62 + clamp((edge - 0.40) * 100, 0, 15) + clamp((p.vol - 1) * 6, 0, 6) + (adxNow >= 30 ? 5 : adxNow >= 22 ? 3 : 0), 55, 90));
        hits.push({
          id: `p|${m.n}|${tf}|${p.name}|${closed[i].time}`,
          title: `${p.name} on ${m.n} (${tf})`,
          symbol: m.n, sym: m.s, tf, side: p.side, score: baseScore,
          tags: ['Candle', tf.toUpperCase()], ts: (closed[i].time + TFSEC[tf]) * 1000,
          cat: 'pattern'
        });
      });
    }
  }
  S.pats = S.pats.filter(p => !(p.symbol === m.n && p.tf === tf)).concat(hits.filter(h => Date.now() - h.ts < 10 * 3600e3));
}
let busyScan = false;
async function scanPatterns() {
  if (busyScan) return; busyScan = true;
  try {
    for (const m of ALL) for (const tf of ['15m', '1h']) {
      try { await scanSymbolPatterns(m, tf); } catch (e) { S.errors['scan ' + m.s + tf] = e.message; }
    }
    S.last.scan = Date.now();
  } finally { busyScan = false; }
}

/* ---------- News (fastest sources first) ---------- */
function toItem(title, link, ts, sourceName = '') {
  title = String(title || '').replace(/<[^>]+>/g, '').trim();
  if (!title) return null;
  let cat = 'crypto';
  if (/\b(fed|fomc|powell|cpi|pce|rates?|macro|inflation|nfp|treasury)\b/i.test(title)) cat = 'macro';
  if (/\b(gold|xaut|xau|bullion|paxg|tether.?gold)\b/i.test(title)) cat = 'gold';
  return { id: 'n|' + title.toLowerCase().slice(0, 70), title, link: link || '', cat, ts: ts || 0, sourceName, ...score(title) };
}
const unCdata = s => String(s || '').replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g, '$1')
  .replace(/&amp;/g, '&').replace(/&quot;/g, '"').replace(/&#39;|&apos;/g, "'").replace(/&lt;/g, '<').replace(/&gt;/g, '>').trim();
function parseRss(xml, name) {
  const out = [];
  (xml.match(/<(item|entry)[\s>][\s\S]*?<\/(item|entry)>/g) || []).slice(0, 25).forEach(it => {
    const g = tag => { const m = it.match(new RegExp('<' + tag + '[^>]*>([\\s\\S]*?)</' + tag + '>', 'i')); return m ? unCdata(m[1]) : ''; };
    const href = (it.match(/<link[^>]*href=["']([^"']+)["']/i) || [])[1];
    out.push(toItem(g('title'), href || g('link'), Date.parse(g('pubDate') || g('published') || g('updated') || '') || 0, name));
  });
  return out;
}
const rss = (url, name) => async () => parseRss(await fj(url, 5000, true), name);

const NEWS = [
  // Fastest first
  { name: 'CryptoCompare', gap: 4000, fn: async () => (await fj('https://min-api.cryptocompare.com/data/v2/news/?lang=EN')).Data.slice(0, 40).map(a => toItem(a.title, a.url, a.published_on * 1000, (a.source_info && a.source_info.name) || 'CryptoCompare')) },
  { name: 'cryptocurrency.cv', gap: 4000, fn: async () => {
    const j = await fj('https://cryptocurrency.cv/api/news?limit=30');
    const a = j.articles || j.data || (Array.isArray(j) ? j : []);
    return a.map(x => toItem(x.title || x.headline, x.link || x.url, Date.parse(x.pubDate || x.published_at || x.publishedAt || '') || 0, x.source || 'cryptocurrency.cv'));
  }},
  { name: 'CoinDesk', gap: 20000, fn: rss('https://www.coindesk.com/arc/outboundfeeds/rss/', 'CoinDesk') },
  { name: 'CoinTelegraph', gap: 20000, fn: rss('https://cointelegraph.com/rss', 'CoinTelegraph') },
  { name: 'Bitcoin Magazine', gap: 35000, fn: rss('https://bitcoinmagazine.com/.rss/full/', 'Bitcoin Magazine') },
  { name: 'GDELT', gap: 60000, fn: async () => {
    const q = encodeURIComponent('(bitcoin OR ethereum OR crypto OR ETF OR gold) sourcelang:english');
    const j = await fj(`https://api.gdeltproject.org/api/v2/doc/doc?query=${q}&mode=artlist&format=json&maxrecords=40&timespan=4h&sort=datedesc`);
    return (j.articles || []).map(a => {
      const m = /^(\d{4})(\d\d)(\d\d)T(\d\d)(\d\d)(\d\d)/.exec(a.seendate || '');
      return toItem(a.title, a.url, m ? Date.UTC(+m[1], m[2] - 1, +m[3], +m[4], +m[5], +m[6]) : 0, a.domain || 'GDELT');
    });
  }}
];
if (ENV.CRYPTOPANIC_KEY) {
  NEWS.push({ name: 'CryptoPanic', gap: 12000, fn: async () => (await fj(`https://cryptopanic.com/api/v1/posts/?auth_token=${encodeURIComponent(ENV.CRYPTOPANIC_KEY)}&currencies=BTC,ETH&public=true`)).results.map(a => toItem(a.title, a.url, Date.parse(a.published_at), (a.source && a.source.title) || 'CryptoPanic')) });
}
NEWS.forEach(n => { n.at = 0; n.busy = false; n.fails = 0; });

let lastFlashAt = 0, newsDirty = false, lastVerify = 0, busyVerify = false;
function ingestNews(items) {
  const seen = new Set(S.rawNews.map(i => i.id));
  const fresh = items.filter(i => i && !seen.has(i.id));
  if (fresh.length) newsDirty = true;
  const s2 = new Set();
  S.rawNews = [...items, ...S.rawNews].filter(i => i && !s2.has(i.id) && s2.add(i.id)).sort((a, b) => (b.ts || 0) - (a.ts || 0)).slice(0, 250);
  if (!fresh.length) return;
  const known = new Set(S.seenNews), now = Date.now(), boot = now - S.started < 15000;
  const cand = fresh.filter(n => n.side !== 'U' && n.ts && now - n.ts < 15 * 60e3 && !known.has(n.id));
  cand.forEach(n => S.seenNews.push(n.id));
  if (boot || !cand.length) return;
  const btc = cand.filter(n => /\b(bitcoin|btc)\b/i.test(n.title)).sort((a, b) => b.score - a.score)[0];
  if (btc && now - lastFlashAt > 15000) {
    lastFlashAt = now;
    push(`⚡ BTC Flash · ${btc.side === 'L' ? 'BULLISH' : 'BEARISH'} · ${btc.score}`, btc.title + (btc.sourceName ? '\n' + btc.sourceName : ''), false);
  }
}
async function runSource(n) {
  if (n.busy) return; n.busy = true; n.at = Date.now();
  try {
    const items = (await n.fn()).filter(Boolean);
    n.fails = 0;
    ingestNews(items);
  } catch (e) { n.fails++; S.errors['news ' + n.name] = e.message; }
  finally { n.busy = false; }
}
async function newsTick() {
  const now = Date.now();
  const due = NEWS.filter(n => !n.busy && now - n.at >= n.gap * (n.fails >= 3 ? 4 : 1));
  if (due.length) await Promise.allSettled(due.map(runSource));
  if (newsDirty || now - lastVerify > 18000) verifyAndEvaluate();
}

/* ---------- Scoring gates + paper trades ---------- */
function onPage(n, page) {
  if (n.tgt) return n.page === page;
  if (n.cat === 'pattern') return page === 'gold' ? GOLD_SET.has(n.symbol) : !GOLD_SET.has(n.symbol);
  if (page === 'crypto') return n.cat !== 'gold';
  return n.cat === 'gold' || n.cat === 'macro' || ['Gold', 'Macro', 'World'].some(t => n.tags.includes(t));
}
function assetFor(n, page) {
  if (n.tgt) return n.tgt;
  if (n.sym) return ALL.find(m => m.s === n.sym);
  if (n.cat === 'pattern') return ALL.find(m => m.n === n.symbol);
  if (page === 'gold') return MARKETS.gold[0];
  return /\b(eth|ether|ethereum)\b/i.test(n.title) && !/\b(btc|bitcoin)\b/i.test(n.title) ? MARKETS.crypto[1] : MARKETS.crypto[0];
}
function enrichConfluence(n, page) {
  const m = assetFor(n, page);
  if (!m) return { ...n, page, passFilter: true };
  const st = S.mtf[m.s] || {}, fl = getFlowRatio(m.s), d = n.side === 'L' ? 1 : -1;
  let bonus = 0;
  const h1 = st['1h'] === d, h4 = st['4h'] === d, opp = st['1h'] === -d && st['4h'] === -d;
  if (h1) bonus += 4; if (h4) bonus += 5; if (opp) bonus -= 8;
  const flowOk = fl.tot > 4000 && ((d > 0 && fl.buyPct >= 54) || (d < 0 && fl.buyPct <= 46));
  const flowBad = fl.tot > 12000 && ((d > 0 && fl.buyPct <= 40) || (d < 0 && fl.buyPct >= 60));
  if (flowOk) bonus += 4; if (flowBad) bonus -= 6;
  const passFilter = (h1 || h4) && !flowBad;
  return { ...n, page, score: clamp(n.score + bonus, 0, 99), passFilter };
}
function getLevels(sym, e, side, tf) {
  const d = side === 'L' ? 1 : -1;
  const atr = (tf === '15m' && S.atr15Cache[sym]) ? S.atr15Cache[sym] : S.atrCache[sym];
  if (atr > 0) return { sl: e - d * atr * 1.5, tp1: e + d * atr * 2.25, tp2: e + d * atr * 3, mode: 'ATR' };
  // minimal fixed fallback
  const L = { BTCUSDT: { tp: 400, sl: 600 }, ETHUSDT: { tp: 20, sl: 60 }, PAXGUSDT: { tp: 20, sl: 30 }, XAUTUSDT: { tp: 20, sl: 30 } }[sym] || { tp: 20, sl: 30 };
  return { sl: e - d * L.sl, tp1: e + d * L.tp, tp2: e + d * L.tp * 1.5, mode: 'FIX' };
}
function lockOne(n) {
  const key = n.id + '|' + n.page;
  if (S.trades[key] || n.side === 'U') return;
  const m = assetFor(n, n.page), p = m && S.prices[m.s];
  if (!p) return;
  const e = p.px, lv = getLevels(m.s, e, n.side, n.tf || '1h');
  S.trades[key] = {
    id: n.id, page: n.page, title: n.title, tags: n.tags || [],
    side: n.side, sym: m.s, n: m.n, score: n.score,
    entry: e, sl: lv.sl, tp1: lv.tp1, tp2: lv.tp2, mode: lv.mode,
    ts: Date.now(), st: 'open', res: '', pnl: 0, rMult: 0
  };
  saveState();
  if (Date.now() - n.ts < 25 * 60e3 && !S.sent[key]) {
    S.sent[key] = Date.now();
    const dec = e >= 100 ? 2 : 4;
    push(`🚨 LIVE ${n.side === 'L' ? 'LONG' : 'SHORT'} ${m.n} · score ${n.score}`,
      `Entry ${fmt(e, dec)} · SL ${fmt(lv.sl, dec)} · TP ${fmt(lv.tp1, dec)}\n${String(n.title).slice(0, 100)}`, true);
  }
}
function evaluate() {
  S.last.evalAt = Date.now();
  const items = [...S.news, ...S.pats];
  ['crypto', 'gold'].forEach(page => {
    items.filter(n => onPage(n, page))
      .map(n => enrichConfluence({ ...n, side: n.geo && page === 'gold' ? flip(n.side) : n.side }, page))
      .filter(n => n.passFilter && n.score >= MIN_SCORE && n.side !== 'U' && Date.now() - n.ts < 25 * 60e3)
      .forEach(lockOne);
  });
}
function trackTrades(sym) {
  const now = Date.now(); let ch = false; const closed = [];
  for (const t of Object.values(S.trades)) {
    if (t.done || t.sym !== sym) continue;
    const p = S.prices[t.sym]; if (!p) continue;
    const d = t.side === 'L' ? 1 : -1, px = p.px, risk = Math.abs(t.entry - t.sl) || 1;
    t.pnl = d * (px - t.entry) / t.entry * 100;
    t.rMult = d * (px - t.entry) / risk;
    if (d * (px - t.sl) <= 0) { t.st = 'sl'; t.res = t.res || 'loss'; t.done = 1; }
    else if (d * (px - t.tp1) >= 0) { t.st = 'tp1'; t.res = t.res || 'win'; t.done = 1; }
    else if (now - t.ts > 864e5) { t.st = 'expired'; t.res = t.res || (t.pnl > 0 ? 'win' : 'loss'); t.done = 1; }
    if (t.done) { t.closedAt = now; ch = true; closed.push(t); }
  }
  if (ch) {
    saveState();
    closed.forEach(t => push(
      `${t.res === 'win' ? '✅ WIN' : '❌ LOSS'} ${t.n} ${t.side === 'L' ? 'LONG' : 'SHORT'} · ${t.st === 'tp1' ? 'TP Hit' : t.st === 'sl' ? 'SL Hit' : 'Closed'}`,
      `${fmtP(t.pnl)} · ${t.title}`, t.res === 'win'
    ));
  }
}

/* ---------- Status page ---------- */
function snapshot() {
  const age = t => t ? Math.round((Date.now() - t) / 1000) + 's ago' : 'not yet';
  return {
    ok: true,
    uptimeMin: Math.round((Date.now() - S.started) / 60000),
    minScore: MIN_SCORE,
    alerts: { ntfy: !!ENV.NTFY_TOPIC, telegram: !!(ENV.TELEGRAM_BOT_TOKEN && ENV.TELEGRAM_CHAT_ID) },
    last: { prices: age(S.last.px), patternScan: age(S.last.scan), trend: age(S.last.mtf), backtest: age(S.last.bt) },
    prices: Object.fromEntries(Object.entries(S.prices).map(([k, v]) => [k, v.px])),
    openTrades: Object.values(S.trades).filter(t => !t.done).map(t => ({
      n: t.n, side: t.side, score: t.score, entry: t.entry, sl: t.sl, tp: t.tp1, pnl: +t.pnl.toFixed(2), title: t.title
    })),
    history: (() => {
      const cl = Object.values(S.trades).filter(t => t.done);
      const w = cl.filter(t => t.res === 'win').length;
      return { closed: cl.length, wins: w, winRate: cl.length ? Math.round(w / cl.length * 100) : null };
    })(),
    recentAlerts: S.log.slice(-12).reverse(),
    problems: S.errors
  };
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  const send = (code, body, type = 'application/json') => {
    res.writeHead(code, { 'content-type': type, 'access-control-allow-origin': '*' });
    res.end(typeof body === 'string' ? body : JSON.stringify(body, null, 2));
  };
  if (url.pathname === '/health') return send(200, 'ok', 'text/plain');
  if (url.pathname === '/test') {
    const ok = await push('✅ Test alert', 'Signal server reachable.', true);
    return send(ok ? 200 : 500, { sent: ok });
  }
  if (url.pathname === '/api/state') return send(200, snapshot());
  if (url.pathname === '/api/boot') return send(200, {
    now: Date.now(), news: S.rawNews.filter(n => n.side !== 'U').slice(0, 150),
    pats: S.pats, mtf: S.mtf, atr: S.atrCache, atr15: S.atr15Cache, bt: S.bt
  });
  if (url.pathname === '/api/news') return send(200, { now: Date.now(), items: S.rawNews.filter(n => n.side !== 'U').slice(0, 150) });
  const s = snapshot();
  send(200, `<!doctype html><meta name=viewport content="width=device-width,initial-scale=1">
<title>Trade Signals Server</title>
<body style="font:15px system-ui;max-width:640px;margin:24px auto;padding:0 14px">
<h2>Trade Signals Server</h2>
<p>Running ${s.uptimeMin} min · score ≥ ${s.minScore} · alerts: ${s.alerts.ntfy || s.alerts.telegram ? 'ON' : '<b style=color:#c00>NOT SET</b>'}</p>
<p><a href="/test">Send test alert</a> · <a href="/api/state">JSON status</a></p>
<pre style="white-space:pre-wrap;background:#f3f3f3;padding:12px;border-radius:8px">${JSON.stringify({ last: s.last, prices: s.prices, openTrades: s.openTrades, history: s.history }, null, 2)}</pre>
<p>© Hande Shubam</p>`, 'text/html');
});

/* ---------- Start ---------- */
for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, () => { log('saving…'); saveState(); process.exit(0); });
process.on('uncaughtException', e => log('uncaught', e && e.stack || e));
process.on('unhandledRejection', e => log('unhandled', e && e.stack || e));

async function main() {
  loadState();
  server.listen(PORT, () => log('status page on port', PORT));
  log('alerts:', ENV.NTFY_TOPIC ? 'ntfy' : '', ENV.TELEGRAM_BOT_TOKEN ? 'telegram' : '', !ENV.NTFY_TOPIC && !ENV.TELEGRAM_BOT_TOKEN ? 'NONE (set NTFY_TOPIC)' : '');
  await pollMarket();
  refreshMTF().then(() => runBacktest()).then(() => scanPatterns()).then(evaluate);
  setInterval(pollMarket, 2500);
  setInterval(() => refreshMTF(), 75e3);
  setInterval(() => runBacktest(), 25 * 60e3);
  setInterval(() => scanPatterns().then(evaluate), 45e3);
  setInterval(newsTick, 2000);
  setInterval(evaluate, 4000);
  setInterval(saveState, 12000);
  if (ENV.QUIET_START !== '1' && (ENV.NTFY_TOPIC || ENV.TELEGRAM_BOT_TOKEN))
    push('✅ Signal server started', `Watching BTC ETH XAUT PAXG · score ≥ ${MIN_SCORE}`, false);
}
if (require.main === module) main();
else module.exports = { S, evaluate, trackTrades, scanPatterns, pollMarket, refreshMTF, runBacktest, push, ALL, snapshot, MIN_SCORE };
