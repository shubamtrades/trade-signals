'use strict';
/* ==========================================================================
   Trade Signals Server  -  © Hande Shubam
   Runs the same signal engine as the dashboard, 24/7, with no browser open.
   Sends a phone alert (ntfy and/or Telegram) when:
     - a confirmed signal goes live (entry, stop loss, take profit)
     - a trade hits its target or stop
     - a new Bitcoin headline (BTC Flash) arrives
   ========================================================================== */
const http = require('http'), fs = require('fs'), path = require('path');
const ENV = process.env;
const PORT = +ENV.PORT || 3000;
const MIN_SCORE = +ENV.MIN_SCORE || 90;
const DATA_DIR = ENV.DATA_DIR || path.join(__dirname, 'data');
const BIN = [ENV.BINANCE_REST || 'https://data-api.binance.vision', ENV.BINANCE_REST2 || 'https://api.binance.com'];
const BYB = ENV.BYBIT_REST || 'https://api.bybit.com';
const U = u => { if (!ENV.MOCK_BASE) return u; const x = new URL(u); return ENV.MOCK_BASE + '/' + x.host + x.pathname + x.search; };
const sleep = ms => new Promise(r => setTimeout(r, ms));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

const clamp = (n, a, b) => Math.max(a, Math.min(b, n));
const fmt = (n, d = 2) => n == null || !isFinite(n) ? '-' : Number(n).toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });
const fmtP = n => n == null || !isFinite(n) ? '-' : (n >= 0 ? '+' : '') + n.toFixed(2) + '%';
const TFSEC = { '1m': 60, '5m': 300, '15m': 900, '1h': 3600, '4h': 14400, '1d': 86400 };
const BYBIT_IV = { '1m': '1', '5m': '5', '15m': '15', '1h': '60', '4h': '240', '1d': 'D' };

const MARKETS = {
  crypto: [{ s: 'BTCUSDT', n: 'BTC', sub: 'Bitcoin' }, { s: 'ETHUSDT', n: 'ETH', sub: 'Ethereum' }],
  gold: [{ s: 'XAUTUSDT', n: 'XAUT', sub: 'Tether Gold', gold: true }, { s: 'PAXGUSDT', n: 'PAXG', sub: 'Pax Gold', gold: true }]
};
const ALL = [...MARKETS.crypto, ...MARKETS.gold];
const FIXED_LEVELS = { BTCUSDT: { tp: 400, sl: 600 }, ETHUSDT: { tp: 20, sl: 60 }, PAXGUSDT: { tp: 20, sl: 30 }, XAUTUSDT: { tp: 20, sl: 30 } };
const GOLD_SET = new Set(['XAUT', 'PAXG']);
const flip = s => s === 'L' ? 'S' : s === 'S' ? 'L' : s;

/* ---- engine copied from the dashboard (indicators, candle patterns, backtest, news scoring) ---- */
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
    for (let i = 1; i <= n; i++) { const d = cs[i].close - cs[i - 1].close; if (d >= 0) g += d; else l -= d; }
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
  const calcRSI = (cs, n = 14) => lastNum(rsiArr(cs, n));
  const calcATR = (cs, n = 14) => lastNum(atrArr(cs, n));
  const calcADX = (cs, n = 14) => lastNum(adxArr(cs, n));
  function calcEMA(cs, n) {
    const e = emaArr(cs.map(c => c.close), n), out = [];
    for (let i = 0; i < cs.length; i++) if (isFinite(e[i])) out.push({ time: cs[i].time, value: e[i] });
    return out;
  }
  function calcSessionVWAP(cs) {
    const out = []; let day = -1, pv = 0, vv = 0;
    cs.forEach(c => {
      const d = Math.floor(c.time / 86400);
      if (d !== day) { day = d; pv = 0; vv = 0; }
      const tp = (c.high + c.low + c.close) / 3, v = c.volume || 0;
      pv += tp * v; vv += v;
      out.push({ time: c.time, value: vv > 0 ? pv / vv : tp });
    });
    return out;
  }
  function indicators(cs) {
    const vol = cs.map(c => c.volume || 0), vma = new Array(cs.length).fill(NaN);
    let run = 0;
    for (let i = 0; i < cs.length; i++) {
      run += vol[i]; if (i >= 20) run -= vol[i - 20];
      if (i >= 19) vma[i] = run / 20;
    }
    return {
      ema20: emaArr(cs.map(c => c.close), 20), ema50: emaArr(cs.map(c => c.close), 50),
      rsi: rsiArr(cs, 14), atr: atrArr(cs, 14), adx: adxArr(cs, 14), vma
    };
  }

  /* ---------- Candle shapes (raw) and qualified (context-filtered) patterns ---------- */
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
    const tr = ind ? (isFinite(ind.ema20[i]) && isFinite(ind.ema50[i]) ? (ind.ema20[i] > ind.ema50[i] ? 1 : -1) : 0) : 0;
    const push = (side, name, note) => out.push({ side, name, note });

    if (bull && pBear && c.close >= p.open && c.open <= p.close && body > pBody * 1.05)
      push("L", "Bullish Engulfing", "Green body fully covers the previous red body");
    if (bear && pBull && c.close <= p.open && c.open >= p.close && body > pBody * 1.05)
      push("S", "Bearish Engulfing", "Red body fully covers the previous green body");
    if (dn >= body * 2 && up <= body * 0.6 && dn >= rng * 0.55 && top >= c.low + rng * 0.6)
      push("L", "Hammer / Bull Pin Bar", "Long lower wick: sellers pushed down and got rejected");
    if (up >= body * 2 && dn <= body * 0.6 && up >= rng * 0.55 && bot <= c.high - rng * 0.6)
      push("S", "Shooting Star / Bear Pin Bar", "Long upper wick: buyers pushed up and got rejected");
    const qBody = Math.abs(q.close - q.open);
    if (q.close < q.open && qBody > a * 0.5 && pBody < qBody * 0.5 && bull && c.close > (q.open + q.close) / 2 && Math.max(p.open, p.close) < q.close + qBody * 0.2)
      push("L", "Morning Star", "Big red, small pause candle, then strong green");
    if (q.close > q.open && qBody > a * 0.5 && pBody < qBody * 0.5 && bear && c.close < (q.open + q.close) / 2 && Math.min(p.open, p.close) > q.close - qBody * 0.2)
      push("S", "Evening Star", "Big green, small pause candle, then strong red");
    if (bull && p.close > p.open && q.close > q.open && c.close > p.close && p.close > q.close && body > a * 0.4 && pBody > a * 0.4 && qBody > a * 0.4)
      push("L", "Three White Soldiers", "Three strong green candles each closing higher");
    if (bear && p.close < p.open && q.close < q.open && c.close < p.close && p.close < q.close && body > a * 0.4 && pBody > a * 0.4 && qBody > a * 0.4)
      push("S", "Three Black Crows", "Three strong red candles each closing lower");
    // ---- extra patterns ----
    const pMid = (p.open + p.close) / 2, tol = a * 0.06;
    if (pBear && pBody >= a * 0.5 && bull && c.open < p.close && c.close > pMid && c.close < p.open)
      push("L", "Piercing Line", "Opens below the red candle, closes above its middle");
    if (pBull && pBody >= a * 0.5 && bear && c.open > p.close && c.close < pMid && c.close > p.open)
      push("S", "Dark Cloud Cover", "Opens above the green candle, closes below its middle");
    if (pBear && pBody >= a * 0.6 && bull && body < pBody * 0.6 && c.open > p.close && c.close < p.open)
      push("L", "Bullish Harami", "Small green candle sitting inside a big red one");
    if (pBull && pBody >= a * 0.6 && bear && body < pBody * 0.6 && c.open < p.close && c.close > p.open)
      push("S", "Bearish Harami", "Small red candle sitting inside a big green one");
    if (pBear && bull && Math.abs(c.low - p.low) <= tol && pBody >= a * 0.3)
      push("L", "Tweezer Bottom", "Two candles hit the same low: support held");
    if (pBull && bear && Math.abs(c.high - p.high) <= tol && pBody >= a * 0.3)
      push("S", "Tweezer Top", "Two candles hit the same high: resistance held");
    if (bull && body >= rng * 0.9 && body >= a * 1.0)
      push("L", "Bullish Marubozu", "Big green candle with almost no wicks: strong buying");
    if (bear && body >= rng * 0.9 && body >= a * 1.0)
      push("S", "Bearish Marubozu", "Big red candle with almost no wicks: strong selling");
    if (q.close < q.open && qBody >= a * 0.6 && pBull && pBody < qBody * 0.6 && p.open > q.close && p.close < q.open && bull && c.close > q.open)
      push("L", "Three Inside Up", "Harami, then a green close above the first candle");
    if (q.close > q.open && qBody >= a * 0.6 && pBear && pBody < qBody * 0.6 && p.open < q.close && p.close > q.open && bear && c.close < q.open)
      push("S", "Three Inside Down", "Harami, then a red close below the first candle");
    if (body <= rng * 0.1 && rng > a * 0.4)
      push("U", "Doji (indecision)", tr > 0 ? "Buyers and sellers balanced after an up-trend" : tr < 0 ? "Buyers and sellers balanced after a down-trend" : "Buyers and sellers balanced");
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
      if (s.side === "U") return;
      if (s.side === "L" && !((tr > 0 && rsi < 62) || rsi < 32)) return;
      if (s.side === "S" && !((tr < 0 && rsi > 38) || rsi > 68)) return;
      res.push({ side: s.side, name: s.name, vol: vr });
    });
    return res;
  }

  const RULES = [
    [/(approve[sd]?|approval|greenlight).{0,35}(etf|bitcoin|btc|ether|eth|crypto|gold)/i, "Regulation", 2.9],
    [/\b(reject(s|ed)?|denied|bans?|banned|crackdown)\b.{0,35}\b(etf|bitcoin|btc|crypto|gold)\b/i, "Regulation", -2.9],
    [/\b(sec|cftc)\b.{0,25}\b(sues?|sued|charges?|lawsuit|enforcement)\b/i, "Regulation", -2.3],
    [/\b(rate cuts?|dovish|qe|stimulus)\b/i, "Macro", 2.0],
    [/\b(rate hikes?|hawkish|qt|tightening)\b/i, "Macro", -2.0],
    [/(cpi|inflation).{0,18}(cool|falls?|lower|miss)/i, "Macro", 1.7],
    [/(cpi|inflation).{0,18}(hot|rises?|higher|beat)/i, "Macro", -1.7],
    [/(blackrock|fidelity|microstrategy).{0,22}(buy|bought|inflow|accumulate)/i, "Flow", 2.1],
    [/(etf).{0,12}(inflow|record|surge)/i, "Flow", 1.9],
    [/(etf).{0,12}(outflow|bleed)/i, "Flow", -1.9],
    [/\b(hack(ed|s)?|exploit(ed|s)?|breach(ed)?|stolen|rug.?pull)\b/i, "Security", -3.1],
    [/(all-?time high|\bath\b|record high)/i, "Price", 1.8],
    [/(crash|plunge|liquidat)/i, "Price", -2.1],
    [/(xaut|tether.?gold|paxg|tokeni[sz]ed gold)/i, "Gold", 2.5],
    [/(gold|xau|bullion).{0,28}(rally|surge|breakout|\bath\b|inflow|etf)/i, "Gold", 2.3],
    [/(gold|xau).{0,28}(crash|plunge|outflow|dump)/i, "Gold", -2.1],
    [/(central bank).{0,22}(gold|buy|bought|reserve)/i, "Gold", 2.1]
  ];
  const GEO = [
    [/\b(wars?|invasion|missiles?|airstrikes?|escalat\w*|nuclear threat)\b/i, -2.4],
    [/(ceasefire|peace (deal|talks|agreement)|truce|de-?escalat\w*)/i, 2.2],
    [/(tariffs?|trade war|sanctions?|embargo)/i, -2.0],
    [/(trade deal|tariffs? (cut|removed|lifted))/i, 1.9]
  ];
  const RUMOR = /rumou?r|reportedly|allegedly|sources? say|speculat|\bcould\b|\bmay\b|\bmight\b|expected to|considering|in talks|potential/i;
  const CONF = /official(ly)?|confirm(s|ed)?|announce[sd]?|approv(es|ed)|signed|filed|ruling|data shows|released/i;
  const WATCH = /(elections?|snap vote|exit polls?|vote count|re-?elected|coup|parliament dissolved)/i;

  function score(title) {
    let s = 0, pos = 0, neg = 0; const tags = [];
    for (const [re, tag, w] of RULES) {
      if (re.test(title)) { s += w; if (w > 0) pos += w; else neg += w; if (!tags.includes(tag)) tags.push(tag); }
    }
    if (RUMOR.test(title)) s *= 0.5;
    if (CONF.test(title)) s *= 1.3;

    let geo = false;
    for (const [re, w] of GEO) {
      if (re.test(title)) { s += w; if (w > 0) pos += w; else neg += w; geo = true; if (!tags.includes("World")) tags.push("World"); }
    }
    if (geo) {
      if (RUMOR.test(title)) s *= 0.7;
      if (CONF.test(title)) s *= 1.2;
    }

    let conf = clamp(Math.round(50 + Math.abs(s) * 13), 0, 99);
    const side = s > 0.7 ? "L" : s < -0.7 ? "S" : "U";
    if (side === "U" && WATCH.test(title)) {
      conf = Math.max(conf, 80);
      if (!tags.includes("Election")) tags.push("Election");
    }
    return { score: conf, side, tags, raw: s, pos, neg, geo, confirmed: CONF.test(title) && !RUMOR.test(title) };
  }



  function simulate(cs, ind, i, side, sym, horizon) {
    const a = ind.atr[i];
    if (!a || a <= 0) return null;
    const d = side === "L" ? 1 : -1, e = cs[i].close;
    const sl = e - d * (a * 1.5);
    const tp = e + d * (a * 2.25);
    const end = Math.min(i + horizon, cs.length - 1);
    for (let j = i + 1; j <= end; j++) {
      const hitSl = d > 0 ? cs[j].low <= sl : cs[j].high >= sl;
      const hitTp = d > 0 ? cs[j].high >= tp : cs[j].low <= tp;
      if (hitSl) return 0;
      if (hitTp) return 1;
    }
    return i + horizon <= cs.length - 1 ? 0 : null;
  }

  function backtestCandles(cs, sym, horizon) {
    const ind = indicators(cs), res = { L: { n: 0, w: 0 }, S: { n: 0, w: 0 } };
    for (let i = 50; i < cs.length - 1;) {
      let took = false;
      qualified(cs, ind, i).forEach(p => {
        const o = simulate(cs, ind, i, p.side, sym, horizon);
        if (o != null) { res[p.side].n++; res[p.side].w += o; took = true; }
      });
      i += took ? 4 : 1;
    }
    return res;
  }

  const BT_MIN_N = 10;
  const wilson = (w, n, z = 1) => { if (!n) return 0; const p = w / n, z2 = z * z; return (p + z2 / (2 * n) - z * Math.sqrt(p * (1 - p) / n + z2 / (4 * n * n))) / (1 + z2 / n); };

  const RE_BTC = /\b(bitcoin|btc)\b/i, RE_ETH = /\b(ethereum|ether|eth)\b/i;
  const RE_GOLD = /\b(gold|xau|xaut|paxg|bullion|tether gold)\b/i;
  const RE_MACRO = /\b(fed|fomc|powell|cpi|pce|inflation|rate (cut|hike)s?|nfp|jobs report|treasury yields?|dxy|dollar index)\b/i;
  const RE_OTHER = /\b(solana|sol|xrp|ripple|doge(coin)?|cardano|ada|bnb|polygon|matic|avalanche|avax|shiba|pepe|tron|trx|litecoin|chainlink|sui|aptos|toncoin|cosmos|arbitrum|uniswap|aave|memecoin|altcoins?)\b/i;
  const RE_EXCH = /\b(binance|coinbase|bybit|okx|kraken)\b/i;
  function targetsFor(it) {
    const t = it.title, out = [];
    const btc = RE_BTC.test(t), eth = RE_ETH.test(t), gold = RE_GOLD.test(t), macro = RE_MACRO.test(t), exch = RE_EXCH.test(t);
    if (RE_OTHER.test(t) && !btc && !eth && !gold) return [];
    if (it.tags.includes("Security") && !(btc || eth || exch)) return [];
    if (gold) out.push({ page: "gold", mkt: MARKETS.gold[0], side: it.side });
    if (btc || eth) out.push({ page: "crypto", mkt: btc ? MARKETS.crypto[0] : MARKETS.crypto[1], side: it.side });
    else if (exch && it.tags.includes("Security")) out.push({ page: "crypto", mkt: MARKETS.crypto[0], side: it.side });
    if (!gold && !btc && !eth) {
      if (it.geo) { if (!macro) out.push({ page: "gold", mkt: MARKETS.gold[0], side: flip(it.side) }); }
      else if (macro) { out.push({ page: "crypto", mkt: MARKETS.crypto[0], side: it.side }); out.push({ page: "gold", mkt: MARKETS.gold[0], side: it.side }); }
    }
    return out;
  }


/* ---- state ---- */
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
    S.trades = j.trades || {}; S.bt = j.bt || {}; S.rawNews = (j.rawNews || []).filter(n => n && Date.now() - (n.ts || 0) < 24 * 3600e3); S.seenNews = j.seenNews || []; S.sent = j.sent || {}; S.log = j.log || [];
    log('state restored:', Object.keys(S.trades).length, 'trades');
  } catch { log('fresh start (no saved state)'); }
}
let saving = false;
function saveState() {
  if (saving) return; saving = true;
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    const keys = Object.keys(S.trades).sort((a, b) => S.trades[a].ts - S.trades[b].ts);
    while (keys.length > 300) delete S.trades[keys.shift()];
    const tmp = path.join(DATA_DIR, 'state.tmp');
    fs.writeFileSync(tmp, JSON.stringify({ trades: S.trades, bt: S.bt, rawNews: S.rawNews.slice(0, 300), seenNews: S.seenNews.slice(-500), sent: S.sent, log: S.log.slice(-60) }));
    fs.renameSync(tmp, path.join(DATA_DIR, 'state.json'));
  } catch (e) { log('save failed', e.message); } finally { saving = false; }
}

/* ---- http helpers ---- */
async function fj(url, ms = 7000, text = false) {
  const c = new AbortController(), t = setTimeout(() => c.abort(), ms);
  try {
    const r = await fetch(U(url), { signal: c.signal, headers: { 'user-agent': 'Mozilla/5.0 (trade-signals-server)' } });
    if (!r.ok) throw new Error('HTTP ' + r.status);
    return text ? await r.text() : await r.json();
  } finally { clearTimeout(t); }
}

/* ---- phone alerts ---- */
async function push(title, body, urgent = true) {
  S.log.push({ t: Date.now(), title, body }); if (S.log.length > 60) S.log.shift();
  log('ALERT', title, '|', body.replace(/\n/g, ' / '));
  const jobs = [];
  if (ENV.NTFY_TOPIC) {
    jobs.push(fetch(U((ENV.NTFY_SERVER || 'https://ntfy.sh') + '/'), {
      method: 'POST', headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ topic: ENV.NTFY_TOPIC, title, message: body, priority: urgent ? 5 : 3, tags: [urgent ? 'rotating_light' : 'zap'] })
    }).then(r => { if (!r.ok) throw new Error('ntfy HTTP ' + r.status); }));
  }
  if (ENV.TELEGRAM_BOT_TOKEN && ENV.TELEGRAM_CHAT_ID) {
    jobs.push(fetch(U(`https://api.telegram.org/bot${ENV.TELEGRAM_BOT_TOKEN}/sendMessage`), {
      method: 'POST', headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ chat_id: ENV.TELEGRAM_CHAT_ID, text: title + '\n' + body })
    }).then(r => { if (!r.ok) throw new Error('telegram HTTP ' + r.status); }));
  }
  const res = await Promise.allSettled(jobs);
  res.forEach(r => { if (r.status === 'rejected') log('alert delivery failed:', r.reason && r.reason.message); });
  return res.some(r => r.status === 'fulfilled');
}

/* ---- candles ---- */
const candleCache = {};
async function rawCandles(sym, tf, limit) {
  for (const b of BIN) {
    try {
      const j = await fj(`${b}/api/v3/klines?symbol=${sym}&interval=${tf}&limit=${limit}`);
      if (Array.isArray(j) && j.length) return j.map(k => ({ time: Math.floor(k[0] / 1000), open: +k[1], high: +k[2], low: +k[3], close: +k[4], volume: +k[5] }));
    } catch {}
  }
  const j = await fj(`${BYB}/v5/market/kline?category=spot&symbol=${sym}&interval=${BYBIT_IV[tf]}&limit=${Math.min(limit, 1000)}`);
  const l = j && j.result && j.result.list;
  if (!l || !l.length) throw new Error('no candle source for ' + sym);
  return l.map(k => ({ time: Math.floor(+k[0] / 1000), open: +k[1], high: +k[2], low: +k[3], close: +k[4], volume: +k[5] })).reverse();
}
async function loadCandles(sym, tf, limit = 300) {
  const key = sym + '|' + tf, c = candleCache[key], ttl = tf === '1m' ? 15000 : 30000;
  if (c && c.limit >= limit && Date.now() - c.at < ttl) return c.data.slice(-limit);
  const want = Math.max(limit, c ? c.limit : 0), raw = await rawCandles(sym, tf, want), out = [];
  raw.forEach(k => {
    if (![k.time, k.open, k.high, k.low, k.close].every(isFinite)) return;
    if (out.length && k.time <= out[out.length - 1].time) { if (k.time === out[out.length - 1].time) out[out.length - 1] = k; return; }
    out.push(k);
  });
  candleCache[key] = { at: Date.now(), limit: want, data: out };
  return out.slice(-limit);
}
function calcVWAP(cs) {
  let day = -1, pv = 0, vv = 0, last = 0;
  cs.forEach(c => { const d = Math.floor(c.time / 86400); if (d !== day) { day = d; pv = 0; vv = 0; } const tp = (c.high + c.low + c.close) / 3, v = c.volume || 0; pv += tp * v; vv += v; last = vv > 0 ? pv / vv : tp; });
  return last;
}

/* ---- live prices + order flow (polled; works from any cloud, no websocket needed) ---- */
async function getTrades(sym) {
  for (const b of BIN) {
    try {
      const j = await fj(`${b}/api/v3/aggTrades?symbol=${sym}&limit=500`, 5000);
      if (Array.isArray(j) && j.length) return j.map(x => ({ id: 'b' + x.a, p: +x.p, q: +x.q, T: x.T, buy: !x.m }));
    } catch {}
  }
  try {
    const j = await fj(`${BYB}/v5/market/recent-trade?category=spot&symbol=${sym}&limit=60`, 5000);
    const l = j && j.result && j.result.list;
    if (l && l.length) return l.map(x => ({ id: 'y' + x.execId, p: +x.price, q: +x.size, T: +x.time, buy: x.side === 'Buy' }));
  } catch {}
  return null;
}
function getFlowRatio(sym) {
  const w = flowWin[sym], cut = Date.now() - FLOW_SEC * 1000; let b = 0, s = 0;
  if (w) for (const v of w.values()) if (v.T >= cut) { if (v.buy) b += v.usd; else s += v.usd; }
  const tot = b + s; return { buy: b, sell: s, tot, buyPct: tot > 0 ? b / tot * 100 : 50 };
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
      tr.forEach(x => { if (x.T > newest.T) newest = x; if (x.T >= cut && !w.has(x.id)) w.set(x.id, { T: x.T, usd: x.p * x.q, buy: x.buy }); });
      for (const [k, v] of w) if (v.T < cut) w.delete(k);
      S.prices[m.s] = { px: newest.p, ts: Date.now() };
      trackTrades(m.s);
    }));
    S.last.px = Date.now();
  } finally { busyPx = false; }
}

/* ---- trend matrix + ATR ---- */
const trendDir = cs => {
  const ind = indicators(cs), i = cs.length - 1;
  if (!isFinite(ind.ema20[i]) || !isFinite(ind.ema50[i])) return 0;
  const c = cs[i].close;
  return c > ind.ema50[i] && ind.ema20[i] > ind.ema50[i] ? 1 : c < ind.ema50[i] && ind.ema20[i] < ind.ema50[i] ? -1 : 0;
};
async function refreshMTF() {
  await Promise.all(ALL.map(async m => {
    const st = S.mtf[m.s] || (S.mtf[m.s] = {});
    for (const tf of ['15m', '1h', '4h', '1d']) {
      try {
        const cs = (await loadCandles(m.s, tf, 200)).slice(0, -1);
        if (cs.length < 55) continue;
        st[tf] = trendDir(cs);
        if (tf === '1h') { const a = calcATR(cs); if (a > 0) S.atrCache[m.s] = a; st.adx1h = calcADX(cs); st.vwap1h = calcVWAP(cs); }
        if (tf === '15m') { const a = calcATR(cs); if (a > 0) S.atr15Cache[m.s] = a; }
      } catch (e) { S.errors['mtf ' + m.s + tf] = e.message; }
    }
  }));
  S.last.mtf = Date.now();
}

/* ---- backtest + pattern scan ---- */
const poolBt = (m, tf) => S.bt[m.s + '|' + tf] || null;
async function runBacktest() {
  for (const m of ALL) for (const tf of ['15m', '1h']) {
    try {
      const cs = await loadCandles(m.s, tf, 1000);
      S.bt[m.s + '|' + tf] = { ...backtestCandles(cs.slice(0, -1), m.s, tf === '15m' ? 96 : 24), ts: Date.now() };
    } catch (e) { S.errors['bt ' + m.s + tf] = e.message; }
  }
  S.last.bt = Date.now(); saveState();
}
function hypoOutcome(cs, ind, i, side) {
  const a = ind.atr[i]; if (!(a > 0)) return null;
  const d = side === 'L' ? 1 : -1, e = cs[i].close, sl = e - d * a * 1.5, tp = e + d * a * 2.25;
  for (let j = i + 1; j < cs.length; j++) {
    const c = cs[j];
    if (d > 0 ? c.low <= sl : c.high >= sl) return { res: 'loss', r: -1, e, sl, tp };
    if (d > 0 ? c.high >= tp : c.low <= tp) return { res: 'win', r: 1.5, e, sl, tp };
  }
  return { res: 'open', r: 0, e, sl, tp };
}
async function scanSymbolPatterns(m, tf) {
  const cs = await loadCandles(m.s, tf, 120), closed = cs.slice(0, -1), hits = [];
  const atr = calcATR(closed);
  if (atr > 0) { if (tf === '1h') S.atrCache[m.s] = atr; else S.atr15Cache[m.s] = atr; }
  const b = poolBt(m, tf), lookback = tf === '15m' ? 24 : 12;
  if (b && closed.length > 50) {
    const ind = indicators(closed);
    for (let i = Math.max(50, closed.length - lookback); i < closed.length; i++) {
      const used = new Set();
      qualified(closed, ind, i).forEach(p => {
        if (used.has(p.side)) return; used.add(p.side);
        const st = b[p.side];
        if (!st || st.n < BT_MIN_N || st.w / st.n < 0.42) return;
        const edge = st.w / st.n, adxNow = isFinite(ind.adx[i]) ? ind.adx[i] : 0;
        const baseScore = Math.round(clamp(62 + clamp((edge - 0.40) * 100, 0, 15) + clamp((p.vol - 1) * 6, 0, 6) + (adxNow >= 30 ? 5 : adxNow >= 22 ? 3 : 0), 55, 90));
        hits.push({ id: `p|${m.n}|${tf}|${p.name}|${closed[i].time}`, title: `${p.name} on ${m.n} (${tf})`, symbol: m.n, sym: m.s, tf, side: p.side, score: baseScore, tags: ['Candle', tf.toUpperCase()], ts: (closed[i].time + TFSEC[tf]) * 1000, link: '', cat: 'pattern', hypo: hypoOutcome(closed, ind, i, p.side) });
      });
    }
  }
  S.pats = S.pats.filter(p => !(p.symbol === m.n && p.tf === tf)).concat(hits.filter(h => Date.now() - h.ts < 12 * 3600e3));
}
let busyScan = false;
async function scanPatterns() {
  if (busyScan) return; busyScan = true;
  try {
    for (const m of ALL) for (const tf of ['15m', '1h']) { try { await scanSymbolPatterns(m, tf); } catch (e) { S.errors['scan ' + m.s + tf] = e.message; } }
    S.last.scan = Date.now();
  } finally { busyScan = false; }
}

/* ---- news ---- */
function toItem(title, link, ts, sourceName = '') {
  title = String(title || '').replace(/<[^>]+>/g, '').trim();
  if (!title) return null;
  let cat = 'crypto';
  if (/\b(fed|fomc|powell|cpi|pce|rates?|macro|inflation|nfp|treasury)\b/i.test(title)) cat = 'macro';
  if (/\b(gold|xaut|xau|bullion|paxg|tether.?gold)\b/i.test(title)) cat = 'gold';
  return { id: 'n|' + title.toLowerCase().slice(0, 70), title, link: link || '', cat, ts: ts || 0, sourceName, ...score(title) };
}
const unCdata = s => String(s || '').replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g, '$1').replace(/&amp;/g, '&').replace(/&quot;/g, '"').replace(/&#39;|&apos;/g, "'").replace(/&lt;/g, '<').replace(/&gt;/g, '>').trim();
function parseRss(xml, name) {
  const out = [];
  (xml.match(/<(item|entry)[\s>][\s\S]*?<\/(item|entry)>/g) || []).slice(0, 30).forEach(it => {
    const g = tag => { const m = it.match(new RegExp('<' + tag + '[^>]*>([\\s\\S]*?)</' + tag + '>', 'i')); return m ? unCdata(m[1]) : ''; };
    const href = (it.match(/<link[^>]*href=["']([^"']+)["']/i) || [])[1];
    out.push(toItem(g('title'), href || g('link'), Date.parse(g('pubDate') || g('published') || g('updated') || g('dc:date')) || 0, name));
  });
  return out;
}
const rss = (url, name) => async () => parseRss(await fj(url, 7000, true), name);
const NEWS = [
  { name: 'cryptocurrency.cv', gap: 5000, fn: async () => { const j = await fj('https://cryptocurrency.cv/api/news?limit=35'); const a = j.articles || j.data || (Array.isArray(j) ? j : []); return a.map(x => toItem(x.title || x.headline, x.link || x.url, Date.parse(x.pubDate || x.published_at || x.publishedAt || ''), x.source || 'cryptocurrency.cv')); } },
  { name: 'CryptoCompare', gap: 5000, fn: async () => (await fj('https://min-api.cryptocompare.com/data/v2/news/?lang=EN')).Data.slice(0, 45).map(a => toItem(a.title, a.url, a.published_on * 1000, (a.source_info && a.source_info.name) || 'CryptoCompare')) },
  { name: 'CryptoCompare BTC/ETH wire', gap: 5000, fn: async () => (await fj('https://min-api.cryptocompare.com/data/v2/news/?lang=EN&categories=BTC,ETH,Regulation,Market,Trading')).Data.slice(0, 40).map(a => toItem(a.title, a.url, a.published_on * 1000, 'CryptoCompare wire')) },
  { name: 'CoinDesk', gap: 30000, fn: rss('https://www.coindesk.com/arc/outboundfeeds/rss/', 'CoinDesk') },
  { name: 'CoinTelegraph', gap: 30000, fn: rss('https://cointelegraph.com/rss', 'CoinTelegraph') },
  { name: 'Bitcoin Magazine', gap: 45000, fn: rss('https://bitcoinmagazine.com/.rss/full/', 'Bitcoin Magazine') },
  { name: 'Binance announcements', gap: 20000, fn: async () => { const j = await fj('https://www.binance.com/bapi/composite/v1/public/cms/article/list/query?type=1&catalogId=48&pageNo=1&pageSize=15'); const a = (j.data && j.data.catalogs && j.data.catalogs[0] && j.data.catalogs[0].articles) || []; return a.map(x => toItem(x.title, 'https://www.binance.com/en/support/announcement/' + (x.code || ''), x.releaseDate || 0, 'Binance')); } },
  { name: 'GDELT', gap: 90000, fn: async () => { const q = encodeURIComponent('(bitcoin OR ethereum OR crypto OR ETF OR election OR ceasefire OR war OR sanctions OR tariffs OR "central bank" OR "interest rate" OR RBI OR Fed) sourcelang:english'); const j = await fj(`https://api.gdeltproject.org/api/v2/doc/doc?query=${q}&mode=artlist&format=json&maxrecords=50&timespan=6h&sort=datedesc`); return (j.articles || []).map(a => { const m = /^(\d{4})(\d\d)(\d\d)T(\d\d)(\d\d)(\d\d)/.exec(a.seendate || ''); return toItem(a.title, a.url, m ? Date.UTC(+m[1], m[2] - 1, +m[3], +m[4], +m[5], +m[6]) : 0, a.domain || 'GDELT'); }); } }
];
[
  ['Decrypt', 'https://decrypt.co/feed', 45e3], ['The Block', 'https://www.theblock.co/rss.xml', 45e3], ['Blockworks', 'https://blockworks.co/feed', 60e3],
  ['DL News', 'https://www.dlnews.com/arc/outboundfeeds/rss/', 60e3], ['Federal Reserve', 'https://www.federalreserve.gov/feeds/press_all.xml', 90e3],
  ['Fed speeches', 'https://www.federalreserve.gov/feeds/speeches.xml', 120e3], ['CNBC top', 'https://www.cnbc.com/id/100003114/device/rss/rss.html', 60e3],
  ['CNBC markets', 'https://www.cnbc.com/id/100727362/device/rss/rss.html', 60e3], ['MarketWatch', 'https://feeds.marketwatch.com/marketwatch/topstories/', 60e3],
  ['Yahoo Finance', 'https://finance.yahoo.com/news/rssindex', 60e3], ['Bloomberg markets', 'https://feeds.bloomberg.com/markets/news.rss', 60e3],
  ['ForexLive', 'https://www.forexlive.com/feed/news', 45e3], ['FXStreet', 'https://www.fxstreet.com/rss/news', 60e3],
  ['Economic Times', 'https://economictimes.indiatimes.com/markets/rssfeeds/1977021501.cms', 90e3], ['BBC world', 'https://feeds.bbci.co.uk/news/world/rss.xml', 90e3],
  ['Al Jazeera', 'https://www.aljazeera.com/xml/rss/all.xml', 90e3], ['US Treasury', 'https://home.treasury.gov/rss/press-releases', 120e3],
  ['SEC', 'https://www.sec.gov/news/pressreleases.rss', 120e3], ['CFTC', 'https://www.cftc.gov/RSS/RSSGP/rssgp.xml', 120e3],
  ['BLS', 'https://www.bls.gov/feed/bls_latest.rss', 180e3], ['White House', 'https://www.whitehouse.gov/news/feed/', 120e3],
  ['Google News: bitcoin', 'https://news.google.com/rss/search?q=bitcoin&hl=en-US&gl=US&ceid=US:en', 45e3],
  ['Google News: crypto ETF', 'https://news.google.com/rss/search?q=crypto+ETF&hl=en-US&gl=US&ceid=US:en', 60e3],
  ['Google News: gold', 'https://news.google.com/rss/search?q=gold+price&hl=en-US&gl=US&ceid=US:en', 60e3]
].forEach(([name, url, gap]) => NEWS.push({ name: 'Feed: ' + name, gap, fn: rss(url, name) }));
if (ENV.CRYPTOPANIC_KEY) NEWS.push({ name: 'CryptoPanic', gap: 15000, fn: async () => (await fj(`https://cryptopanic.com/api/v1/posts/?auth_token=${encodeURIComponent(ENV.CRYPTOPANIC_KEY)}&currencies=BTC,ETH&public=true`)).results.map(a => toItem(a.title, a.url, Date.parse(a.published_at), (a.source && a.source.title) || 'CryptoPanic')) });
NEWS.forEach(n => { n.at = 0; n.busy = false; n.fails = 0; n.ok = 0; });

let lastFlashAt = 0, newsDirty = false, lastVerify = 0, busyVerify = false;
function ingestNews(items) {
  const seen = new Set(S.rawNews.map(i => i.id));
  const fresh = items.filter(i => i && !seen.has(i.id));
  if (fresh.length) newsDirty = true;
  const s2 = new Set();
  S.rawNews = [...items, ...S.rawNews].filter(i => i && !s2.has(i.id) && s2.add(i.id)).sort((a, b) => (b.ts || 0) - (a.ts || 0)).slice(0, 300);
  if (!fresh.length) return;
  const known = new Set(S.seenNews), now = Date.now(), boot = now - S.started < 20000;
  const cand = fresh.filter(n => n.side !== 'U' && n.ts && now - n.ts < 20 * 60e3 && !known.has(n.id));
  cand.forEach(n => S.seenNews.push(n.id));
  if (boot || !cand.length) return;
  const btc = cand.filter(n => RE_BTC.test(n.title)).sort((a, b) => b.score - a.score)[0];
  if (btc && now - lastFlashAt > 20000) {
    lastFlashAt = now;
    push(`⚡ BTC Flash · ${btc.side === 'L' ? 'BULLISH' : 'BEARISH'} · ${btc.score}`, btc.title + (btc.sourceName ? '\n' + btc.sourceName : ''), false);
  }
}
async function runSource(n) {
  if (n.busy) return; n.busy = true; n.at = Date.now();
  try { const items = (await n.fn()).filter(Boolean); n.fails = 0; n.ok = Date.now(); ingestNews(items); }
  catch (e) { n.fails++; S.errors['news ' + n.name] = e.message; }
  finally { n.busy = false; }
}
async function verifyNews(all) {
  const now = Date.now(), cand = [];
  all.forEach(i => {
    if (!i.ts || now - i.ts > 90 * 60e3 || i.ts - now > 5 * 60e3) return;
    if (i.side === 'U' || Math.abs(i.raw) < 2 || RUMOR.test(i.title)) return;
    if (i.pos > 0 && i.neg < 0) return;
    targetsFor(i).forEach(t => cand.push({ i, t }));
  });
  cand.sort((a, b) => Math.abs(b.i.raw) - Math.abs(a.i.raw)); cand.length = Math.min(cand.length, 16);
  const cache = {}, getC = s => cache[s] || (cache[s] = loadCandles(s, '1m', 150).catch(() => null));
  const out = await Promise.all(cand.map(async ({ i, t }) => {
    const cs = await getC(t.mkt.s); if (!cs || cs.length < 20) return null;
    const k = cs.find(x => x.time * 1000 + 60000 >= i.ts); if (!k) return null;
    const px0 = k.close, pxN = cs[cs.length - 1].close, px5 = cs[Math.max(0, cs.length - 6)].close, d = t.side === 'L' ? 1 : -1;
    const react = d * (pxN - px0) / px0, mom = d * (pxN - px5) / px5;
    const atrPct = S.atrCache[t.mkt.s] ? S.atrCache[t.mkt.s] / pxN : (t.mkt.gold ? 0.0025 : 0.004);
    if (react < 0.25 * atrPct || react > 2 * atrPct || mom < 0) return null;
    const sc = Math.round(clamp(60 + Math.min(15, Math.abs(i.raw) * 3) + (i.confirmed ? 5 : 0) + Math.min(8, react / atrPct * 8), 0, 92));
    return { ...i, id: i.id + '|' + t.page, page: t.page, tgt: t.mkt, side: t.side, geo: false, cat: t.page === 'gold' ? 'gold' : 'crypto', score: sc };
  }));
  return out.filter(Boolean);
}
async function verifyAndEvaluate() {
  if (busyVerify) return; busyVerify = true; lastVerify = Date.now(); newsDirty = false;
  try {
    const v = await verifyNews(S.rawNews.slice(0, 45)), m = new Map(S.news.map(x => [x.id, x]));
    v.forEach(x => m.set(x.id, x));
    S.news = [...m.values()].filter(x => S.trades[x.id + '|' + x.page] || Date.now() - x.ts < 6 * 3600e3).slice(0, 40);
  } catch (e) { S.errors.verify = e.message; } finally { busyVerify = false; }
  evaluate();
}
async function newsTick() {
  const now = Date.now();
  const due = NEWS.filter(n => !n.busy && now - n.at >= n.gap * (n.fails >= 3 ? 6 : 1));
  if (due.length) await Promise.allSettled(due.map(runSource));
  if (newsDirty || Date.now() - lastVerify > 20000) verifyAndEvaluate();
}

/* ---- scoring gates, paper entries, trade tracking ---- */
function onPage(n, page) {
  if (n.tgt) return n.page === page;
  if (n.cat === 'pattern') return page === 'gold' ? GOLD_SET.has(n.symbol) : !GOLD_SET.has(n.symbol);
  if (page === 'crypto') return n.cat !== 'gold';
  return n.cat === 'gold' || n.cat === 'macro' || ['Gold', 'Macro', 'World', 'Election'].some(t => n.tags.includes(t));
}
function assetFor(n, page) {
  if (n.tgt) return n.tgt;
  if (n.sym) return ALL.find(m => m.s === n.sym);
  if (n.cat === 'pattern') return ALL.find(m => m.n === n.symbol);
  if (page === 'gold') return MARKETS.gold[0];
  return /\b(eth|ether|ethereum)\b/i.test(n.title) && !/\b(btc|bitcoin)\b/i.test(n.title) ? MARKETS.crypto[1] : MARKETS.crypto[0];
}
function tagStats() {
  const o = {};
  Object.values(S.trades).forEach(t => { if (!t.res) return; (t.tags.length ? t.tags : ['Other']).concat(['All']).forEach(g => { const x = o[g] || (o[g] = { n: 0, w: 0 }); x.n++; if (t.res === 'win') x.w++; }); });
  return o;
}
function adj(n) { const st = tagStats(); let a = 0, c = 0; n.tags.forEach(t => { const x = st[t]; if (x && x.n >= 5) { a += (x.w / x.n - 0.5) * 20; c++; } }); return c ? Math.round(clamp(a / c, -8, 8)) : 0; }
function enrichConfluence(n, page) {
  const m = assetFor(n, page);
  if (!m) return { ...n, page, confluence: [], passFilter: true };
  const st = S.mtf[m.s] || {}, fl = getFlowRatio(m.s), d = n.side === 'L' ? 1 : -1;
  let bonus = 0;
  const h1 = st['1h'] === d, h4 = st['4h'] === d, opp = st['1h'] === -d && st['4h'] === -d;
  if (h1) bonus += 4; if (h4) bonus += 5; if (opp) bonus -= 8;
  const flowOk = fl.tot > 5000 && ((d > 0 && fl.buyPct >= 54) || (d < 0 && fl.buyPct <= 46));
  const flowBad = fl.tot > 15000 && ((d > 0 && fl.buyPct <= 40) || (d < 0 && fl.buyPct >= 60));
  if (flowOk) bonus += 4; if (flowBad) bonus -= 6;
  const p = S.prices[m.s];
  if (p && st.vwap1h && ((d > 0 && p.px >= st.vwap1h) || (d < 0 && p.px <= st.vwap1h))) bonus += 2;
  const passFilter = (h1 || h4) && !flowBad;                  // 1H/4H alignment + order-flow check are always on
  return { ...n, page, score: clamp(n.score + bonus + adj(n), 0, 99), passFilter };
}
function getLevels(sym, e, side, tf) {
  const d = side === 'L' ? 1 : -1, atr = (tf === '15m' && S.atr15Cache[sym]) ? S.atr15Cache[sym] : S.atrCache[sym];
  if (atr > 0) return { sl: e - d * atr * 1.5, tp1: e + d * atr * 2.25, tp2: e + d * atr * 3, mode: 'ATR' };
  const L = FIXED_LEVELS[sym] || { tp: 20, sl: 30 };
  return { sl: e - d * L.sl, tp1: e + d * L.tp, tp2: e + d * L.tp * 1.5, mode: 'FIX' };
}
function lockOne(n) {
  const key = n.id + '|' + n.page;
  if (S.trades[key] || n.side === 'U') return;
  const m = assetFor(n, n.page), p = m && S.prices[m.s];
  if (!p) return;
  const e = p.px, lv = getLevels(m.s, e, n.side, n.tf || '1h');
  S.trades[key] = { id: n.id, page: n.page, title: n.title, tags: n.tags || [], side: n.side, sym: m.s, n: m.n, score: n.score, entry: e, sl: lv.sl, tp1: lv.tp1, tp2: lv.tp2, mode: lv.mode, ts: Date.now(), st: 'open', res: '', pnl: 0, rMult: 0 };
  saveState();
  if (Date.now() - n.ts < 30 * 60e3 && !S.sent[key]) {
    S.sent[key] = Date.now();
    const dec = e >= 100 ? 2 : 4;
    push(`🚨 LIVE ${n.side === 'L' ? 'LONG' : 'SHORT'} ${m.n} · score ${n.score}`, `Entry ${fmt(e, dec)} · SL ${fmt(lv.sl, dec)} · TP ${fmt(lv.tp1, dec)}\n${String(n.title).slice(0, 100)}`, true);
  }
}
function evaluate() {
  S.last.evalAt = Date.now();
  const items = [...S.news, ...S.pats];
  ['crypto', 'gold'].forEach(page => {
    items.filter(n => onPage(n, page))
      .map(n => enrichConfluence({ ...n, side: n.geo && page === 'gold' ? flip(n.side) : n.side }, page))
      .filter(n => n.passFilter && n.score >= MIN_SCORE && n.side !== 'U' && Date.now() - n.ts < 30 * 60e3)
      .forEach(lockOne);
  });
}
function trackTrades(sym) {
  const now = Date.now(); let ch = false; const closed = [];
  for (const t of Object.values(S.trades)) {
    if (t.done || t.sym !== sym) continue;
    const p = S.prices[t.sym]; if (!p) continue;
    const d = t.side === 'L' ? 1 : -1, px = p.px, risk = Math.abs(t.entry - t.sl) || 1;
    t.pnl = d * (px - t.entry) / t.entry * 100; t.rMult = d * (px - t.entry) / risk;
    if (d * (px - t.sl) <= 0) { t.st = 'sl'; t.res = t.res || 'loss'; t.done = 1; }
    else if (d * (px - t.tp1) >= 0) { t.st = 'tp1'; t.res = t.res || 'win'; t.done = 1; }
    else if (now - t.ts > 864e5) { t.st = 'expired'; t.res = t.res || (t.pnl > 0 ? 'win' : 'loss'); t.done = 1; }
    if (t.done) { t.closedAt = now; ch = true; closed.push(t); }
  }
  if (ch) {
    saveState();
    closed.forEach(t => push(`${t.res === 'win' ? '✅ WIN' : '❌ LOSS'} ${t.n} ${t.side === 'L' ? 'LONG' : 'SHORT'} · ${t.st === 'tp1' ? 'TP Hit' : t.st === 'sl' ? 'SL Hit' : 'Closed'}`, `${fmtP(t.pnl)} · ${t.title}`, t.res === 'win'));
  }
}

/* ---- web status page ---- */
function stats() {
  const cl = Object.values(S.trades).filter(t => t.done), w = cl.filter(t => t.res === 'win').length;
  return { closed: cl.length, wins: w, winRate: cl.length ? Math.round(w / cl.length * 100) : null };
}
function snapshot() {
  const age = t => t ? Math.round((Date.now() - t) / 1000) + 's ago' : 'not yet';
  return {
    ok: true, uptimeMin: Math.round((Date.now() - S.started) / 60000), minScore: MIN_SCORE,
    alerts: { ntfy: !!ENV.NTFY_TOPIC, telegram: !!(ENV.TELEGRAM_BOT_TOKEN && ENV.TELEGRAM_CHAT_ID) },
    last: { prices: age(S.last.px), patternScan: age(S.last.scan), trend: age(S.last.mtf), backtest: age(S.last.bt) },
    prices: Object.fromEntries(Object.entries(S.prices).map(([k, v]) => [k, v.px])),
    openTrades: Object.values(S.trades).filter(t => !t.done).map(t => ({ n: t.n, side: t.side, score: t.score, entry: t.entry, sl: t.sl, tp: t.tp1, pnl: +t.pnl.toFixed(2), title: t.title })),
    history: stats(), recentAlerts: S.log.slice(-15).reverse(), problems: S.errors
  };
}
const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://x');
  const send = (code, body, type = 'application/json') => { res.writeHead(code, { 'content-type': type, 'access-control-allow-origin': '*' }); res.end(typeof body === 'string' ? body : JSON.stringify(body, null, 2)); };
  if (url.pathname === '/health') return send(200, 'ok', 'text/plain');
  if (url.pathname === '/test') { const ok = await push('✅ Test alert', 'Your signal server can reach your phone.', true); return send(ok ? 200 : 500, { sent: ok, hint: ok ? 'Check your phone.' : 'Set NTFY_TOPIC or TELEGRAM_BOT_TOKEN + TELEGRAM_CHAT_ID in Variables.' }); }
  if (url.pathname === '/api/state') return send(200, snapshot());
  if (url.pathname === '/api/boot') return send(200, { now: Date.now(), news: S.rawNews.filter(n => n.side !== 'U').slice(0, 200), pats: S.pats, mtf: S.mtf, atr: S.atrCache, atr15: S.atr15Cache, bt: S.bt });
  if (url.pathname === '/api/news') return send(200, { now: Date.now(), items: S.rawNews.filter(n => n.side !== 'U').slice(0, 200) });
  const s = snapshot();
  send(200, `<!doctype html><meta name=viewport content="width=device-width,initial-scale=1"><title>Trade Signals Server</title><body style="font:15px system-ui;max-width:640px;margin:24px auto;padding:0 14px"><h2>Trade Signals Server</h2><p>Running ${s.uptimeMin} min · confirmed signals need score ${s.minScore}+ · phone alerts: ${s.alerts.ntfy || s.alerts.telegram ? 'ON' : '<b style=color:#c00>NOT SET UP</b>'}</p><p><a href="/test">Send test alert</a> · <a href="/api/state">Full status (JSON)</a></p><pre style="white-space:pre-wrap;background:#f3f3f3;padding:12px;border-radius:8px">${JSON.stringify({ last: s.last, prices: s.prices, openTrades: s.openTrades, history: s.history }, null, 2)}</pre><p>© Hande Shubam</p>`, 'text/html');
});

/* ---- start ---- */
for (const sig of ['SIGTERM', 'SIGINT']) process.on(sig, () => { log('shutting down, saving state'); saveState(); process.exit(0); });
process.on('uncaughtException', e => log('uncaught', e && e.stack || e));
process.on('unhandledRejection', e => log('unhandled', e && e.stack || e));
async function main() {
  loadState();
  server.listen(PORT, () => log('status page on port', PORT));
  log('alerts:', ENV.NTFY_TOPIC ? 'ntfy' : '', ENV.TELEGRAM_BOT_TOKEN ? 'telegram' : '', !ENV.NTFY_TOPIC && !ENV.TELEGRAM_BOT_TOKEN ? 'NONE SET (set NTFY_TOPIC)' : '');
  await pollMarket();
  refreshMTF().then(() => runBacktest()).then(() => scanPatterns()).then(evaluate);
  setInterval(pollMarket, 3000);
  setInterval(() => refreshMTF(), 90e3);
  setInterval(() => runBacktest(), 30 * 60e3);
  setInterval(() => scanPatterns().then(evaluate), 60e3);
  setInterval(newsTick, 2500);
  setInterval(evaluate, 5000);
  setInterval(saveState, 15000);
  if (ENV.QUIET_START !== '1' && (ENV.NTFY_TOPIC || ENV.TELEGRAM_BOT_TOKEN)) push('✅ Signal server started', `Watching BTC, ETH, XAUT, PAXG · confirmed signals need ${MIN_SCORE}+`, false);
}
if (require.main === module) main();
else module.exports = { S, evaluate, trackTrades, scanSymbolPatterns, scanPatterns, pollMarket, refreshMTF, runBacktest, ingestNews, toItem, push, ALL, flowWin, snapshot, MIN_SCORE };
