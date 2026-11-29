(() => {
'use strict';

/*SHA_START*/
function sha256(s) {
  const b = new TextEncoder().encode(s), l = b.length;
  const primes = [];
  for (let n = 2; primes.length < 64; n++) if (primes.every(p => n % p)) primes.push(n);
  const K = primes.map(p => Math.floor((Math.cbrt(p) % 1) * 4294967296) >>> 0);
  let h = primes.slice(0, 8).map(p => Math.floor((Math.sqrt(p) % 1) * 4294967296) >>> 0);
  const nb = ((l + 9 + 63) >> 6) << 6;
  const m = new Uint8Array(nb);
  m.set(b); m[l] = 0x80;
  const dv = new DataView(m.buffer);
  dv.setUint32(nb - 8, Math.floor(l * 8 / 4294967296));
  dv.setUint32(nb - 4, (l * 8) >>> 0);
  const w = new Uint32Array(64);
  for (let o = 0; o < nb; o += 64) {
    for (let i = 0; i < 16; i++) w[i] = dv.getUint32(o + i * 4);
    for (let i = 16; i < 64; i++) {
      const a = w[i - 15], c = w[i - 2];
      const s0 = ((a >>> 7) | (a << 25)) ^ ((a >>> 18) | (a << 14)) ^ (a >>> 3);
      const s1 = ((c >>> 17) | (c << 15)) ^ ((c >>> 19) | (c << 13)) ^ (c >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let [a, b2, c, d, e, f, g, hh] = h;
    for (let i = 0; i < 64; i++) {
      const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
      const ch = (e & f) ^ (~e & g);
      const t1 = (hh + S1 + ch + K[i] + w[i]) >>> 0;
      const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
      const mj = (a & b2) ^ (a & c) ^ (b2 & c);
      const t2 = (S0 + mj) >>> 0;
      hh = g; g = f; f = e; e = (d + t1) >>> 0; d = c; c = b2; b2 = a; a = (t1 + t2) >>> 0;
    }
    h = [h[0] + a, h[1] + b2, h[2] + c, h[3] + d, h[4] + e, h[5] + f, h[6] + g, h[7] + hh].map(x => x >>> 0);
  }
  return h.map(x => x.toString(16).padStart(8, '0')).join('');
}
/*SHA_END*/

/*MATH_START*/
const AD = '٠١٢٣٤٥٦٧٨٩';
const ar = x => String(x).replace(/[0-9]/g, d => AD[+d]);
const ri = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
const pick = a => a[ri(0, a.length - 1)];
const shuffle = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = ri(0, i); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) { const t = a % b; a = b; b = t; } return a || 1; };
const R = (n, d = 1) => { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d); return { n: n / g, d: d / g }; };
const rEq = (a, b) => a.n === b.n && a.d === b.d;

/* operands */
const F = (n, d, neg = false) => ({ k: 'f', n, d, neg });
const I = (v, neg = false) => ({ k: 'i', v, neg });
const Mx = (w, n, d, neg = false) => ({ k: 'm', w, n, d, neg });
const D = (u, sc, neg = false) => ({ k: 'd', u, sc, neg });
const imp = x => x.k === 'f' ? { n: x.n, d: x.d } : x.k === 'i' ? { n: x.v, d: 1 } : x.k === 'm' ? { n: x.w * x.d + x.n, d: x.d } : { n: x.u, d: Math.pow(10, x.sc) };

/* html */
const DIV = '<span class="o">÷</span>', MUL = '<span class="o">×</span>', EQ = '<span class="o">=</span>';
const num = x => `<span class="n">${ar(x)}</span>`;
const fr = (n, d, c) => `<span class="fr${c ? ' ' + c : ''}"><span class="nu">${n}</span><span class="de">${d}</span></span>`;
const frN = (n, d, c) => fr(ar(n), ar(d), c);
const mixH = (w, n, d) => `<span class="mx">${num(w)}${frN(n, d)}</span>`;
const decStr = (u, sc) => {
  if (sc === 0) return ar(u);
  const s = String(u).padStart(sc + 1, '0');
  return ar(s.slice(0, -sc) + ',' + s.slice(-sc));
};
const decFromR = r => {
  for (let sc = 0; sc <= 3; sc++) { const p = Math.pow(10, sc); if (p % r.d === 0) return decStr(r.n * (p / r.d), sc); }
  return null;
};
const H = (x, paren) => {
  let body = x.k === 'f' ? frN(x.n, x.d) : x.k === 'i' ? num(x.v) : x.k === 'm' ? mixH(x.w, x.n, x.d) : `<span class="n">${decStr(x.u, x.sc)}</span>`;
  if (x.neg) body = '<span class="o">−</span>' + body;
  return `<span class="og">${paren && x.neg ? `<span class="pa">(</span>${body}<span class="pa">)</span>` : body}</span>`;
};
const resH = (r, fmt, neg) => {
  let body;
  if (fmt === 'dec') body = `<span class="n">${decFromR(r)}</span>`;
  else if (r.d === 1) body = num(r.n);
  else if (fmt === 'mix' && r.n > r.d) body = mixH(Math.floor(r.n / r.d), r.n % r.d, r.d);
  else body = frN(r.n, r.d);
  return (neg && r.n !== 0 ? '<span class="o">−</span>' : '') + body;
};
const ML = (...p) => `<div class="ml">${p.join(' ')}</div>`;
const sec = (t, m, h) => ({ t, m: m || [], h: h || '' });
const probH = p => ML(H(p.A, true), DIV, H(p.B, true));
const ansH = p => resH(p.ans.abs, p.fmt, p.ans.neg);

const rulesH = (aNeg, bNeg) => {
  const rows = [[0, 0, 'موجب ÷ موجب = موجب'], [1, 1, 'سالب ÷ سالب = موجب'], [0, 1, 'موجب ÷ سالب = سالب'], [1, 0, 'سالب ÷ موجب = سالب']];
  return '<ul class="rules">' + rows.map(([x, y, t]) => `<li class="${(+aNeg === x && +bNeg === y) ? 'on' : ''}">${t}</li>`).join('') + '</ul>';
};

/* step-by-step builders */
function divSteps(A, B, fmt) {
  const S = [];
  const a = imp(A), b = imp(B);
  const outNeg = A.neg !== B.neg;
  const hasMixed = A.k === 'm' || B.k === 'm';
  const hasInt = A.k === 'i' || B.k === 'i';
  const anyNeg = A.neg || B.neg;
  S.push(sec('نكتب المسألة كما هي.', [ML(H(A, true), DIV, H(B, true))]));
  if (hasMixed) {
    const L = [];
    for (const x of [A, B]) if (x.k === 'm') {
      L.push(ML(mixH(x.w, x.n, x.d), EQ, fr(`${num(x.w)} ${MUL} ${num(x.d)} + ${num(x.n)}`, num(x.d)), EQ, frN(x.w * x.d + x.n, x.d)));
    }
    S.push(sec('نحوّل كل عدد كسري إلى كسر غير حقيقي: نضرب العدد الصحيح في المقام ونضيف البسط، ونكتب الناتج فوق المقام نفسه.', L));
    S.push(sec('نعيد كتابة المسألة بالكسور غير الحقيقية.', [ML(frN(a.n, a.d), DIV, frN(b.n, b.d))]));
  }
  if (hasInt) {
    const L = [];
    for (const x of [A, B]) if (x.k === 'i') L.push(ML(num(x.v), EQ, frN(x.v, 1)));
    S.push(sec('نكتب العدد الصحيح على صورة كسر مقامه ١.', L));
  }
  if (anyNeg) {
    S.push(sec(`نحدّد إشارة الناتج أولاً بقاعدة الإشارات، ثم نكمل القسمة على القيم المطلقة. هنا الناتج ${outNeg ? 'سالب' : 'موجب'}.`, [], rulesH(A.neg, B.neg)));
  }
  S.push(sec('نقلب الكسر الثاني (نأخذ معكوسه الضربي) ونحوّل القسمة إلى ضرب.', [ML(frN(a.n, a.d), DIV, frN(b.n, b.d), EQ, frN(a.n, a.d), MUL, frN(b.d, b.n, 'hl'))]));
  const P = a.n * b.d, Q = a.d * b.n;
  S.push(sec('نضرب البسط في البسط والمقام في المقام.', [ML(frN(a.n, a.d), MUL, frN(b.d, b.n), EQ, fr(`${num(a.n)} ${MUL} ${num(b.d)}`, `${num(a.d)} ${MUL} ${num(b.n)}`), EQ, frN(P, Q))]));
  const g = gcd(P, Q);
  const r = { n: P / g, d: Q / g };
  if (g > 1) {
    S.push(sec(`نختصر البسط والمقام بقسمتهما على ${ar(g)} (القاسم المشترك الأكبر).`, [ML(frN(P, Q), EQ, fr(`${num(P)} ${DIV} ${num(g)}`, `${num(Q)} ${DIV} ${num(g)}`), EQ, r.d === 1 ? num(r.n) : frN(r.n, r.d))]));
  } else if (r.d === 1) {
    S.push(sec('المقام ١، فالناتج عدد صحيح.', [ML(frN(P, Q), EQ, num(r.n))]));
  }
  if (fmt === 'mix' && r.d > 1 && r.n > r.d) {
    const w = Math.floor(r.n / r.d), rem = r.n % r.d;
    S.push(sec(`الكسر غير حقيقي، فنحوّله إلى عدد كسري: ${ar(r.n)} ÷ ${ar(r.d)} = ${ar(w)} والباقي ${ar(rem)}.`, [ML(frN(r.n, r.d), EQ, mixH(w, rem, r.d))]));
  }
  const neg = outNeg && r.n !== 0;
  if (neg) S.push(sec('نضع إشارة الناتج السالبة أمام القيمة.', [ML(resH(r, fmt, true))]));
  return { steps: S, ans: { r: R(neg ? -r.n : r.n, r.d), abs: r, neg, fmt } };
}

function decSteps(A, B, ansR) {
  const S = [];
  const dSc = A.sc - B.sc;
  S.push(sec('نكتب المسألة.', [ML(H(A), DIV, H(B))]));
  S.push(sec('المقسوم عليه فيه منزلة عشرية واحدة، فنضرب المقسوم والمقسوم عليه في ١٠ لنجعل المقسوم عليه عدداً كلياً.', [
    ML(H(A), MUL, num(10), EQ, `<span class="n">${decStr(A.u, dSc)}</span>`),
    ML(H(B), MUL, num(10), EQ, num(B.u))
  ]));
  S.push(sec('نقسم الآن كما نقسم الأعداد الكلية، ونضع الفاصلة العشرية في الناتج في مكانها.', [
    ML(`<span class="n">${decStr(A.u, dSc)}</span>`, DIV, num(B.u), EQ, `<span class="n">${decFromR(ansR)}</span>`)
  ]));
  return S;
}

/* problem generators */
const mf = (minD, maxD, minN = 1, maxN = 9) => { let n, d; do { n = ri(minN, maxN); d = ri(minD, maxD); } while (n >= d || gcd(n, d) !== 1); return { n, d }; };
const mixed = () => { const f = mf(2, 8); return Mx(ri(1, 6), f.n, f.d); };
const diffMixed = () => { let a, b; do { a = mixed(); b = mixed(); } while (a.w === b.w && a.n === b.n && a.d === b.d); return { A: a, B: b, fmt: 'mix' }; };
const twoFr = (maxD, negA, negB) => { let a, b; do { a = mf(2, maxD); b = mf(2, maxD); } while (a.n === b.n && a.d === b.d); return { A: F(a.n, a.d, negA), B: F(b.n, b.d, negB), fmt: 'imp' }; };
const GEN = [
  [
    () => { const g = twoFr(9, false, false); g.fmt = 'mix'; return g; },
    () => { const a = mf(2, 9); return { A: F(a.n, a.d), B: I(ri(2, 6)), fmt: 'mix' }; },
    () => { const d = pick([7, 11, 13]), c = ri(1, 3), k = ri(2, 4); return { A: F(c * k, d, true), B: F(c, d, true), fmt: 'mix' }; }
  ],
  [
    () => { const f = mf(2, 5); return { A: mixed(), B: F(f.n, f.d), fmt: 'mix' }; },
    diffMixed,
    diffMixed
  ],
  null,
  [
    () => { const a = mf(2, 9); return { A: F(a.n, a.d), B: I(ri(2, 9)), fmt: 'imp' }; },
    () => { const f = mf(2, 9); return { A: I(ri(2, 9)), B: F(f.n, f.d), fmt: 'imp' }; },
    () => { const a = mf(2, 9); return { A: F(a.n, a.d, true), B: I(ri(2, 9)), fmt: 'imp' }; }
  ],
  [
    () => twoFr(12, true, true),
    () => twoFr(12, false, true),
    () => twoFr(12, true, false)
  ]
];
function genDec(two) {
  const db = ri(2, 9);
  for (;;) {
    if (!two) {
      const k = ri(2, 30), da = k * db;
      if (da % 10 === 0) continue;
      return { A: D(da, 1), B: D(db, 1), ans: R(k, 1) };
    }
    const k = ri(11, 99), da = k * db;
    if (k % 10 === 0 || da % 10 === 0 || da >= 1000) continue;
    return { A: D(da, 2), B: D(db, 1), ans: R(k, 10) };
  }
}
function makeProblem(sec, slot) {
  if (sec === 2) {
    const g = genDec(slot === 2);
    return { sec, kind: 'dec', A: g.A, B: g.B, fmt: 'dec', steps: decSteps(g.A, g.B, g.ans), ans: { r: g.ans, abs: g.ans, neg: false, fmt: 'dec' } };
  }
  const g = GEN[sec][slot]();
  const r = divSteps(g.A, g.B, g.fmt);
  return { sec, kind: 'div', A: g.A, B: g.B, fmt: g.fmt, steps: r.steps, ans: r.ans };
}

/* quiz options */
function quizOptions(p) {
  const cr = p.ans.r, a = imp(p.A), b = imp(p.B);
  const sgn = cr.n < 0 ? -1 : 1;
  const C = [];
  if (p.kind === 'div') {
    C.push(R(sgn * a.n * b.n, a.d * b.d), R(cr.d, cr.n), R(-cr.n, cr.d));
  } else {
    C.push(R(cr.n * 10, cr.d), R(cr.n, cr.d * 10), R(cr.n * 100, cr.d), R(cr.n, cr.d * 100));
  }
  C.push(R(cr.n + cr.d, cr.d), R(cr.n * 2, cr.d), R(cr.n, cr.d * 2), R(cr.n - cr.d, cr.d), R(cr.n + 1, cr.d), R(cr.n * 3, cr.d), R(cr.n + 2 * cr.d, cr.d));
  const ok = r => r.n !== 0 && !rEq(r, cr) && (p.kind === 'dec' ? (r.n > 0 && decFromR(r) !== null) : (Math.abs(r.n) <= 999 && r.d <= 999));
  const seen = new Set(), out = [];
  for (const c of C) {
    const key = c.n + '/' + c.d;
    if (ok(c) && !seen.has(key)) { seen.add(key); out.push(c); }
    if (out.length === 3) break;
  }
  const all = shuffle([cr, ...out]);
  return { opts: all, ci: all.findIndex(x => rEq(x, cr)) };
}
const optH = (r, p) => resH({ n: Math.abs(r.n), d: r.d }, p.fmt, r.n < 0);

/* answer parsing */
function parseAns(str) {
  let s = String(str).trim().replace(/[٠-٩]/g, d => AD.indexOf(d)).replace(/[−–—‐]/g, '-').replace(/[٫,،]/g, '.').replace(/[÷⁄∕]/g, '/').replace(/\s+/g, ' ');
  let neg = false;
  if (s[0] === '-') { neg = true; s = s.slice(1).trim(); }
  let m, r, raw = null;
  if ((m = s.match(/^(\d+) (\d+)\s*\/\s*(\d+)$/))) { const d = +m[3]; if (!d) return null; r = R(+m[1] * d + +m[2], d); }
  else if ((m = s.match(/^(\d+)\s*\/\s*(\d+)$/))) { const d = +m[2]; if (!d) return null; raw = { n: +m[1], d }; r = R(+m[1], d); }
  else if ((m = s.match(/^(\d+)(?:\.(\d+))?$/))) { const f = m[2] || ''; if (f.length > 6) return null; r = R(+(m[1] + f), Math.pow(10, f.length)); }
  else return null;
  if (neg) r = R(-r.n, r.d);
  return { r, raw };
}
/*MATH_END*/

/* ================= app ================= */
if (typeof document === 'undefined') { return; }

const $ = (s, r = document) => r.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
let cfg = { salt: '', hash: '' };
try { cfg = JSON.parse(document.getElementById('cfg').textContent); } catch (e) {}
const app = document.getElementById('app');
const S = { teacher: false, unlocked: false, tab: 0 };
try { S.unlocked = !!cfg.hash && sessionStorage.getItem('mr_ok') === cfg.hash; } catch (e) {}
const isLocked = () => !!cfg.hash && !S.unlocked && !S.teacher;
const reduced = () => { try { return matchMedia('(prefers-reduced-motion: reduce)').matches; } catch (e) { return false; } };

const KW_TEL = '+96569943365', EG_TEL = '+٢٠١٠٢٣٠٨٣٢٢٧';
const KW_URL = 'https://wa.me/96569943365', EG_URL = 'https://wa.me/message/3SK6HSHQFVALJ1';
const contactRow = (tel, url) => `<div class="row"><span class="tel" dir="ltr">${tel}</span><a href="${url}" target="_blank" rel="noopener" aria-label="فتح محادثة واتساب مع مهندسة الرياضيات">للتواصل اضغط هنا</a></div>`;
const contactBoth = () => `<aside class="contact"><div class="who">مهندسة الرياضيات</div>${contactRow(KW_TEL, KW_URL)}${contactRow(EG_TEL, EG_URL)}</aside>`;
const contactEg = () => `<aside class="contact"><div class="who">مهندسة الرياضيات</div>${contactRow(EG_TEL, EG_URL)}</aside>`;

const SECS = [
  { short: 'الكسور البسيطة', title: 'فكرة استخدام المعكوس الضربي في قسمة الكسور البسيطة', idea: 'قسمة كسر على كسر = ضرب الكسر الأول في مقلوب الكسر الثاني (المعكوس الضربي).', hint: 'اقلب الكسر الثاني ثم اضرب البسط في البسط والمقام في المقام.' },
  { short: 'الأعداد الكسرية', title: 'فكرة قسمة الأعداد الكسرية (تحويلها إلى كسور مركبة)', idea: 'لتحويل العدد الكسري إلى كسر مركب، نضرب العدد الصحيح في المقام ونضيف البسط، ثم نضع الناتج فوق المقام الأصلي، ثم نطبق قاعدة القسمة.', hint: 'حوّل كل عدد كسري إلى كسر غير حقيقي أولاً، ثم اقلب الكسر الثاني.' },
  { short: 'الأعداد العشرية', title: 'فكرة قسمة الأعداد العشرية', idea: 'عند القسمة على عدد عشري، نضرب المقسوم والمقسوم عليه في قوى العدد ١٠ (مثل ١٠ أو ١٠٠) لجعل المقسوم عليه عدداً كلياً، ثم نقسم.', hint: 'اضرب المقسوم والمقسوم عليه في ١٠ حتى يصبح المقسوم عليه عدداً صحيحاً.' },
  { short: 'عدد نسبي ÷ صحيح', title: 'فكرة قسمة عدد نسبي على عدد صحيح (أو العكس)', idea: 'عند قسمة كسر على عدد صحيح، نضرب الكسر في مقلوب العدد الصحيح (١/العدد). وعند قسمة عدد صحيح على كسر، نضرب العدد الصحيح في مقلوب الكسر.', hint: 'اكتب العدد الصحيح على صورة كسر مقامه ١، ثم اقلب الكسر الثاني.' },
  { short: 'الإشارات السالبة', title: 'فكرة قسمة الأعداد النسبية مع الإشارات السالبة (قاعدة الإشارات في القسمة)', idea: 'عند قسمة عددين نسبيين نحدّد الإشارة أولاً بالقاعدة التالية:', hint: 'حدّد إشارة الناتج بقاعدة الإشارات، ثم اقسم القيم المطلقة.' }
];

const bind = (root = app) => {
  root.querySelectorAll('[data-go]').forEach(b => b.addEventListener('click', () => { location.hash = b.dataset.go; }));
};
const page = (inner, cls = '') => { app.innerHTML = `<div class="page ${cls}">${inner}</div>`; bind(); };

let demoTimer = null;
function stopDemo() { if (demoTimer) { clearInterval(demoTimer); demoTimer = null; } }

/* ---------- home ---------- */
const lockSvg = '<svg class="lock" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="4" y="10" width="16" height="11" rx="3"/><path d="M8 10V7a4 4 0 0 1 8 0v3"/></svg>';
function homeView() {
  const lk = cfg.hash ? lockSvg : '';
  page(`
    <header class="hero">
      <div class="grade">الصف الثامن 8</div>
      <h1>قسمة الأعداد النسبية</h1>
      <p class="lead">كسور، أعداد كسرية، أعداد عشرية، وإشارات سالبة: خمس أفكار تُشرح خطوة بخطوة ثم تُختبر.</p>
      <div><div class="demo" id="demo" aria-hidden="true"></div><div class="cap muted" id="demoCap" style="text-align:center"></div></div>
      <div class="brand">مهندسة الرياضيات</div>
    </header>
    <section class="cards" aria-label="الأقسام">
      <button class="pick" data-go="explain" type="button">
        <h2>${lk}شرح تفاعلي</h2>
        <p>أمثلة بأرقام تتغير في كل مرة، تتابعها خطوة خطوة، ثم تدريب بعد كل فكرة.</p>
        <span class="go">ابدأ الشرح ←</span>
      </button>
      <button class="pick" data-go="quiz" type="button">
        <h2>${lk}الاختبار</h2>
        <p>١٠ أسئلة من أفكار الدرس بأرقام جديدة، يبدأ بكتابة اسمك.</p>
        <span class="go">ابدأ الاختبار ←</span>
      </button>
    </section>
    <div class="foot"><span>مهندسة الرياضيات</span>${S.teacher ? '<button class="linkish" data-go="teacher" type="button">لوحة المعلم</button>' : ''}</div>
  `);
  startDemo();
}
function startDemo() {
  const box = $('#demo'), cap = $('#demoCap');
  if (!box) return;
  const a = mf(2, 9);
  let b; do { b = mf(2, 9); } while (b.n === a.n && b.d === a.d);
  let st = 0;
  const draw = () => {
    box.innerHTML = `<span class="ml">${frN(a.n, a.d)}</span><span class="o">${st ? '×' : '÷'}</span><span class="flipbox ml">${st ? frN(b.d, b.n, 'hl') : frN(b.n, b.d)}</span>`;
    cap.textContent = st ? 'نقلب الكسر الثاني ونضرب' : 'القسمة على كسر';
  };
  if (reduced()) { st = 1; draw(); return; }
  draw();
  demoTimer = setInterval(() => {
    const fb = $('.flipbox', box);
    if (!fb) return;
    fb.classList.add('go');
    setTimeout(() => { st = 1 - st; draw(); }, 230);
  }, 2800);
}

/* ---------- gate ---------- */
function gateView(target) {
  page(`
    <div class="gate panel">
      <h2>كلمة السر</h2>
      <p class="muted">أدخل كلمة السر لدخول ${target === 'quiz' ? 'الاختبار' : 'الشرح التفاعلي'}.</p>
      <form id="gf" class="stack">
        <div class="field"><label for="pw">كلمة السر</label><input class="input" id="pw" type="password" autocomplete="off" dir="auto" required></div>
        <div class="msg bad" id="gm" role="alert"></div>
        <div class="row-w"><button class="btn" type="submit">دخول</button><button class="btn ghost" type="button" data-go="">الرئيسية</button></div>
      </form>
      <p class="muted">اطلب كلمة السر من المعلم.</p>
    </div>`);
  const f = $('#gf'), pw = $('#pw');
  pw.focus();
  f.addEventListener('submit', e => {
    e.preventDefault();
    if (sha256(cfg.salt + ':' + pw.value) === cfg.hash) {
      S.unlocked = true;
      try { sessionStorage.setItem('mr_ok', cfg.hash); } catch (er) {}
      render();
    } else {
      $('#gm').textContent = 'كلمة السر غير صحيحة، حاول مرة أخرى.';
      f.classList.remove('shake'); void f.offsetWidth; f.classList.add('shake');
      pw.select();
    }
  });
}

/* ---------- stepper ---------- */
const stepsLi = (steps, n, animLast) => steps.slice(0, n).map((s, i) =>
  `<li class="${animLast && i === n - 1 ? 'new' : ''}"><div><p class="st-t">${s.t}</p>${s.m.join('')}${s.h}</div></li>`).join('');
const finalH = p => `<div class="final"><span>الناتج النهائي:</span>${ML(ansH(p))}</div>`;

function mountStepper(host, sIdx, slot, title) {
  host.className = 'stp';
  host.innerHTML = `
    <div class="stp-head"><span class="tag"></span><div class="prob"></div><button class="btn ghost small" data-a="new" type="button">أرقام جديدة</button></div>
    <ol class="stp-steps" aria-live="polite"></ol>
    <div class="stp-hint">اضغط «الخطوة التالية» لترى الحل خطوة خطوة.</div>
    <div class="stp-ctl">
      <button class="btn small" data-a="next" type="button">الخطوة التالية</button>
      <button class="btn ghost small" data-a="all" type="button">عرض الحل كاملاً</button>
      <button class="btn ghost small" data-a="reset" type="button">إعادة</button>
      <span class="dots" aria-hidden="true"></span>
    </div>
    <div class="stp-fin" hidden></div>`;
  let p, n = 0;
  const q = s => $(s, host);
  const draw = anim => {
    const len = p.steps.length;
    q('.stp-steps').innerHTML = stepsLi(p.steps, n, anim);
    q('.stp-hint').hidden = n > 0;
    q('[data-a="next"]').disabled = n >= len;
    q('.dots').innerHTML = p.steps.map((_, i) => `<i class="${i < n ? 'on' : ''}"></i>`).join('');
    const fin = q('.stp-fin');
    fin.hidden = n < len;
    fin.innerHTML = n >= len ? finalH(p) : '';
  };
  const fresh = () => { p = makeProblem(sIdx, slot); n = 0; q('.tag').textContent = title; q('.prob').innerHTML = probH(p); draw(false); };
  host.addEventListener('click', e => {
    const b = e.target.closest('[data-a]');
    if (!b) return;
    const a = b.dataset.a;
    if (a === 'next') { n = Math.min(n + 1, p.steps.length); draw(true); }
    else if (a === 'all') { n = p.steps.length; draw(false); }
    else if (a === 'reset') { n = 0; draw(false); }
    else if (a === 'new') fresh();
  });
  fresh();
}

/* ---------- practice ---------- */
function mountPractice(host, i) {
  let p, good = 0, total = 0;
  host.innerHTML = `
    <h3 class="sub">جرّب بنفسك</h3>
    <div class="stack">
      <div class="big" id="pq"></div>
      <div class="answer">
        <div class="field"><label for="pa">إجابتك</label><input class="input" id="pa" dir="auto" autocomplete="off" placeholder="مثال: ٣/٤ أو ٢ ١/٢ أو ١,٥"></div>
        <button class="btn" id="pc" type="button">تحقّق</button>
      </div>
      <div class="msg" id="pm" role="status"></div>
      <div class="row-w"><button class="btn ghost small" id="ps" type="button">أرِني الحل</button><button class="btn ghost small" id="pn" type="button">مسألة جديدة</button><span class="stat" id="pst"></span></div>
      <div id="psol"></div>
    </div>`;
  const msg = (t, c) => { const m = $('#pm', host); m.textContent = t; m.className = 'msg ' + (c || ''); };
  const fresh = () => {
    p = makeProblem(i, ri(0, 2));
    $('#pq', host).innerHTML = probH(p);
    $('#pa', host).value = ''; $('#psol', host).innerHTML = ''; msg('');
  };
  const stat = () => { $('#pst', host).textContent = total ? `إجاباتك الصحيحة: ${ar(good)} من ${ar(total)}` : ''; };
  const check = () => {
    const v = $('#pa', host).value;
    const a = parseAns(v);
    if (!a) { msg('اكتب الإجابة بالأرقام، مثل ٣/٤ أو ٢ ١/٢ أو ١,٥', 'bad'); return; }
    total++;
    if (rEq(a.r, p.ans.r)) {
      good++;
      if (a.raw && gcd(a.raw.n, a.raw.d) > 1) msg('الناتج صحيح، لكن اختصر الكسر إلى أبسط صورة.', 'ok');
      else msg('أحسنت! إجابة صحيحة.', 'ok');
    } else {
      msg('ليست صحيحة بعد. ' + SECS[i].hint, 'bad');
    }
    stat();
  };
  $('#pc', host).addEventListener('click', check);
  $('#pa', host).addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); check(); } });
  $('#pn', host).addEventListener('click', fresh);
  $('#ps', host).addEventListener('click', () => {
    $('#psol', host).innerHTML = `<div class="stp"><ol class="stp-steps">${stepsLi(p.steps, p.steps.length, false)}</ol><div class="stp-fin">${finalH(p)}</div></div>`;
  });
  fresh();
}

/* ---------- explain ---------- */
function explainView() {
  page(`
    <div class="bar"><h2>شرح تفاعلي</h2><button class="btn ghost small" data-go="" type="button">الرئيسية</button></div>
    ${contactBoth()}
    <div class="tabs" role="tablist" aria-label="أفكار الدرس" id="tabs"></div>
    <div id="lesson" class="stack"></div>`, 'stack');
  const tabs = $('#tabs');
  tabs.innerHTML = SECS.map((s, i) => `<button class="tab" role="tab" data-i="${i}" aria-selected="${i === S.tab}" type="button"><span class="no">${ar(i + 1)}</span>${s.short}</button>`).join('');
  tabs.addEventListener('click', e => {
    const b = e.target.closest('.tab'); if (!b) return;
    S.tab = +b.dataset.i;
    tabs.querySelectorAll('.tab').forEach(t => t.setAttribute('aria-selected', String(+t.dataset.i === S.tab)));
    lesson(S.tab);
  });
  lesson(S.tab);
}

function flipperWidget(host) {
  host.innerHTML = `<div class="widget"><b>جرّب: اضغط على الكسر لتقلبه</b>
    <div><button class="flipper" id="flp" type="button" aria-label="اضغط لقلب الكسر"><span class="inner" id="flpi"></span></button></div>
    <div id="flpt"></div>
    <div><button class="btn ghost small" id="flpn" type="button">كسر جديد</button></div></div>`;
  let a, flipped;
  const draw = () => {
    $('#flpi', host).innerHTML = `<span class="ml">${flipped ? frN(a.d, a.n) : frN(a.n, a.d)}</span>`;
    $('#flpt', host).innerHTML = flipped
      ? ML(frN(a.n, a.d), MUL, frN(a.d, a.n), EQ, num(1)) + '<p class="muted">حاصل ضرب الكسر في مقلوبه = ١، ولهذا نسميه المعكوس الضربي.</p>'
      : '<p class="muted">المقلوب: يصبح البسط مقاماً والمقام بسطاً.</p>';
  };
  const fresh = () => { a = mf(2, 9); flipped = false; draw(); };
  $('#flp', host).addEventListener('click', () => {
    const inner = $('#flpi', host);
    if (reduced()) { flipped = !flipped; draw(); return; }
    inner.classList.remove('go'); void inner.offsetWidth; inner.classList.add('go');
    setTimeout(() => { flipped = !flipped; draw(); }, 230);
  });
  $('#flpn', host).addEventListener('click', fresh);
  fresh();
}

function signWidget(host) {
  host.innerHTML = `<div class="widget"><b>اختر إشارتي العددين وانظر إشارة الناتج</b>
    <div class="row-w">
      <span>العدد الأول:</span><div class="seg" data-w="a"><button type="button" data-v="0" aria-pressed="true">موجب</button><button type="button" data-v="1" aria-pressed="false">سالب</button></div>
      <span>العدد الثاني:</span><div class="seg" data-w="b"><button type="button" data-v="0" aria-pressed="true">موجب</button><button type="button" data-v="1" aria-pressed="false">سالب</button></div>
    </div>
    <div id="sgr"></div><p class="msg" id="sgm" role="status"></p></div>`;
  const st = { a: 0, b: 0 };
  const draw = () => {
    $('#sgr', host).innerHTML = rulesH(st.a, st.b);
    $('#sgm', host).textContent = `إشارة الناتج: ${st.a !== st.b ? 'سالبة' : 'موجبة'}`;
    host.querySelectorAll('.seg').forEach(sg => sg.querySelectorAll('button').forEach(b => b.setAttribute('aria-pressed', String(+b.dataset.v === st[sg.dataset.w]))));
  };
  host.querySelectorAll('.seg button').forEach(b => b.addEventListener('click', () => { st[b.parentNode.dataset.w] = +b.dataset.v; draw(); }));
  draw();
}

function lesson(i) {
  const s = SECS[i], root = $('#lesson');
  root.innerHTML = `
    <h3 class="sub">${s.title}</h3>
    <div class="idea"><b>الفكرة:</b> ${s.idea}</div>
    <div id="wid"></div>
    <h3 class="sub">أمثلة محلولة بأرقام جديدة</h3>
    <div class="stack" id="exs"></div>
    <div class="panel prac" id="prac"></div>`;
  const wid = $('#wid', root);
  if (i === 0) flipperWidget(wid);
  else if (i === 4) signWidget(wid);
  else wid.remove();
  const exs = $('#exs', root);
  for (let k = 0; k < 3; k++) { const d = document.createElement('div'); exs.appendChild(d); mountStepper(d, i, k, 'مثال ' + ar(k + 1)); }
  mountPractice($('#prac', root), i);
}

/* ---------- quiz ---------- */
function genQuiz() {
  const qs = [];
  for (let s = 0; s < 5; s++) {
    for (const sl of shuffle([0, 1, 2]).slice(0, 2)) {
      const p = makeProblem(s, sl);
      qs.push({ p, ...quizOptions(p) });
    }
  }
  return qs;
}
const LET = ['أ', 'ب', 'ج', 'د'];

function quizView() {
  const Q = { name: '', stage: 'name', qs: [], i: 0, pick: [] };
  const draw = () => {
    if (Q.stage === 'name') return nameStage();
    if (Q.stage === 'confirm') return confirmStage();
    if (Q.stage === 'q') return questionStage();
    return resultStage();
  };
  function head(title) { return `<div class="bar"><h2>${title}</h2><button class="btn ghost small" data-go="" type="button">الرئيسية</button></div>`; }

  function nameStage() {
    page(`${head('الاختبار')}
      ${contactEg()}
      <div class="panel stack">
        <p>١٠ أسئلة من أفكار الدرس الخمس، بأرقام جديدة في كل مرة. اكتب اسمك قبل البدء، فلا يبدأ الاختبار بدونه.</p>
        <form id="nf" class="stack">
          <div class="field"><label for="stuName">اسم الطالب (إجباري)</label><input class="input" id="stuName" maxlength="40" autocomplete="off" required placeholder="اكتب اسمك الكامل"></div>
          <div class="msg" id="nm" role="status"></div>
          <div><button class="btn" id="nb" type="submit" disabled>متابعة</button></div>
        </form>
      </div>`, 'stack');
    const inp = $('#stuName'), btn = $('#nb');
    inp.value = Q.name;
    const valid = () => inp.value.trim().replace(/\s+/g, ' ').length >= 3;
    const upd = () => { btn.disabled = !valid(); $('#nm').textContent = (!valid() && inp.value.length) ? 'اكتب اسمك بثلاثة أحرف على الأقل.' : ''; };
    inp.addEventListener('input', upd); upd();
    $('#nf').addEventListener('submit', e => { e.preventDefault(); if (!valid()) return; Q.name = inp.value.trim().replace(/\s+/g, ' '); Q.stage = 'confirm'; draw(); });
  }
  function confirmStage() {
    page(`${head('تأكيد الاسم')}
      <div class="panel stack">
        <p>هل هذا اسمك؟ بعد بدء الاختبار لا يمكن تغيير الاسم.</p>
        <div class="confirm-name">${esc(Q.name)}</div>
        <div class="row-w"><button class="btn gold" id="go" type="button">نعم، ابدأ الاختبار</button><button class="btn ghost" id="ed" type="button">تعديل الاسم</button></div>
      </div>`, 'stack');
    $('#go').addEventListener('click', () => { Q.qs = genQuiz(); Q.i = 0; Q.pick = []; Q.stage = 'q'; draw(); });
    $('#ed').addEventListener('click', () => { Q.stage = 'name'; draw(); });
  }
  function questionStage() {
    const q = Q.qs[Q.i], n = Q.qs.length, last = Q.i === n - 1;
    page(`${head('الاختبار')}
      ${Q.i === 0 ? contactEg() : ''}
      <div class="panel stack">
        <div class="qhead"><b>السؤال ${ar(Q.i + 1)} من ${ar(n)}</b><span class="chip">${SECS[q.p.sec].short}</span></div>
        <div class="progress" role="progressbar" aria-valuemin="0" aria-valuemax="${n}" aria-valuenow="${Q.i}"><i style="width:${(Q.i / n) * 100}%"></i></div>
        <p>ما ناتج القسمة؟</p>
        <div class="big">${probH(q.p)}</div>
        <div class="opts" role="group" aria-label="الخيارات">${q.opts.map((o, k) => `<button class="opt" type="button" data-k="${k}" aria-pressed="${Q.pick[Q.i] === k}"><span class="let">${LET[k]}</span>${ML(optH(o, q.p))}</button>`).join('')}</div>
        <div><button class="btn" id="nx" type="button" ${Q.pick[Q.i] === undefined ? 'disabled' : ''}>${last ? 'إنهاء الاختبار' : 'التالي'}</button></div>
      </div>`, 'stack');
    $('.opts').addEventListener('click', e => {
      const b = e.target.closest('.opt'); if (!b) return;
      Q.pick[Q.i] = +b.dataset.k;
      document.querySelectorAll('.opt').forEach(x => x.setAttribute('aria-pressed', String(+x.dataset.k === Q.pick[Q.i])));
      $('#nx').disabled = false;
    });
    $('#nx').addEventListener('click', () => { if (last) Q.stage = 'result'; else Q.i++; draw(); });
  }
  function resultStage() {
    const n = Q.qs.length;
    const sc = Q.qs.reduce((a, q, i) => a + (Q.pick[i] === q.ci ? 1 : 0), 0);
    const msgT = sc >= 9 ? 'ممتاز! أتقنت الدرس.' : sc >= 7 ? 'جيد جداً، راجع الأسئلة التي أخطأت فيها.' : sc >= 5 ? 'جيد، راجع الأفكار التي أخطأت فيها في الشرح التفاعلي.' : 'تحتاج إلى مراجعة الشرح التفاعلي ثم أعد المحاولة.';
    let date = '';
    try { date = new Date().toLocaleDateString('ar-EG', { year: 'numeric', month: 'long', day: 'numeric' }); } catch (e) {}
    const wa = `${KW_URL}?text=${encodeURIComponent(`اختبار قسمة الأعداد النسبية\nالاسم: ${Q.name}\nالنتيجة: ${ar(sc)} من ${ar(n)}`)}`;
    page(`${head('نتيجة الاختبار')}
      <div class="panel stack">
        <div class="who-name">${esc(Q.name)}</div>
        <div class="score"><span class="big-n">${ar(sc)} / ${ar(n)}</span><div><b>${msgT}</b><div class="muted">${date}</div></div></div>
        <div class="row-w">
          <button class="btn" id="again" type="button">إعادة الاختبار بأرقام جديدة</button>
          <a class="btn ghost" href="${wa}" target="_blank" rel="noopener">إرسال النتيجة للمعلم عبر واتساب</a>
        </div>
      </div>
      <h3 class="sub">مراجعة الإجابات</h3>
      <div class="review" id="rv">${Q.qs.map((q, i) => {
        const ok = Q.pick[i] === q.ci;
        return `<div class="rv ${ok ? 'ok' : 'no'}" data-i="${i}">
          <div class="qhead"><b>السؤال ${ar(i + 1)}</b><span class="badge ${ok ? 'ok' : 'no'}">${ok ? 'صحيحة' : 'خاطئة'}</span></div>
          ${probH(q.p)}
          ${ok ? '' : `<div class="row-w"><span>إجابتك:</span>${ML(optH(q.opts[Q.pick[i]], q.p))}</div>`}
          <div class="row-w"><span>الإجابة الصحيحة:</span>${ML(optH(q.opts[q.ci], q.p))}</div>
          <div><button class="btn ghost small" data-sol="${i}" type="button">عرض الحل</button></div>
          <div class="sol"></div>
        </div>`; }).join('')}</div>
      ${contactEg()}`, 'stack');
    $('#again').addEventListener('click', () => { Q.stage = 'name'; draw(); });
    $('#rv').addEventListener('click', e => {
      const b = e.target.closest('[data-sol]'); if (!b) return;
      const box = b.closest('.rv').querySelector('.sol');
      if (box.innerHTML) { box.innerHTML = ''; b.textContent = 'عرض الحل'; return; }
      const p = Q.qs[+b.dataset.sol].p;
      box.innerHTML = `<div class="stp"><ol class="stp-steps">${stepsLi(p.steps, p.steps.length, false)}</ol><div class="stp-fin">${finalH(p)}</div></div>`;
      b.textContent = 'إخفاء الحل';
    });
  }
  draw();
}

/* ---------- teacher ---------- */
const PAGE_HEAD = '<title>قسمة الأعداد النسبية</title>\n<meta name="claude:viewport-fit-sides" content="cover">\n<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Readex+Pro:wght@400;500;600;700&family=Reem+Kufi:wght@500;700&display=swap">\n<link rel="stylesheet" href="app.css">\n';
const PAGE_BODY = '\n<div id="app"></div>\n<script src="app.js"><\/script>\n';
const RESET_FALLBACK = ':root{color-scheme:light;padding-top:env(safe-area-inset-top,0px);padding-bottom:env(safe-area-inset-bottom,0px)}body{margin:0;font:14px system-ui,sans-serif}img{max-width:100%}[hidden]{display:none!important}';
function buildIndex(c) {
  let reset = RESET_FALLBACK;
  try { for (const s of document.head.querySelectorAll('style')) if (s.textContent.includes('[hidden]')) { reset = s.textContent; break; } } catch (e) {}
  return '<!doctype html><html><head><meta charset=utf8><meta name=viewport content="width=device-width,initial-scale=1,viewport-fit=cover"><style>' + reset + '</style></head><body>' +
    PAGE_HEAD + '<script id="cfg" type="application/json">' + JSON.stringify(c).replace(/</g, '\\u003c') + '<\/script>' + PAGE_BODY + '</body></html>';
}
async function publishCfg(c) {
  const art = await (window.claude && window.claude.use ? window.claude.use('artifact') : null);
  if (!art) throw { code: 'unavailable' };
  const html = buildIndex(c);
  try { return await art.publish(html); }
  catch (e) {
    if (e && (e.code === 'capability_disabled' || e.code === 'invalid_content')) return await art.publish({ 'index.html': html });
    throw e;
  }
}
const randHex = n => { try { const a = new Uint8Array(n); crypto.getRandomValues(a); return [...a].map(x => x.toString(16).padStart(2, '0')).join(''); } catch (e) { return String(Math.random()).slice(2, 2 + n * 2); } };

function teacherView() {
  if (!S.caps) { page('<div class="panel"><p class="muted">جارٍ التحقق من الصلاحية…</p></div>'); return; }
  if (!S.teacher) {
    page(`<div class="gate panel stack"><h2>لوحة المعلم</h2><p>هذا الخيار للمعلم فقط. افتح الموقع من حسابك الذي أنشأه به.</p><div><button class="btn ghost" data-go="" type="button">الرئيسية</button></div></div>`);
    return;
  }
  page(`
    <div class="bar"><h2>لوحة المعلم</h2><button class="btn ghost small" data-go="" type="button">الرئيسية</button></div>
    <div class="panel stack">
      <h3 class="sub">كلمة سر الطلاب</h3>
      <p>الحالة الحالية: <b>${cfg.hash ? 'كلمة السر مفعّلة للشرح التفاعلي والاختبار' : 'لا توجد كلمة سر، الدخول مفتوح'}</b></p>
      <form id="pf" class="stack">
        <div class="field"><label for="np">كلمة السر الجديدة</label><input class="input" id="np" dir="auto" autocomplete="off" autocapitalize="off" minlength="4"></div>
        <div class="field"><label for="np2">أعد كتابتها للتأكيد</label><input class="input" id="np2" dir="auto" autocomplete="off" autocapitalize="off"></div>
        <div class="msg" id="tm" role="status"></div>
        <div class="row-w"><button class="btn" id="tsave" type="submit">حفظ كلمة السر</button>${cfg.hash ? '<button class="btn ghost" id="trem" type="button">إلغاء كلمة السر</button>' : ''}</div>
      </form>
      <p class="muted">عند الحفظ يتحدّث الموقع لكل الطلاب، ومن كان فاتحاً الصفحة سيُطلب منه الدخول بالكلمة الجديدة. كلمة السر تنظّم دخول الصف ولا تُعدّ حماية قوية.</p>
    </div>`, 'stack');
  const tm = (t, c) => { const m = $('#tm'); m.textContent = t; m.className = 'msg ' + (c || ''); };
  const save = async c => {
    $('#tsave').disabled = true; tm('جارٍ الحفظ…');
    try { await publishCfg(c); tm('تم الحفظ، جارٍ تحديث الموقع.', 'ok'); }
    catch (e) {
      $('#tsave').disabled = false;
      const code = e && e.code;
      tm(code === 'not_writer' || code === 'not_granted' || code === 'unavailable' ? 'لا تملك صلاحية تعديل هذه الصفحة من هذا العرض.' : code === 'conflict' ? 'نُشرت نسخة أخرى للتو، سيتحدّث الموقع.' : code === 'rate_limited' ? 'محاولات كثيرة، انتظر قليلاً ثم أعد المحاولة.' : 'تعذّر الحفظ، حاول مرة أخرى.', 'bad');
    }
  };
  $('#pf').addEventListener('submit', e => {
    e.preventDefault();
    const a = $('#np').value, b = $('#np2').value;
    if (a.length < 4) return tm('كلمة السر يجب أن تكون ٤ أحرف أو أرقام على الأقل.', 'bad');
    if (a !== b) return tm('الكلمتان غير متطابقتين.', 'bad');
    const salt = randHex(8);
    save({ salt, hash: sha256(salt + ':' + a) });
  });
  const rem = $('#trem');
  if (rem) rem.addEventListener('click', () => save({ salt: '', hash: '' }));
}

/* ---------- router ---------- */
function render() {
  stopDemo();
  const h = location.hash.replace('#', '');
  if (h === 'explain' || h === 'quiz') {
    if (isLocked()) gateView(h);
    else if (h === 'explain') explainView(); else quizView();
  } else if (h === 'teacher') teacherView();
  else homeView();
  try { window.scrollTo(0, 0); } catch (e) {}
}
window.addEventListener('hashchange', render);
render();

(async () => {
  try {
    const u = await (window.claude && window.claude.use ? window.claude.use('user') : null);
    if (u) S.teacher = !!(await u.canEdit());
  } catch (e) {}
  S.caps = true;
  const h = location.hash.replace('#', '');
  if (S.teacher || h === 'teacher') render();
})();
})();
