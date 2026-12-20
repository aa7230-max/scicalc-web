'use strict';
// ===================== 1. 수치 코어: 유리수 / 근호 / 정확값 N =====================
class CalcErr extends Error { constructor(kind) { super(kind); this.kind = kind; } }
const MathErr = () => new CalcErr('Math ERROR');
const SynErr = () => new CalcErr('Syntax ERROR');
const ArgErr = () => new CalcErr('Argument ERROR');

const babs = a => (a < 0n ? -a : a);
function bgcd(a, b) { a = babs(a); b = babs(b); while (b) { const t = a % b; a = b; b = t; } return a; }
function bsqrt(n) { if (n < 2n) return n; let x = 1n << BigInt((n.toString(2).length + 1) >> 1); for (;;) { const y = (x + n / x) >> 1n; if (y >= x) return x; x = y; } }
function broot(n, k) { if (n < 2n) return n; let lo = 0n, hi = 1n << BigInt(Math.ceil(n.toString(2).length / k) + 1); const K = BigInt(k); while (lo < hi) { const mid = (lo + hi + 1n) >> 1n; if (mid ** K <= n) lo = mid; else hi = mid - 1n; } return lo; }
function qnum(n, d) {
  const ln = babs(n).toString(2).length, ld = d.toString(2).length;
  if (ln < 1000 && ld < 1000) return Number(n) / Number(d);
  const sh = BigInt(Math.max(ln, ld) - 900); const dd = d >> sh;
  if (dd === 0n) return n < 0n ? -Infinity : Infinity;
  return Number(n >> sh) / Number(dd);
}
class Q {
  constructor(n, d = 1n) { if (d === 0n) throw MathErr(); if (d < 0n) { n = -n; d = -d; } const g = bgcd(n, d); if (g > 1n) { n /= g; d /= g; } this.n = n; this.d = d; }
  static i(x) { return new Q(BigInt(x)); }
  add(o) { return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { return new Q(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { return new Q(this.n * o.n, this.d * o.d); }
  div(o) { return new Q(this.n * o.d, this.d * o.n); }
  neg() { return new Q(-this.n, this.d); }
  isZero() { return this.n === 0n; }
  sign() { return this.n > 0n ? 1 : this.n < 0n ? -1 : 0; }
  isInt() { return this.d === 1n; }
  num() { return qnum(this.n, this.d); }
  cmp(o) { const l = this.n * o.d, r = o.n * this.d; return l < r ? -1 : l > r ? 1 : 0; }
}
const Q0 = new Q(0n), Q1 = new Q(1n);
// 10진 문자열 -> Q (정확)
function qFromDec(str) {
  let neg = false; if (str[0] === '-') { neg = true; str = str.slice(1); }
  const [a, b = ''] = str.split('.');
  let n = BigInt((a || '0') + b); if (neg) n = -n;
  return new Q(n, 10n ** BigInt(b.length));
}
const sfCache = new Map();
function sqfree(n) { // n(Number 정수) = k*k*m
  if (sfCache.has(n)) return sfCache.get(n);
  let k = 1, m = n; const lim = Math.floor(Math.cbrt(n)) + 1;
  for (let p = 2; p <= lim; p++) { const pp = p * p; while (m % pp === 0) { m /= pp; k *= p; } }
  const r = Math.round(Math.sqrt(m)); if (m > 1 && r * r === m) { k *= r; m = 1; }
  const res = [k, m]; sfCache.set(n, res); return res;
}
const RLIM = 1e12;

// Ex : Σ q_i·√n_i · π^p   (p ∈ {0,1}),  n_i 는 제곱인수 없는 정수
class Ex {
  constructor(t, p = 0) { this.t = t; this.p = t.length ? p : 0; }
  static rat(q) { return new Ex(q.isZero() ? [] : [[1, q]], 0); }
  static norm(entries, p) {
    const m = new Map();
    for (const [n, q] of entries) m.set(n, (m.get(n) || Q0).add(q));
    const t = []; for (const [n, q] of m) if (!q.isZero()) t.push([n, q]);
    t.sort((a, b) => a[0] - b[0]); return new Ex(t, p);
  }
  isZero() { return this.t.length === 0; }
  isRat() { return this.p === 0 && (this.t.length === 0 || (this.t.length === 1 && this.t[0][0] === 1)); }
  ratQ() { return this.t.length ? this.t[0][1] : Q0; }
  val() { let s = 0; for (const [n, q] of this.t) s += q.num() * (n === 1 ? 1 : Math.sqrt(n)); return this.p ? s * Math.PI : s; }
  add(o) {
    if (this.isZero()) return o; if (o.isZero()) return this;
    if (this.p !== o.p) return null;
    return Ex.norm([...this.t, ...o.t], this.p);
  }
  neg() { return new Ex(this.t.map(([n, q]) => [n, q.neg()]), this.p); }
  sub(o) { const r = o.neg(); return this.add(r); }
  mul(o) {
    const p = this.p + o.p; if (p > 1) return null;
    const out = [];
    for (const [n1, q1] of this.t) for (const [n2, q2] of o.t) {
      const g = Number(bgcd(BigInt(n1), BigInt(n2)));
      const a = n1 / g, b = n2 / g, m = a * b;
      if (m > RLIM) return null;
      out.push([m, q1.mul(q2).mul(Q.i(g))]);
    }
    return Ex.norm(out, p);
  }
  div(o) {
    if (o.isZero()) throw MathErr();
    const p = this.p - o.p; if (p < 0) return null;
    const a = new Ex(this.t, 0), b = new Ex(o.t, 0);
    let r;
    if (b.t.length === 1) {
      const [n, q] = b.t[0];
      const inv = new Ex([[n, Q1.div(q.mul(Q.i(n)))]], 0);
      r = a.mul(inv);
    } else if (b.t.length === 2) {
      const [[n1, q1], [n2, q2]] = b.t;
      const prod = q1.mul(q1).mul(Q.i(n1)).sub(q2.mul(q2).mul(Q.i(n2)));
      if (prod.isZero()) return null;
      const conj = new Ex([[n1, q1], [n2, q2.neg()]], 0);
      r = a.mul(conj); if (!r) return null;
      r = r.mul(Ex.rat(Q1.div(prod)));
    } else return null;
    if (!r) return null;
    return new Ex(r.t, p);
  }
  pow(k) { // k >= 0 정수
    let res = Ex.rat(Q1), base = this;
    while (k > 0) { if (k & 1) { res = res.mul(base); if (!res) return null; } k = Math.floor(k / 2); if (k) { base = base.mul(base); if (!base) return null; } }
    return res;
  }
}

class N {
  constructor(ex, f, dec) {
    if (f === 0) f = 0;
    if (!isFinite(f) || Math.abs(f) >= 1e100) throw MathErr();
    this.ex = ex; this.f = f; this.dec = !!dec;
  }
}
const nEx = (ex, dec) => new N(ex, ex.val(), dec);
const nQ = (q, dec) => nEx(Ex.rat(q), dec);
const nInt = i => nQ(Q.i(i));
const nBig = b => nQ(new Q(b));
const nFloat = f => new N(null, f, true);
const N0 = nInt(0), N1 = nInt(1);
const nIsZero = a => (a.ex ? a.ex.isZero() : a.f === 0);
const nIsRat = a => !!(a.ex && a.ex.isRat());
const nIsInt = a => (nIsRat(a) ? a.ex.ratQ().isInt() : (a.ex === null && Number.isInteger(a.f)));
const nSign = a => (a.f > 0 ? 1 : a.f < 0 ? -1 : 0);
const nBigInt = a => { if (nIsRat(a) && a.ex.ratQ().isInt()) return a.ex.ratQ().n; return BigInt(Math.round(a.f)); };
function nAdd(a, b) { if (a.ex && b.ex) { const e = a.ex.add(b.ex); if (e) return nEx(e, a.dec || b.dec); } return nFloat(a.f + b.f); }
function nNeg(a) { return a.ex ? nEx(a.ex.neg(), a.dec) : nFloat(-a.f); }
function nSub(a, b) { if (a.ex && b.ex) { const e = a.ex.sub(b.ex); if (e) return nEx(e, a.dec || b.dec); } return nFloat(a.f - b.f); }
function nMul(a, b) { if (a.ex && b.ex) { const e = a.ex.mul(b.ex); if (e) return nEx(e, a.dec || b.dec); } return nFloat(a.f * b.f); }
function nDiv(a, b) {
  if (nIsZero(b)) throw MathErr();
  if (a.ex && b.ex) { const e = a.ex.div(b.ex); if (e) return nEx(e, a.dec || b.dec); }
  return nFloat(a.f / b.f);
}
function nRecip(a) { return nDiv(N1, a); }
function nAbs(a) { return nSign(a) < 0 ? nNeg(a) : a; }
function nCmp(a, b) { if (nIsRat(a) && nIsRat(b)) return a.ex.ratQ().cmp(b.ex.ratQ()); const d = a.f - b.f; return Math.abs(d) < 1e-14 * Math.max(1, Math.abs(a.f)) ? 0 : (d < 0 ? -1 : 1); }
function nSqrt(a) {
  if (a.f < 0) throw MathErr();
  if (nIsZero(a)) return N0;
  if (a.ex && a.ex.isRat()) {
    const q = a.ex.ratQ(); const nd = q.n * q.d;
    if (nd <= 1000000000000n) {
      const [k, m] = sqfree(Number(nd));
      return nEx(Ex.norm([[m, new Q(BigInt(k), q.d)]], 0), a.dec);
    }
    const s = bsqrt(nd); if (s * s === nd) return nQ(new Q(s, q.d), a.dec);
  }
  return nFloat(Math.sqrt(a.f));
}
function ratRoot(q, p, r) { // q^(p/r) 정확값 시도, 실패 시 null
  const rn = broot(babs(q.n), r), rd = broot(q.d, r);
  if (rn ** BigInt(r) !== babs(q.n) || rd ** BigInt(r) !== q.d) return null;
  let base = new Q(q.n < 0n ? -rn : rn, rd);
  if (q.n < 0n && r % 2 === 0) return null;
  let res = Q1; const P = Math.abs(p); if (P > 400) return null;
  for (let i = 0; i < P; i++) res = res.mul(base);
  return p < 0 ? Q1.div(res) : res;
}
function nPow(a, b) {
  if (b.ex && b.ex.isRat()) {
    const q = b.ex.ratQ();
    if (q.isInt()) {
      const k = Number(q.n);
      if (nIsZero(a)) { if (k <= 0) throw MathErr(); return N0; }
      if (a.ex && Math.abs(k) <= 2000) {
        let e = a.ex.pow(Math.abs(k));
        if (e && k < 0) e = Ex.rat(Q1).div(e);
        if (e) return nEx(e, a.dec || b.dec);
      }
      return nFloat(Math.pow(a.f, k));
    }
    const p = Number(q.n), r = Number(q.d);
    if (a.ex && a.ex.isRat() && r <= 64 && Math.abs(p) <= 400) {
      const ex = ratRoot(a.ex.ratQ(), p, r); if (ex) return nQ(ex, a.dec || b.dec);
      if (r === 2 && a.f > 0) { const s = nSqrt(a); return nPow(s, nInt(p)); }
    }
    if (a.f < 0) { if (r % 2 === 1) { const v = Math.pow(-a.f, p / r); return nFloat(p % 2 === 0 ? v : -v); } throw MathErr(); }
    if (a.f === 0) { if (p < 0) throw MathErr(); return N0; }
    return nFloat(Math.pow(a.f, p / r));
  }
  if (a.f < 0) throw MathErr();
  if (a.f === 0) { if (b.f <= 0) throw MathErr(); return N0; }
  return nFloat(Math.pow(a.f, b.f));
}
function nFact(a) {
  if (!nIsInt(a) || a.f < 0 || a.f > 69) throw MathErr();
  let r = 1n; for (let i = 2n; i <= BigInt(Math.round(a.f)); i++) r *= i; return nBig(r);
}
function nPerm(n, r) {
  if (!nIsInt(n) || !nIsInt(r) || r.f < 0 || n.f < r.f || n.f >= 1e10) throw MathErr();
  let res = 1n; const N_ = BigInt(Math.round(n.f)), R = BigInt(Math.round(r.f));
  for (let i = 0n; i < R; i++) res *= (N_ - i); return nBig(res);
}
function nComb(n, r) {
  if (!nIsInt(n) || !nIsInt(r) || r.f < 0 || n.f < r.f || n.f >= 1e10) throw MathErr();
  const N_ = BigInt(Math.round(n.f)); let R = BigInt(Math.round(r.f)); if (R > N_ - R) R = N_ - R;
  let res = 1n; for (let i = 1n; i <= R; i++) res = res * (N_ - R + i) / i; return nBig(res);
}
// ---- 각도 ----
const PI_EX = new Ex([[1, Q1]], 1);
const nPi = () => nEx(PI_EX);
const nE = () => new N(null, Math.E, true);
function toRad(x, unit) { return unit === 'Deg' ? x.f * Math.PI / 180 : unit === 'Gra' ? x.f * Math.PI / 200 : x.f; }
function degExact(x, unit) { // 각도 x(단위 unit) -> 도(°) 유리수 Q | null
  if (!x.ex) return null;
  if (unit === 'Deg') return x.ex.isRat() ? x.ex.ratQ() : null;
  if (unit === 'Gra') return x.ex.isRat() ? x.ex.ratQ().mul(new Q(9n, 10n)) : null;
  if (x.ex.isZero()) return Q0;
  if (x.ex.p === 1 && x.ex.t.length === 1 && x.ex.t[0][0] === 1) return x.ex.t[0][1].mul(Q.i(180));
  return null;
}
const S15 = Ex.norm([[6, new Q(1n, 4n)], [2, new Q(-1n, 4n)]], 0), C15 = Ex.norm([[6, new Q(1n, 4n)], [2, new Q(1n, 4n)]], 0);
const SIN_T = [Ex.rat(Q0), S15, Ex.rat(new Q(1n, 2n)), Ex.norm([[2, new Q(1n, 2n)]], 0), Ex.norm([[3, new Q(1n, 2n)]], 0), C15, Ex.rat(Q1)];
function sin15(k) { k = ((k % 24) + 24) % 24; if (k <= 6) return SIN_T[k]; if (k <= 12) return SIN_T[12 - k]; if (k <= 18) return SIN_T[k - 12].neg(); return SIN_T[24 - k].neg(); }
function exactTrig(fn, x, unit) {
  const d = degExact(x, unit); if (!d) return null;
  const m = ((d.n % (360n * d.d)) + 360n * d.d) % (360n * d.d); // 0 <= d < 360 (분수 보존)
  const dq = new Q(m, d.d);
  if (!(dq.isInt() && dq.n % 15n === 0n)) return null;
  const k = Number(dq.n / 15n);
  const s = sin15(k), c = sin15(k + 6);
  if (fn === 'sin') return nEx(s); if (fn === 'cos') return nEx(c);
  if (c.isZero()) throw MathErr(); return nEx(s.div(c));
}
function trig(fn, x, unit) {
  const ex = exactTrig(fn, x, unit); if (ex) return ex;
  const r = toRad(x, unit);
  if (fn === 'tan') { const dd = Math.abs(((r / Math.PI + 0.5) % 1 + 1) % 1); if (dd < 1e-12 || Math.abs(dd - 1) < 1e-12) throw MathErr(); }
  return nFloat(fn === 'sin' ? Math.sin(r) : fn === 'cos' ? Math.cos(r) : Math.tan(r));
}
function angOut(rad, unit) { // 라디안 -> 현재 단위 N (정확한 정수 도이면 정확값)
  const deg = rad * 180 / Math.PI;
  const rd = Math.round(deg);
  if (Math.abs(deg - rd) < 1e-9 * Math.max(1, Math.abs(deg))) {
    if (unit === 'Deg') return nInt(rd);
    if (unit === 'Rad') return rd === 0 ? N0 : nEx(new Ex([[1, new Q(BigInt(rd), 180n)]], 1));
    return nQ(new Q(BigInt(rd) * 10n, 9n));
  }
  return nFloat(unit === 'Deg' ? deg : unit === 'Gra' ? rad * 200 / Math.PI : rad);
}
function atrig(fn, x, unit) {
  let r;
  if (fn === 'asin') { if (Math.abs(x.f) > 1 + 1e-14) throw MathErr(); r = Math.asin(Math.max(-1, Math.min(1, x.f))); }
  else if (fn === 'acos') { if (Math.abs(x.f) > 1 + 1e-14) throw MathErr(); r = Math.acos(Math.max(-1, Math.min(1, x.f))); }
  else r = Math.atan(x.f);
  return angOut(r, unit);
}
function nLn(a) { if (a.f <= 0) throw MathErr(); if (a.ex && a.ex.isRat() && a.ex.ratQ().cmp(Q1) === 0) return N0; return nFloat(Math.log(a.f)); }
function nLog10(a) {
  if (a.f <= 0) throw MathErr();
  if (a.ex && a.ex.isRat()) { const q = a.ex.ratQ(); for (let k = -99; k <= 99; k++) { const p = k >= 0 ? new Q(10n ** BigInt(k)) : new Q(1n, 10n ** BigInt(-k)); if (q.cmp(p) === 0) return nInt(k); } }
  return nFloat(Math.log10(a.f));
}
function nExp(a) { if (nIsZero(a)) return N1; return nFloat(Math.exp(a.f)); }
function nPow10(a) { return nPow(nInt(10), a); }
function nLogBase(b, x) { if (b.f <= 0 || nCmp(b, N1) === 0 || x.f <= 0) throw MathErr(); const r = Math.log(x.f) / Math.log(b.f); const ri = Math.round(r); if (Math.abs(r - ri) < 1e-13 && nCmp(nPow(b, nInt(ri)), x) === 0) return nInt(ri); return nFloat(r); }
function nCbrt(a) { if (a.ex && a.ex.isRat()) { const e = ratRoot(a.ex.ratQ(), 1, 3); if (e) return nQ(e, a.dec); } return nFloat(Math.cbrt(a.f)); }
function nRoot(k, x) { // k√x
  if (nIsZero(k)) throw MathErr();
  if (nIsInt(k) && Math.abs(k.f) < 100) {
    const kk = Math.round(k.f);
    if (kk === 2) return nSqrt(x);
    if (x.f < 0 && kk % 2 === 0) throw MathErr();
    if (x.f < 0) return nNeg(nRoot(k, nNeg(x)));
    if (x.ex && x.ex.isRat()) { const e = ratRoot(x.ex.ratQ(), kk < 0 ? -1 : 1, Math.abs(kk)); if (e) return nQ(e, x.dec); }
    return nFloat(Math.pow(x.f, 1 / kk));
  }
  if (x.f < 0) throw MathErr();
  return nFloat(Math.pow(x.f, 1 / k.f));
}
function nHyp(fn, x) {
  const v = x.f; let r;
  switch (fn) {
    case 'sinh': r = Math.sinh(v); break; case 'cosh': r = Math.cosh(v); break; case 'tanh': r = Math.tanh(v); break;
    case 'asinh': r = Math.asinh(v); break;
    case 'acosh': if (v < 1) throw MathErr(); r = Math.acosh(v); break;
    case 'atanh': if (Math.abs(v) >= 1) throw MathErr(); r = Math.atanh(v); break;
  }
  return nFloat(r);
}
// ---- Casio 표시자리 반올림 ----
function roundDisp(a, st) {
  const f = a.f;
  if (st.disp === 'Fix') return nFloat(Number(f.toFixed(st.dig)));
  if (st.disp === 'Sci') return nFloat(Number(f.toExponential(st.dig === 0 ? 9 : st.dig - 1)));
  return nFloat(Number(f.toPrecision(10)));
}
// ===================== 2. 복소수 / 행렬 / 벡터 / 수식 컴파일러 =====================
class Cx { constructor(re, im) { this.re = re; this.im = im; } }
class Mat { constructor(a) { this.a = a; this.r = a.length; this.c = a[0].length; } }
class Vec { constructor(a) { this.a = a; this.n = a.length; } }
class Pair { constructor(l1, a, l2, b) { this.l1 = l1; this.a = a; this.l2 = l2; this.b = b; } }
const isC = v => v instanceof Cx;
const asC = v => (v instanceof Cx ? v : new Cx(v, N0));
const cNorm = c => (nIsZero(c.im) ? c.re : c);
const cAdd = (a, b) => cNorm(new Cx(nAdd(a.re, b.re), nAdd(a.im, b.im)));
const cSub = (a, b) => cNorm(new Cx(nSub(a.re, b.re), nSub(a.im, b.im)));
const cMulR = (a, b) => new Cx(nSub(nMul(a.re, b.re), nMul(a.im, b.im)), nAdd(nMul(a.re, b.im), nMul(a.im, b.re)));
const cMul = (a, b) => cNorm(cMulR(a, b));
function cDiv(a, b) {
  const d = nAdd(nMul(b.re, b.re), nMul(b.im, b.im)); if (nIsZero(d)) throw MathErr();
  const n = cMulR(a, new Cx(b.re, nNeg(b.im)));
  return cNorm(new Cx(nDiv(n.re, d), nDiv(n.im, d)));
}
const cAbs = a => nSqrt(nAdd(nMul(a.re, a.re), nMul(a.im, a.im)));
const cConj = a => cNorm(new Cx(a.re, nNeg(a.im)));
const cFromF = (re, im) => cNorm(new Cx(nFloat(re), nFloat(im)));
function cPow(a, b) {
  if (b instanceof Cx) { if (!nIsZero(b.im)) { return cExpF(cMulR(cLnF(a), b)); } b = b.re; }
  if (nIsInt(b) && Math.abs(b.f) <= 100) {
    let k = Math.round(b.f), res = new Cx(N1, N0), base = a; const neg = k < 0; k = Math.abs(k);
    while (k > 0) { if (k & 1) res = cMulR(res, base); k >>= 1; if (k) base = cMulR(base, base); }
    return neg ? cDiv(new Cx(N1, N0), res) : cNorm(res);
  }
  return cExpF(cMulR(cLnF(a), new Cx(b, N0)));
}
function cLnF(a) { const m = Math.hypot(a.re.f, a.im.f); if (m === 0) throw MathErr(); return new Cx(nFloat(Math.log(m)), nFloat(Math.atan2(a.im.f, a.re.f))); }
function cExpF(z) { const e = Math.exp(z.re.f); return cFromF(e * Math.cos(z.im.f), e * Math.sin(z.im.f)); }
function cSqrt(a) {
  if (nIsZero(a.im)) { return a.re.f >= 0 ? nSqrt(a.re) : new Cx(N0, nSqrt(nNeg(a.re))); }
  const m = Math.hypot(a.re.f, a.im.f), th = Math.atan2(a.im.f, a.re.f) / 2, s = Math.sqrt(m);
  return cFromF(s * Math.cos(th), s * Math.sin(th));
}
function cFn(name, v, unit) {
  switch (name) {
    case 'abs': return cAbs(v);
    case 'arg': return angOut(Math.atan2(v.im.f, v.re.f), unit);
    case 'conj': return cConj(v);
    case 'Re': return v.re; case 'Im': return v.im;
    case 'sqrt': return cSqrt(v);
    case 'exp': return cNorm(cExpF(v));
    case 'ln': return cNorm(cLnF(v));
    case 'log': { const l = cLnF(v); return cNorm(new Cx(nFloat(l.re.f / Math.LN10), nFloat(l.im.f / Math.LN10))); }
    case 'sin': return cFromF(Math.sin(v.re.f) * Math.cosh(v.im.f), Math.cos(v.re.f) * Math.sinh(v.im.f));
    case 'cos': return cFromF(Math.cos(v.re.f) * Math.cosh(v.im.f), -Math.sin(v.re.f) * Math.sinh(v.im.f));
    case 'tan': { const s = cFn('sin', v, unit), c = cFn('cos', v, unit); return cDiv(asC(s), asC(c)); }
  }
  throw MathErr();
}
// ---- 행렬/벡터 ----
function matMul(A, B) {
  if (A.c !== B.r) throw new CalcErr('Dimension ERROR');
  const out = []; for (let i = 0; i < A.r; i++) { out.push([]); for (let j = 0; j < B.c; j++) { let s = N0; for (let k = 0; k < A.c; k++) s = nAdd(s, nMul(A.a[i][k], B.a[k][j])); out[i].push(s); } }
  return new Mat(out);
}
const matMap = (A, f) => new Mat(A.a.map(r => r.map(f)));
const matZip = (A, B, f) => { if (A.r !== B.r || A.c !== B.c) throw new CalcErr('Dimension ERROR'); return new Mat(A.a.map((r, i) => r.map((x, j) => f(x, B.a[i][j])))); };
function matDet(A) {
  if (A.r !== A.c) throw new CalcErr('Dimension ERROR');
  const n = A.r; const m = A.a.map(r => r.slice()); let det = N1;
  for (let c = 0; c < n; c++) {
    let p = -1; for (let r = c; r < n; r++) if (!nIsZero(m[r][c])) { p = r; break; }
    if (p < 0) return N0;
    if (p !== c) { [m[p], m[c]] = [m[c], m[p]]; det = nNeg(det); }
    det = nMul(det, m[c][c]);
    for (let r = c + 1; r < n; r++) { const f = nDiv(m[r][c], m[c][c]); for (let k = c; k < n; k++) m[r][k] = nSub(m[r][k], nMul(f, m[c][k])); }
  }
  return det;
}
function matInv(A) {
  if (A.r !== A.c) throw new CalcErr('Dimension ERROR');
  const n = A.r; const m = A.a.map((r, i) => [...r, ...Array.from({ length: n }, (_, j) => (i === j ? N1 : N0))]);
  for (let c = 0; c < n; c++) {
    let p = -1; for (let r = c; r < n; r++) if (!nIsZero(m[r][c])) { p = r; break; }
    if (p < 0) throw MathErr();
    [m[p], m[c]] = [m[c], m[p]];
    const d = m[c][c]; for (let k = 0; k < 2 * n; k++) m[c][k] = nDiv(m[c][k], d);
    for (let r = 0; r < n; r++) if (r !== c && !nIsZero(m[r][c])) { const f = m[r][c]; for (let k = 0; k < 2 * n; k++) m[r][k] = nSub(m[r][k], nMul(f, m[c][k])); }
  }
  return new Mat(m.map(r => r.slice(n)));
}
const matTrn = A => new Mat(A.a[0].map((_, j) => A.a.map(r => r[j])));
function matPow(A, k) {
  if (A.r !== A.c) throw new CalcErr('Dimension ERROR');
  if (k === -1) return matInv(A);
  if (!(k >= 1 && k <= 255)) throw MathErr();
  let res = null, b = A; while (k > 0) { if (k & 1) res = res ? matMul(res, b) : b; k >>= 1; if (k) b = matMul(b, b); } return res;
}
function vecDot(a, b) { if (a.n !== b.n) throw new CalcErr('Dimension ERROR'); let s = N0; for (let i = 0; i < a.n; i++) s = nAdd(s, nMul(a.a[i], b.a[i])); return s; }
function vecCross(a, b) {
  if (a.n !== b.n) throw new CalcErr('Dimension ERROR');
  if (a.n === 2) { const [x1, y1] = a.a, [x2, y2] = b.a; return new Vec([N0, N0, nSub(nMul(x1, y2), nMul(y1, x2))]); }
  const [a1, a2, a3] = a.a, [b1, b2, b3] = b.a;
  return new Vec([nSub(nMul(a2, b3), nMul(a3, b2)), nSub(nMul(a3, b1), nMul(a1, b3)), nSub(nMul(a1, b2), nMul(a2, b1))]);
}
const vecAbs = a => nSqrt(vecDot(a, a));
// ---- 이항 연산 ----
function vAdd(a, b, sub) {
  const f = sub ? nSub : nAdd;
  if (a instanceof Mat && b instanceof Mat) return matZip(a, b, f);
  if (a instanceof Vec && b instanceof Vec) { if (a.n !== b.n) throw new CalcErr('Dimension ERROR'); return new Vec(a.a.map((x, i) => f(x, b.a[i]))); }
  if (a instanceof Mat || b instanceof Mat || a instanceof Vec || b instanceof Vec || a instanceof Pair || b instanceof Pair) throw new CalcErr('Dimension ERROR');
  if (isC(a) || isC(b)) return sub ? cSub(asC(a), asC(b)) : cAdd(asC(a), asC(b));
  return f(a, b);
}
function vMul(a, b) {
  if (a instanceof Mat && b instanceof Mat) return matMul(a, b);
  if (a instanceof Vec && b instanceof Vec) return vecCross(a, b);
  if (a instanceof Mat && !(isMV(b))) { if (isC(b)) throw MathErr(); return matMap(a, x => nMul(x, b)); }
  if (b instanceof Mat && !(isMV(a))) { if (isC(a)) throw MathErr(); return matMap(b, x => nMul(a, x)); }
  if (a instanceof Vec && !isMV(b)) { if (isC(b)) throw MathErr(); return new Vec(a.a.map(x => nMul(x, b))); }
  if (b instanceof Vec && !isMV(a)) { if (isC(a)) throw MathErr(); return new Vec(b.a.map(x => nMul(a, x))); }
  if (isMV(a) || isMV(b) || a instanceof Pair || b instanceof Pair) throw new CalcErr('Dimension ERROR');
  if (isC(a) || isC(b)) return cMul(asC(a), asC(b));
  return nMul(a, b);
}
const isMV = v => v instanceof Mat || v instanceof Vec;
function vDiv(a, b) {
  if (a instanceof Mat && !isMV(b) && !isC(b)) return matMap(a, x => nDiv(x, b));
  if (a instanceof Vec && !isMV(b) && !isC(b)) return new Vec(a.a.map(x => nDiv(x, b)));
  if (isMV(a) || isMV(b) || a instanceof Pair || b instanceof Pair) throw new CalcErr('Dimension ERROR');
  if (isC(a) || isC(b)) return cDiv(asC(a), asC(b));
  return nDiv(a, b);
}
function vPow(a, b) {
  if (a instanceof Mat) { if (isC(b) || isMV(b) || !nIsInt(b)) throw MathErr(); return matPow(a, Math.round(b.f)); }
  if (isMV(a) || isMV(b) || a instanceof Pair || b instanceof Pair) throw MathErr();
  if (isC(a) || isC(b)) return cNorm(asC(cPow(asC(a), b)));
  return nPow(a, b);
}
const vNeg = a => (a instanceof Mat ? matMap(a, nNeg) : a instanceof Vec ? new Vec(a.a.map(nNeg)) : isC(a) ? new Cx(nNeg(a.re), nNeg(a.im)) : nNeg(a));

// ---- 물리상수 / 단위변환 ----
const CONSTS = [
  ['mp', 1.672621777e-27], ['mn', 1.674927351e-27], ['me', 9.10938291e-31], ['mμ', 1.883531475e-28], ['a0', 5.2917721092e-11], ['h', 6.62606957e-34], ['μN', 5.05078353e-27], ['μB', 9.27400968e-24], ['ħ', 1.054571726e-34], ['α', 7.2973525698e-3],
  ['re', 2.8179403267e-15], ['λc', 2.4263102389e-12], ['γp', 2.675222005e8], ['λcp', 1.32140985623e-15], ['λcn', 1.319590906e-15], ['R∞', 10973731.568539], ['u', 1.660538921e-27], ['μp', 1.410606743e-26], ['μe', -9.2847643e-24], ['μn', -9.6623647e-27],
  ['μμ', -4.49044807e-26], ['F', 96485.3365], ['e', 1.602176565e-19], ['NA', 6.02214129e23], ['k', 1.3806488e-23], ['Vm', 0.022710953], ['R', 8.3144621], ['c0', 299792458], ['c1', 3.74177153e-16], ['c2', 0.01438777],
  ['σ', 5.670373e-8], ['ε0', 8.854187817e-12], ['μ0', 1.256637061e-6], ['Φ0', 2.067833758e-15], ['g', 9.80665], ['G0', 7.748091734e-5], ['Z0', 376.7303135], ['t', 273.15], ['G', 6.67384e-11], ['atm', 101325]];
const CONVS = [
  ['in▶cm', 2.54], ['cm▶in', 1 / 2.54], ['ft▶m', 0.3048], ['m▶ft', 1 / 0.3048], ['yd▶m', 0.9144], ['m▶yd', 1 / 0.9144], ['mile▶km', 1.609344], ['km▶mile', 1 / 1.609344], ['n mile▶m', 1852], ['m▶n mile', 1 / 1852],
  ['acre▶m²', 4046.8564224], ['m²▶acre', 1 / 4046.8564224], ['gal(US)▶ℓ', 3.785411784], ['ℓ▶gal(US)', 1 / 3.785411784], ['gal(UK)▶ℓ', 4.54609], ['ℓ▶gal(UK)', 1 / 4.54609], ['pc▶km', 30856775814671.9], ['km▶pc', 1 / 30856775814671.9], ['km/h▶m/s', 1 / 3.6], ['m/s▶km/h', 3.6],
  ['oz▶g', 28.349523125], ['g▶oz', 1 / 28.349523125], ['lb▶kg', 0.45359237], ['kg▶lb', 1 / 0.45359237], ['atm▶Pa', 101325], ['Pa▶atm', 1 / 101325], ['mmHg▶Pa', 133.322368421], ['Pa▶mmHg', 1 / 133.322368421], ['hp▶kW', 0.745699872], ['kW▶hp', 1 / 0.745699872],
  ['kgf/cm²▶Pa', 98066.5], ['Pa▶kgf/cm²', 1 / 98066.5], ['kgf·m▶J', 9.80665], ['J▶kgf·m', 1 / 9.80665], ['lbf/in²▶kPa', 6.894757293], ['kPa▶lbf/in²', 1 / 6.894757293], ['°F▶°C', 'F2C'], ['°C▶°F', 'C2F'], ['J▶cal', 1 / 4.184], ['cal▶J', 4.184]];
function convert(idx, x) {
  const c = CONVS[idx - 1][1];
  if (c === 'F2C') return nFloat((x.f - 32) * 5 / 9); if (c === 'C2F') return nFloat(x.f * 9 / 5 + 32);
  return nFloat(x.f * c);
}
// ---- 수치해석 ----
const XGK = [0.991455371120813, 0.949107912342759, 0.864864423359769, 0.741531185599394, 0.586087235467691, 0.405845151377397, 0.207784955007898, 0.0];
const WGK = [0.022935322010529, 0.063092092629979, 0.104790010322250, 0.140653259715525, 0.169004726639267, 0.190350578064785, 0.204432940075298, 0.209482141084728];
const WG = [0.129484966168870, 0.279705391489277, 0.381830050505119, 0.417959183673469];
function gk15(f, a, b) {
  const c = (a + b) / 2, h = (b - a) / 2, fc = f(c);
  let rk = fc * WGK[7], rg = fc * WG[3];
  for (let j = 0; j < 7; j++) { const dx = h * XGK[j], f1 = f(c - dx), f2 = f(c + dx); rk += WGK[j] * (f1 + f2); if (j % 2 === 1) rg += WG[(j - 1) / 2] * (f1 + f2); }
  return [rk * h, Math.abs((rk - rg) * h)];
}
function integrate(f, a, b) {
  if (a === b) return 0; let sign = 1; if (a > b) { [a, b] = [b, a]; sign = -1; }
  let evals = 0; const ff = x => { evals++; if (evals > 400000) throw new CalcErr('Time Out'); const v = f(x); if (!isFinite(v)) throw MathErr(); return v; };
  const N0_ = 16; let list = []; for (let i = 0; i < N0_; i++) { const lo = a + (b - a) * i / N0_, hi = a + (b - a) * (i + 1) / N0_; const [v, e] = gk15(ff, lo, hi); list.push({ lo, hi, v, e }); }
  let total = list.reduce((s, x) => s + x.v, 0), err = list.reduce((s, x) => s + x.e, 0);
  let guard = 0;
  while (err > 1e-12 * Math.max(1, Math.abs(total)) && guard++ < 4000) {
    let k = 0; for (let i = 1; i < list.length; i++) if (list[i].e > list[k].e) k = i;
    const it = list[k]; const mid = (it.lo + it.hi) / 2;
    if (Math.abs(it.hi - it.lo) < 1e-14 * Math.max(1, Math.abs(mid))) break;
    const [v1, e1] = gk15(ff, it.lo, mid), [v2, e2] = gk15(ff, mid, it.hi);
    list.splice(k, 1, { lo: it.lo, hi: mid, v: v1, e: e1 }, { lo: mid, hi: it.hi, v: v2, e: e2 });
    total = list.reduce((s, x) => s + x.v, 0); err = list.reduce((s, x) => s + x.e, 0);
  }
  return sign * total;
}
function derivative(f, x) { // Ridders
  const CON = 1.4, CON2 = CON * CON, NTAB = 12, SAFE = 2;
  let h = 0.05 * Math.max(1, Math.abs(x)), best = 0, err = 1e300; const a = Array.from({ length: NTAB }, () => new Array(NTAB).fill(0));
  a[0][0] = (f(x + h) - f(x - h)) / (2 * h);
  for (let i = 1; i < NTAB; i++) {
    h /= CON; a[0][i] = (f(x + h) - f(x - h)) / (2 * h); let fac = CON2;
    for (let j = 1; j <= i; j++) {
      a[j][i] = (a[j - 1][i] * fac - a[j - 1][i - 1]) / (fac - 1); fac *= CON2;
      const errt = Math.max(Math.abs(a[j][i] - a[j - 1][i]), Math.abs(a[j][i] - a[j - 1][i - 1]));
      if (errt <= err) { err = errt; best = a[j][i]; }
    }
    if (Math.abs(a[i][i] - a[i - 1][i - 1]) >= SAFE * err) break;
  }
  return best;
}
function solveRoot(g, x0) {
  const ok = v => isFinite(v);
  const safe = x => { try { const v = g(x); return ok(v) ? v : NaN; } catch (e) { return NaN; } };
  let x = x0, fx = safe(x);
  if (Math.abs(fx) === 0) return x;
  for (let it = 0; it < 200 && ok(fx); it++) {
    const h = 1e-6 * Math.max(1, Math.abs(x)); const d = (safe(x + h) - safe(x - h)) / (2 * h);
    if (!ok(d) || d === 0) break;
    let step = fx / d, nx = x - step, nf = safe(nx), tries = 0;
    while ((!ok(nf) || Math.abs(nf) > Math.abs(fx)) && tries++ < 30) { step /= 2; nx = x - step; nf = safe(nx); }
    if (!ok(nf)) break;
    const dx = Math.abs(nx - x); x = nx; fx = nf;
    if (Math.abs(fx) < 1e-14 || dx < 1e-15 * Math.max(1, Math.abs(x))) { if (Math.abs(fx) < 1e-8 * Math.max(1, Math.abs(x))) return x; break; }
  }
  // 구간 탐색
  let best = null;
  for (let s = 0.5; s < 1e9 && best === null; s *= 2) {
    const n = 60; let prevX = x0 - s, prevF = safe(prevX);
    for (let i = 1; i <= 2 * n; i++) {
      const cx = x0 - s + (2 * s) * i / (2 * n), cf = safe(cx);
      if (ok(prevF) && ok(cf) && (prevF === 0 || prevF * cf < 0)) {
        let lo = prevX, hi = cx, flo = prevF;
        if (prevF === 0) { const c = { x: prevX }; if (best === null || Math.abs(c.x - x0) < Math.abs(best - x0)) best = c.x; }
        else {
          for (let k = 0; k < 200; k++) { const m = (lo + hi) / 2, fm = safe(m); if (!ok(fm)) break; if (fm === 0) { lo = hi = m; break; } if (flo * fm < 0) hi = m; else { lo = m; flo = fm; } if (Math.abs(hi - lo) < 1e-15 * Math.max(1, Math.abs(m))) break; }
          const r = (lo + hi) / 2; if (best === null || Math.abs(r - x0) < Math.abs(best - x0)) best = r;
        }
        if (best !== null) break;
      }
      prevX = cx; prevF = cf;
    }
  }
  if (best === null) throw new CalcErr("Can't Solve");
  return best;
}
// 표준정규 CDF: Φ(t)
function normCdf(t) { if (t === 0) return 0.5; const v = integrate(x => Math.exp(-x * x / 2) / Math.sqrt(2 * Math.PI), 0, t); return 0.5 + v; }

// ---- 수식 컴파일러 (평탄 토큰 -> 클로저) ----
const VARS = ['A', 'B', 'C', 'D', 'E', 'F', 'X', 'Y', 'M'];
const TERMS = new Set([')', ',', 'F|', 'F]', 'M|', 'M]', 'R]', 'C]', 'N|', 'N]', 'A]', 'L|', 'L]', 'Σ|', 'Σ]', '∫|', '∫]', 'd|', 'd]', '^]', 'Q|', 'Q]']);
const STRUCT_START = new Set(['F[', 'M[', 'R[', 'C[', 'N[', 'A[', 'L[', 'Σ[', '∫[', 'd[']);
const FN_NAMES = {
  'sin(': 'sin', 'cos(': 'cos', 'tan(': 'tan', 'asin(': 'asin', 'acos(': 'acos', 'atan(': 'atan', 'sinh(': 'sinh', 'cosh(': 'cosh', 'tanh(': 'tanh', 'asinh(': 'asinh', 'acosh(': 'acosh', 'atanh(': 'atanh',
  'log(': 'log', 'ln(': 'ln', 'Abs(': 'abs', 'Rnd(': 'rnd', 'Not(': 'not', 'Neg(': 'neg', 'Conjg(': 'conj', 'arg(': 'arg', 'Re(': 'Re', 'Im(': 'Im',
  'det(': 'det', 'Trn(': 'trn', 'Ide(': 'ide', 'UnitV(': 'unitv', 'P(': 'P', 'Q(': 'Qd', 'R(': 'Rd', '√(': 'sqrt', '∛(': 'cbrt', 'Int(': 'Int', 'Intg(': 'Intg', 'S.xhat(': 'xhat', 'S.yhat(': 'yhat'
};
function compile(T, ctx) {
  let i = 0; const peek = () => T[i]; const nx = () => T[i++];
  const unit = () => ctx.angle;
  const isNumStart = t => t !== undefined && (/^[0-9.]$/.test(t) || (ctx.base === 16 && /^[A-F]$/.test(t)));
  const startsPrimary = t => t !== undefined && !TERMS.has(t) && (isNumStart(t) || ['π', 'e', 'i', 'Ans', 'PreAns', 'Ran#', 'D10'].includes(t) || VARS.includes(t) || STRUCT_START.has(t) || t === '(' || (t.length > 1 && t.endsWith('(') && t !== '(') || /^(Mat|Vct)[ABC]|^(MatAns|VctAns)$|^K\d+$|^S\./.test(t));
  const real = v => { if (v instanceof N) return v; if (v instanceof Cx) { if (nIsZero(v.im)) return v.re; } throw MathErr(); };
  const need = () => { if (peek() === undefined || TERMS.has(peek())) throw SynErr(); };
  const baseChk = v => { if (ctx.mode === 'BASE' && v instanceof N) { const b = BigInt(Math.trunc(v.f)); if (b < -2147483648n || b > 2147483647n) throw MathErr(); } return v; };
  const mkBin = (l, r, f) => () => baseChk(f(l(), r()));

  function parseOr() {
    let l = parseAnd();
    while (['or', 'xor', 'xnor'].includes(peek())) { const op = nx(); const r = parseAnd(); const ll = l; l = () => logic(op, ll(), r()); }
    return l;
  }
  function parseAnd() { let l = parseAdd(); while (peek() === 'and') { nx(); const r = parseAdd(); const ll = l; l = () => logic('and', ll(), r()); } return l; }
  function logic(op, a, b) {
    const x = BigInt.asIntN(32, BigInt(Math.trunc(real(a).f))), y = BigInt.asIntN(32, BigInt(Math.trunc(real(b).f)));
    const r = op === 'and' ? x & y : op === 'or' ? x | y : op === 'xor' ? x ^ y : ~(x ^ y);
    return nInt(Number(BigInt.asIntN(32, r)));
  }
  function parseAdd() {
    let l = parseMul();
    while (peek() === '+' || peek() === '-') { const op = nx(); need(); const r = parseMul(); const ll = l; l = mkBin(ll, r, (a, b) => vAdd(a, b, op === '-')); }
    return l;
  }
  function parseMul() {
    let l = parseNpr();
    while (peek() === '×' || peek() === '÷') { const op = nx(); need(); const r = parseNpr(); const ll = l; l = op === '×' ? mkBin(ll, r, vMul) : mkBin(ll, r, (a, b) => (ctx.mode === 'BASE' ? baseDiv(a, b) : vDiv(a, b))); }
    return l;
  }
  function baseDiv(a, b) { if (nIsZero(b)) throw MathErr(); return nInt(Math.trunc(a.f / b.f)); }
  function parseNpr() {
    let l = parseImpl();
    while (['nPr', 'nCr', 'Dot', '∠'].includes(peek())) {
      const op = nx(); need(); const r = parseImpl(); const ll = l;
      if (op === 'nPr') l = () => nPerm(real(ll()), real(r())); else if (op === 'nCr') l = () => nComb(real(ll()), real(r()));
      else if (op === 'Dot') l = () => { const a = ll(), b = r(); if (!(a instanceof Vec && b instanceof Vec)) throw MathErr(); return vecDot(a, b); };
      else l = () => { const rr = real(ll()), th = real(r()); return cNorm(polarToC(rr, th)); };
    }
    return l;
  }
  function polarToC(r, th) { return new Cx(nMul(r, trig('cos', th, unit())), nMul(r, trig('sin', th, unit()))); }
  function parseImpl() {
    let l = parseUnary();
    while (startsPrimary(peek())) { const r = parseUnary(); const ll = l; l = mkBin(ll, r, vMul); }
    return l;
  }
  function parseUnary() {
    if (peek() === '-' || peek() === '+') { const op = nx(); need(); const e = parseUnary(); return op === '-' ? () => vNeg(e()) : e; }
    return parsePow();
  }
  function parsePow() {
    let b = parsePrimary();
    for (;;) {
      const t = peek();
      if (t === '^[') { nx(); const e = parseSeq('^]'); const bb = b; b = () => baseChk(vPow(bb(), e())); }
      else if (t === '!') { nx(); const bb = b; b = () => nFact(real(bb())); }
      else if (t === '%') { nx(); const bb = b; b = () => vDiv(bb(), nInt(100)); }
      else if (t === 'ʳ') { nx(); const bb = b; b = () => convUnit(real(bb()), 'Rad'); }
      else if (t === 'ᵍ') { nx(); const bb = b; b = () => convUnit(real(bb()), 'Gra'); }
      else if (t === '°' || t === '′' || t === '″') { nx(); const bb = b; const k = t; b = () => convUnit(dmsPart(real(bb()), k), 'Deg'); }
      else if (/^Conv\d+$/.test(t)) { nx(); const bb = b; const idx = Number(t.slice(4)); b = () => convert(idx, real(bb())); }
      else if (t === '▶r') { nx(); const bb = b; b = () => toTarget(real(bb()), 'Rad'); }
      else if (t === '▶g') { nx(); const bb = b; b = () => toTarget(real(bb()), 'Gra'); }
      else if (t === '▶°') { nx(); const bb = b; b = () => toTarget(real(bb()), 'Deg'); }
      else break;
    }
    return b;
  }
  // 도분초: 30°15′10″  -> 연속 표기. ' 와 " 는 도 단위의 분/초로 환산
  function dmsPart(v, k) { return k === '°' ? v : k === '′' ? nDiv(v, nInt(60)) : nDiv(v, nInt(3600)); }
  function convUnit(v, from) { // from 단위의 값 -> 현재 단위
    const cur = unit(); if (from === cur) return v;
    let deg; if (from === 'Deg') deg = v; else if (from === 'Rad') deg = nDiv(nMul(v, nInt(180)), nPi()); else deg = nMul(v, nQ(new Q(9n, 10n)));
    if (cur === 'Deg') return deg; if (cur === 'Rad') return nMul(deg, nDiv(nPi(), nInt(180))); return nMul(deg, nQ(new Q(10n, 9n)));
  }
  function toTarget(v, target) { // 현재 단위 값 -> target 단위 값
    const cur = unit(); if (cur === target) return v;
    let deg; if (cur === 'Deg') deg = v; else if (cur === 'Rad') deg = nDiv(nMul(v, nInt(180)), nPi()); else deg = nMul(v, nQ(new Q(9n, 10n)));
    if (target === 'Deg') return deg; if (target === 'Rad') return nMul(deg, nDiv(nPi(), nInt(180))); return nMul(deg, nQ(new Q(10n, 9n)));
  }
  function parseSeq(end) { // 구조 내부 식 (end 토큰까지)
    need(); const e = parseOr(); if (peek() === end) nx(); else if (peek() !== undefined) throw SynErr(); return e;
  }
  function readNumber() {
    let s = ''; let dots = 0; const base = ctx.base || 10;
    while (isNumStart(peek())) { const t = nx(); if (t === '.') dots++; s += t; }
    if (dots > 1) throw SynErr();
    if (base !== 10) { const v = parseInt(s || '0', base); return nInt(v); }
    if (s === '.' ) throw SynErr();
    const q = qFromDec(s.startsWith('.') ? '0' + s : s.endsWith('.') ? s + '0' : s);
    const n = nQ(q, s.includes('.')); return n;
  }
  function applyFn(name, v) {
    if (v instanceof Mat || v instanceof Vec) {
      if (name === 'abs') return v instanceof Mat ? matMap(v, nAbs) : vecAbs(v);
      if (name === 'det') return matDet(v); if (name === 'trn') return matTrn(v);
      if (name === 'ide') throw MathErr();
      if (name === 'unitv') { const m = vecAbs(v); return new Vec(v.a.map(x => nDiv(x, m))); }
      throw MathErr();
    }
    if (name === 'det' || name === 'trn' || name === 'unitv') throw new CalcErr('Dimension ERROR');
    if (isC(v) && !nIsZero(v.im)) { if (['abs', 'arg', 'conj', 'Re', 'Im', 'sqrt', 'ln', 'log', 'sin', 'cos', 'tan'].includes(name)) return cFn(name, v, unit()); throw MathErr(); }
    if (name === 'conj') return real(v); if (name === 'arg') return nSign(real(v)) < 0 ? angOut(Math.PI, unit()) : N0; if (name === 'Re') return real(v); if (name === 'Im') return N0;
    const x = real(v);
    switch (name) {
      case 'sin': case 'cos': case 'tan': return trig(name, x, unit());
      case 'asin': case 'acos': case 'atan': return atrig(name, x, unit());
      case 'sinh': case 'cosh': case 'tanh': case 'asinh': case 'acosh': case 'atanh': return nHyp(name, x);
      case 'log': return nLog10(x); case 'ln': return nLn(x);
      case 'abs': return nAbs(x);
      case 'sqrt': if (x.f < 0) { if (ctx.mode === 'CMPLX') return cSqrt(new Cx(x, N0)); throw MathErr(); } return nSqrt(x);
      case 'cbrt': return nCbrt(x);
      case 'rnd': return roundDisp(x, ctx.st);
      case 'not': return nInt(Number(BigInt.asIntN(32, ~BigInt(Math.trunc(x.f)))));
      case 'neg': return nInt(-Math.trunc(x.f));
      case 'Int': return nInt(Math.trunc(x.f)); case 'Intg': return nInt(Math.floor(x.f));
      case 'xhat': { if (!ctx.statReg) throw MathErr(); return nFloat(regX(ctx.statReg, x.f)); }
      case 'yhat': { if (!ctx.statReg) throw MathErr(); return nFloat(regY(ctx.statReg, x.f)); }
      case 'P': return nFloat(normCdf(x.f)); case 'Qd': return nFloat(normCdf(x.f) - 0.5); case 'Rd': return nFloat(1 - normCdf(x.f));
      case 'ide': { const n = Math.round(x.f); if (n < 1 || n > 3) throw MathErr(); return new Mat(Array.from({ length: n }, (_, r) => Array.from({ length: n }, (_, c) => (r === c ? N1 : N0)))); }
    }
    throw SynErr();
  }
  function withX(val, f) { const old = ctx.vars.X; ctx.vars.X = val; try { return f(); } finally { ctx.vars.X = old; } }
  function parsePrimary() {
    const t = nx();
    if (t === undefined || TERMS.has(t)) { if (t !== undefined) i--; throw SynErr(); }
    if (isNumStart(t)) {
      i--; let v = readNumber();
      if (peek() === '°' || peek() === '′' || peek() === '″') {
        let tot = N0, mode = 0; // 0=도 1=분 2=초
        const unit1 = nx(); if (unit1 === '°') tot = v; else if (unit1 === '′') tot = nDiv(v, nInt(60)); else tot = nDiv(v, nInt(3600));
        if (unit1 === '°' && isNumStart(peek())) { const m = readNumber(); if (peek() === '′') { nx(); tot = nAdd(tot, nDiv(m, nInt(60))); if (isNumStart(peek())) { const sc = readNumber(); if (peek() === '″') { nx(); tot = nAdd(tot, nDiv(sc, nInt(3600))); } else throw SynErr(); } } else throw SynErr(); }
        else if (unit1 === '′' && isNumStart(peek())) { const sc = readNumber(); if (peek() === '″') { nx(); tot = nAdd(tot, nDiv(sc, nInt(3600))); } else throw SynErr(); }
        const tt = tot; return () => convUnit(tt, 'Deg');
      }
      return () => v;
    }
    if (t.startsWith('S.') && !t.endsWith('(')) { const nm = t.slice(2); return () => { const v = ctx.stat && ctx.stat[nm]; if (v === undefined || v === null || Number.isNaN(v)) throw MathErr(); return nFloat(v); }; }
    if (t === 'D10') return () => nInt(10);
    if (t === 'π') return () => nPi(); if (t === 'e') return () => nE();
    if (t === 'i') { if (ctx.mode !== 'CMPLX') throw MathErr(); return () => new Cx(N0, N1); }
    if (VARS.includes(t)) return () => ctx.vars[t] || N0;
    if (t === 'Ans') return () => ctx.ans || N0; if (t === 'PreAns') return () => ctx.preAns || N0;
    if (t === 'Ran#') return () => nQ(new Q(BigInt(Math.floor(Math.random() * 1000)), 1000n), true);
    if (/^K\d+$/.test(t)) { const c = CONSTS[Number(t.slice(1)) - 1]; return () => nFloat(c[1]); }
    if (/^Mat[ABC]$|^MatAns$/.test(t)) return () => { const m = ctx.mats[t.slice(3)]; if (!m) throw MathErr(); return m; };
    if (/^Vct[ABC]$|^VctAns$/.test(t)) return () => { const m = ctx.vcts[t.slice(3)]; if (!m) throw MathErr(); return m; };
    if (t === '(') { need(); const e = parseOr(); if (peek() === ')') nx(); else if (peek() !== undefined) throw SynErr(); return e; }
    if (t === 'F[') { const n = parseSeq('F|'); const d = parseSeq('F]'); return () => vDiv(n(), d()); }
    if (t === 'M[') { const w = parseSeq('M|'); const n = parseSeq('M|'); const d = parseSeq('M]'); return () => { const ww = real(w()); const fr = nDiv(real(n()), real(d())); return nSign(ww) < 0 ? nSub(ww, fr) : nAdd(ww, fr); }; }
    if (t === 'R[') { const e = parseSeq('R]'); return () => applyFn('sqrt', e()); }
    if (t === 'C[') { const e = parseSeq('C]'); return () => applyFn('cbrt', e()); }
    if (t === 'N[') { const k = parseSeq('N|'); const e = parseSeq('N]'); return () => nRoot(real(k()), real(e())); }
    if (t === 'A[') { const e = parseSeq('A]'); return () => applyFn('abs', e()); }
    if (t === 'L[') { const b = parseSeq('L|'); const a = parseSeq('L]'); return () => nLogBase(real(b()), real(a())); }
    if (t === 'Σ[') {
      const s = parseSeq('Σ|'); const e = parseSeq('Σ|'); const f = parseSeq('Σ]');
      return () => { const a = Math.round(real(s()).f), b = Math.round(real(e()).f); if (b - a > 100000) throw MathErr(); let acc = N0; for (let k = a; k <= b; k++) acc = vAdd(acc, withX(nInt(k), f)); return acc; };
    }
    if (t === '∫[') {
      const f = parseSeq('∫|'); const lo = parseSeq('∫|'); const hi = parseSeq('∫]');
      return () => { const a = real(lo()).f, b = real(hi()).f; const g = x => real(withX(nFloat(x), f)).f; return nFloat(integrate(g, a, b)); };
    }
    if (t === 'd[') {
      const f = parseSeq('d|'); const pt = parseSeq('d]');
      return () => { const a = real(pt()).f; const g = x => real(withX(nFloat(x), f)).f; return nFloat(derivative(g, a)); };
    }
    if (t === 'Pol(') {
      const a = parseOr(); if (nx() !== ',') throw SynErr(); const b = parseOr(); if (peek() === ')') nx();
      return () => { const x = real(a()), y = real(b()); const r = nSqrt(nAdd(nMul(x, x), nMul(y, y))); const th = angOut(Math.atan2(y.f, x.f), unit()); ctx.vars.X = r; ctx.vars.Y = th; return new Pair('r=', r, 'θ=', th); };
    }
    if (t === 'Rec(') {
      const a = parseOr(); if (nx() !== ',') throw SynErr(); const b = parseOr(); if (peek() === ')') nx();
      return () => { const r = real(a()), th = real(b()); const x = nMul(r, trig('cos', th, unit())), y = nMul(r, trig('sin', th, unit())); ctx.vars.X = x; ctx.vars.Y = y; return new Pair('X=', x, 'Y=', y); };
    }
    if (t === 'RanInt(') {
      const a = parseOr(); if (nx() !== ',') throw SynErr(); const b = parseOr(); if (peek() === ')') nx();
      return () => { const lo = Math.round(real(a()).f), hi = Math.round(real(b()).f); if (hi < lo) throw ArgErr(); return nInt(lo + Math.floor(Math.random() * (hi - lo + 1))); };
    }
    if (t === 'Angle(') {
      const a = parseOr(); if (nx() !== ',') throw SynErr(); const b = parseOr(); if (peek() === ')') nx();
      return () => { const x = a(), y = b(); if (!(x instanceof Vec && y instanceof Vec)) throw MathErr(); const c = vecDot(x, y).f / (vecAbs(x).f * vecAbs(y).f); return angOut(Math.acos(Math.max(-1, Math.min(1, c))), unit()); };
    }
    if (/^Conv\d+\($/.test(t)) { const idx = Number(t.slice(4, -1)); need(); const e = parseOr(); if (peek() === ')') nx(); return () => convert(idx, real(e())); }
    if (FN_NAMES[t]) {
      const name = FN_NAMES[t]; need(); const e = parseOr(); if (peek() === ')') nx(); else if (peek() !== undefined) throw SynErr();
      return () => baseChk(applyFn(name, e()));
    }
    throw SynErr();
  }
  // DMS 연속표기: 숫자° 숫자′ 숫자″ 를 하나의 값으로 합침
  function parseDMS(first) { return first; }
  const root = parseOr();
  if (i < T.length) { if (T[i] === ')') { throw SynErr(); } throw SynErr(); }
  return root;
}
// ===================== 3. 계산 세션 / STAT / EQN / TABLE / SOLVE / BASE =====================
function makeCtx() {
  return {
    angle: 'Deg', mode: 'COMP', base: 10, vars: {}, ans: N0, preAns: N0, mats: {}, vcts: {},
    st: { fmt: 'Norm1', n: 2, frac: 'd/c', disp: 'a+bi', eng: false, dot: '.', angle: 'Deg' }
  };
}
function syncSt(ctx) { ctx.st.angle = ctx.angle; return ctx.st; }
function evalTokens(tokens, ctx) {
  syncSt(ctx);
  if (!tokens.length) throw SynErr();
  const f = compile(tokens, ctx);
  let v = f();
  if (v instanceof Cx && ctx.mode !== 'CMPLX') { v = cNorm(v); }
  return v;
}
function commitAns(ctx, v) { ctx.preAns = ctx.ans; ctx.ans = v; if (v instanceof Mat) ctx.mats.Ans = v; if (v instanceof Vec) ctx.vcts.Ans = v; }
function usedVars(tokens) { const s = new Set(); for (const t of tokens) if (VARS.includes(t) && t !== 'M') s.add(t); return [...s]; }
// SOLVE:  lhs = rhs  ,  변수 v , 초기값 guess
function solveFor(tokens, ctx, v, guess) {
  syncSt(ctx);
  const eq = tokens.indexOf('=');
  const L = eq >= 0 ? tokens.slice(0, eq) : tokens, R = eq >= 0 ? tokens.slice(eq + 1) : [];
  const fl = compile(L, ctx); const fr = R.length ? compile(R, ctx) : () => N0;
  const old = ctx.vars[v];
  const g = x => { ctx.vars[v] = nFloat(x); const a = fl(), b = fr(); if (!(a instanceof N) || !(b instanceof N)) throw MathErr(); return a.f - b.f; };
  try {
    const x = solveRoot(g, guess);
    ctx.vars[v] = nFloat(x); const lv = fl(), rv = fr();
    const lr = nSub(lv, rv).f;
    // 가능한 경우 정수/단순 유리수로 스냅
    let xs = x; const r = Math.round(x); if (Math.abs(x - r) < 1e-12 * Math.max(1, Math.abs(x))) { ctx.vars[v] = nInt(r); try { if (Math.abs(g(r)) < 1e-12) xs = r; } catch (e) { } }
    const res = Number.isInteger(xs) && xs === r && Math.abs(g(r)) < 1e-12 ? nInt(r) : nFloat(x);
    ctx.vars[v] = res; return { x: res, lr: nFloat(lr) };
  } finally { if (old === undefined) delete ctx.vars[v]; else ctx.vars[v] = old; }
}
// ---------------- BASE-N ----------------
function baseParse(str, base) { // 입력 토큰 숫자를 정수로
  return nInt(parseInt(str || '0', base));
}
// ---------------- STAT ----------------
const REG_TYPES = ['Lin', 'Quad', 'Log', 'e^', 'ab^', 'Pow', 'Inv'];
function gauss(A, b) {
  const n = A.length; const M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    if (Math.abs(M[p][c]) < 1e-300) throw MathErr();
    [M[p], M[c]] = [M[c], M[p]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c] / M[c][c]; for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k]; }
  }
  return M.map((r, i) => r[n] / r[i]);
}
function polyFit(xs, ys, deg) {
  const n = deg + 1; const A = Array.from({ length: n }, () => new Array(n).fill(0)); const b = new Array(n).fill(0);
  for (let i = 0; i < xs.length; i++) { for (let r = 0; r < n; r++) { b[r] += ys[i] * Math.pow(xs[i], r); for (let c = 0; c < n; c++) A[r][c] += Math.pow(xs[i], r + c); } }
  return gauss(A, b);
}
function statCompute(data, withY, freq) { // data: [[x,y?,freq]]
  const rows = data.filter(r => r[0] !== null && r[0] !== undefined);
  const f = rows.map(r => (freq ? (r[withY ? 2 : 1] ?? 1) : 1));
  const X = rows.map(r => r[0]); const Y = withY ? rows.map(r => r[1] ?? 0) : null;
  const n = f.reduce((a, b) => a + b, 0); if (n === 0) throw new CalcErr('Math ERROR');
  const sum = a => a.reduce((s, v, i) => s + v * f[i], 0);
  const sx = sum(X), sx2 = sum(X.map(v => v * v)), sx3 = sum(X.map(v => v ** 3)), sx4 = sum(X.map(v => v ** 4));
  const mean = sx / n; const ssx = sx2 - sx * sx / n;
  const out = { n, sumx: sx, sumx2: sx2, sumx3: sx3, sumx4: sx4, mean, sigX: Math.sqrt(Math.max(0, ssx / n)), sX: n > 1 ? Math.sqrt(Math.max(0, ssx / (n - 1))) : NaN, minX: Math.min(...X), maxX: Math.max(...X) };
  const sorted = X.flatMap((v, i) => Array(Math.round(f[i])).fill(v)).sort((a, b) => a - b);
  const med = q => { const m = sorted.length; if (!m) return NaN; const pos = q * (m + 1) - 1; const lo = Math.floor(pos), hi = Math.ceil(pos); if (lo < 0) return sorted[0]; if (hi >= m) return sorted[m - 1]; return sorted[lo] + (sorted[hi] - sorted[lo]) * (pos - lo); };
  out.med = med(0.5); out.Q1 = (() => { const m = sorted.length; const h = sorted.slice(0, Math.floor(m / 2)); const k = h.length; return k ? (k % 2 ? h[(k - 1) / 2] : (h[k / 2 - 1] + h[k / 2]) / 2) : NaN; })();
  out.Q3 = (() => { const m = sorted.length; const h = sorted.slice(Math.ceil(m / 2)); const k = h.length; return k ? (k % 2 ? h[(k - 1) / 2] : (h[k / 2 - 1] + h[k / 2]) / 2) : NaN; })();
  if (withY) {
    const sy = sum(Y), sy2 = sum(Y.map(v => v * v)), sxy = sum(X.map((v, i) => v * Y[i])), sx2y = sum(X.map((v, i) => v * v * Y[i]));
    const ssy = sy2 - sy * sy / n;
    Object.assign(out, { sumy: sy, sumy2: sy2, sumxy: sxy, sumx2y: sx2y, meanY: sy / n, sigY: Math.sqrt(Math.max(0, ssy / n)), sY: n > 1 ? Math.sqrt(Math.max(0, ssy / (n - 1))) : NaN, minY: Math.min(...Y), maxY: Math.max(...Y), X, Y, f });
  }
  return out;
}
function regress(type, S) {
  const { X, Y, f } = S; const ex = [], ey = [];
  for (let i = 0; i < X.length; i++) for (let k = 0; k < Math.round(f[i]); k++) { ex.push(X[i]); ey.push(Y[i]); }
  const tx = { Lin: v => v, Quad: v => v, Log: v => Math.log(v), 'e^': v => v, 'ab^': v => v, Pow: v => Math.log(v), Inv: v => 1 / v }[type];
  const ty = { Lin: v => v, Quad: v => v, Log: v => v, 'e^': v => Math.log(v), 'ab^': v => Math.log(v), Pow: v => Math.log(v), Inv: v => v }[type];
  const xs = ex.map(tx), ys = ey.map(ty); if (xs.some(v => !isFinite(v)) || ys.some(v => !isFinite(v))) throw MathErr();
  const n = xs.length; const mx = xs.reduce((a, b) => a + b, 0) / n, my = ys.reduce((a, b) => a + b, 0) / n;
  let sxx = 0, syy = 0, sxy = 0; for (let i = 0; i < n; i++) { sxx += (xs[i] - mx) ** 2; syy += (ys[i] - my) ** 2; sxy += (xs[i] - mx) * (ys[i] - my); }
  let A, B, C, r = sxy / Math.sqrt(sxx * syy);
  if (type === 'Quad') { [C, B, A] = polyFit(xs, ys, 2); return { A: C, B, C: A, r: NaN, type }; }
  const b = sxy / sxx, a = my - b * mx;
  if (type === 'Lin') { A = a; B = b; } else if (type === 'Log') { A = a; B = b; } else if (type === 'e^') { A = Math.exp(a); B = b; } else if (type === 'ab^') { A = Math.exp(a); B = Math.exp(b); } else if (type === 'Pow') { A = Math.exp(a); B = b; } else { A = a; B = b; }
  return { A, B, r, type };
}
function regY(R, x) {
  const { A, B, C, type } = R;
  switch (type) { case 'Lin': return A + B * x; case 'Quad': return A + B * x + C * x * x; case 'Log': return A + B * Math.log(x); case 'e^': return A * Math.exp(B * x); case 'ab^': return A * Math.pow(B, x); case 'Pow': return A * Math.pow(x, B); case 'Inv': return A + B / x; }
}
function regX(R, y) {
  const { A, B, C, type } = R;
  switch (type) {
    case 'Lin': return (y - A) / B; case 'Quad': { const d = B * B - 4 * C * (A - y); if (d < 0) throw MathErr(); return (-B + Math.sqrt(d)) / (2 * C); }
    case 'Log': return Math.exp((y - A) / B); case 'e^': return Math.log(y / A) / B; case 'ab^': return Math.log(y / A) / Math.log(B); case 'Pow': return Math.pow(y / A, 1 / B); case 'Inv': return B / (y - A);
  }
}
// ---------------- EQN ----------------
function eqnSimul(rows, n) { // rows: [[a1,b1,(c1),d1],...] N 값
  const A = new Mat(rows.map(r => r.slice(0, n))); const b = new Mat(rows.map(r => [r[n]]));
  if (nIsZero(matDet(A))) throw new CalcErr('Math ERROR');
  const x = matMul(matInv(A), b); return x.a.map(r => r[0]);
}
function ratRoots(co) { // 정수 계수 다항식의 유리근
  const q = co.map(c => (nIsRat(c) ? c.ex.ratQ() : null)); if (q.some(v => !v)) return [];
  let D = 1n; for (const v of q) D = (D * v.d) / bgcd(D, v.d);
  const ints = q.map(v => (v.n * D) / v.d); const a0 = ints[ints.length - 1], an = ints[0]; if (a0 === 0n) return [new Q(0n)];
  const divs = n => { n = babs(n); const out = []; if (n > 10n ** 9n) return out; const N_ = Number(n); for (let i = 1; i * i <= N_; i++) if (N_ % i === 0) { out.push(BigInt(i)); if (i * i !== N_) out.push(BigInt(N_ / i)); } return out; };
  const res = [];
  for (const p of divs(a0)) for (const s of divs(an)) for (const sg of [1n, -1n]) {
    const r = new Q(sg * p, s); let v = new Q(0n); for (const c of ints) v = v.mul(r).add(new Q(c)); if (v.isZero() && !res.some(x => x.cmp(r) === 0)) res.push(r);
  }
  return res;
}
function eqnQuad(a, b, c, cmplx) {
  if (nIsZero(a)) throw MathErr();
  const disc = nSub(nMul(b, b), nMul(nInt(4), nMul(a, c))); const two = nMul(nInt(2), a); const nb = nNeg(b);
  if (nSign(disc) >= 0) { const s = nSqrt(disc); return { roots: [nDiv(nAdd(nb, s), two), nDiv(nSub(nb, s), two)], disc }; }
  if (!cmplx) throw new CalcErr('Math ERROR');
  const s = nSqrt(nNeg(disc)); const re = nDiv(nb, two), im = nDiv(s, two);
  return { roots: [cNorm(new Cx(re, im)), cNorm(new Cx(re, nNeg(im)))], disc };
}
function eqnCubic(a, b, c, d) {
  if (nIsZero(a)) throw MathErr();
  // 유리근 먼저
  const rr = ratRoots([a, b, c, d]);
  if (rr.length) {
    const r = nQ(rr[0]); // 조립제법
    const b1 = a, c1 = nAdd(b, nMul(r, b1)), d1 = nAdd(c, nMul(r, c1));
    const qd = eqnQuad(b1, c1, d1, true); return [r, ...qd.roots];
  }
  const A = b.f / a.f, B = c.f / a.f, C = d.f / a.f; const p = B - A * A / 3, q = 2 * A ** 3 / 27 - A * B / 3 + C; const disc = (q / 2) ** 2 + (p / 3) ** 3; const sh = A / 3;
  if (disc > 1e-14) { const sq = Math.sqrt(disc); const u = Math.cbrt(-q / 2 + sq), v = Math.cbrt(-q / 2 - sq); const y = u + v; const re = -y / 2 - sh, im = (u - v) * Math.sqrt(3) / 2; return [nFloat(y - sh), cNorm(new Cx(nFloat(re), nFloat(im))), cNorm(new Cx(nFloat(re), nFloat(-im)))]; }
  if (Math.abs(disc) <= 1e-14) { const u = Math.cbrt(-q / 2); return [nFloat(2 * u - sh), nFloat(-u - sh), nFloat(-u - sh)]; }
  const r = Math.sqrt(-(p ** 3) / 27), phi = Math.acos(Math.max(-1, Math.min(1, -q / (2 * r)))); const m = 2 * Math.cbrt(r);
  return [0, 1, 2].map(k => nFloat(m * Math.cos((phi + 2 * Math.PI * k) / 3) - sh));
}
function eqnQuartic(c) { // 4차는 Durand–Kerner (복소근)
  const a0 = c.map(v => v.f); const n = a0.length - 1; const co = a0.map(v => v / a0[0]);
  let roots = Array.from({ length: n }, (_, k) => [Math.pow(0.4, k) * Math.cos(0.9 * k + 0.4), Math.pow(0.4, k) * Math.sin(0.9 * k + 0.4)]);
  const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]; const sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
  const div = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  for (let it = 0; it < 500; it++) {
    let maxd = 0;
    for (let i = 0; i < n; i++) {
      let p = [1, 0]; for (let k = 1; k <= n; k++) p = [p[0] * roots[i][0] - p[1] * roots[i][1] + co[k], p[0] * roots[i][1] + p[1] * roots[i][0]];
      let den = [1, 0]; for (let j = 0; j < n; j++) if (j !== i) den = mul(den, sub(roots[i], roots[j]));
      const dlt = div(p, den); roots[i] = sub(roots[i], dlt); maxd = Math.max(maxd, Math.hypot(dlt[0], dlt[1]));
    }
    if (maxd < 1e-15) break;
  }
  return roots.map(r => cNorm(new Cx(nFloat(Math.abs(r[0]) < 1e-12 ? 0 : r[0]), nFloat(Math.abs(r[1]) < 1e-12 ? 0 : r[1]))));
}
// ---------------- TABLE ----------------
function tableCalc(tokF, tokG, ctx, start, end, step) {
  if (!(step.f !== 0)) throw new CalcErr('Math ERROR');
  const cnt = Math.floor((end.f - start.f) / step.f + 1e-9) + 1; const lim = tokG ? 20 : 30;
  if (cnt < 1 || cnt > lim) throw new CalcErr('Math ERROR');
  const fF = compile(tokF, ctx), fG = tokG ? compile(tokG, ctx) : null; const rows = [];
  const old = ctx.vars.X;
  try {
    for (let i = 0; i < cnt; i++) {
      const x = nAdd(start, nMul(step, nInt(i))); ctx.vars.X = x;
      const row = { x }; try { row.f = fF(); } catch (e) { row.f = null; } if (fG) { try { row.g = fG(); } catch (e) { row.g = null; } } rows.push(row);
    }
  } finally { if (old === undefined) delete ctx.vars.X; else ctx.vars.X = old; }
  return rows;
}
// ---------------- 내보내기 (Node 테스트용) ----------------
if (typeof module !== 'undefined') { module.exports = { makeCtx, evalTokens, valNode, toText, commitAns }; }
// ===================== 4. 결과 포맷터 (자연 표시 트리) =====================
// 노드: {k:'txt',s} {k:'row',c:[...]} {k:'frac',n,d} {k:'sqrt',c} {k:'sup',c} {k:'mixed',w,n,d}
//       {k:'mat',rows:[[node]]} {k:'vec',c:[node]} {k:'lines',c:[node]}
const T = s => ({ k: 'txt', s });
const ROW = (...c) => ({ k: 'row', c: c.flat() });
const digitsOf = b => babs(b).toString().length;

function decParts(f, st) {
  // 반환: {neg, mant:'1.234', exp:null|int}
  const neg = f < 0; const a = Math.abs(f);
  if (a === 0) return { neg: false, mant: st.fmt === 'Fix' ? (0).toFixed(st.n) : '0', exp: null };
  const asSci = (digits, strip) => {
    let s = a.toExponential(Math.max(0, digits - 1)); let [m, e] = s.split('e'); let ex = parseInt(e, 10);
    if (st.eng) { const sh = ((ex % 3) + 3) % 3; ex -= sh; const v = a / Math.pow(10, ex); let ms = v.toPrecision(digits); if (ms.includes('e')) ms = v.toFixed(0); m = ms; }
    if (strip && m.includes('.')) m = m.replace(/0+$/, '').replace(/\.$/, '');
    return { neg, mant: m, exp: ex };
  };
  if (st.fmt === 'Fix') {
    if (a >= 1e10) return asSci(10, true);
    const s = a.toFixed(st.n); return { neg, mant: s, exp: null };
  }
  if (st.fmt === 'Sci') return asSci(st.n === 0 ? 10 : st.n, false);
  // Norm
  const lowLim = st.fmt === 'Norm2' ? 1e-9 : 1e-2;
  if (a < lowLim || a >= 1e10) return asSci(10, true);
  let s = Number(a.toPrecision(10));
  let str = s.toString(); if (str.includes('e')) str = s.toFixed(12).replace(/0+$/, '');
  if (str.includes('.')) str = str.replace(/0+$/, '').replace(/\.$/, '');
  if (Math.abs(s) >= 1e10) return asSci(10, true);
  return { neg, mant: str, exp: null };
}
function decNode(f, st) {
  const p = decParts(f, st); const kids = [];
  if (p.neg) kids.push(T('−'));
  let m = p.mant; if (st.dot === ',') m = m.replace('.', ',');
  kids.push(T(m));
  if (p.exp !== null) { kids.push(T('×10')); kids.push({ k: 'sup', c: [T(String(p.exp).replace('-', '−'))] }); }
  return ROW(kids);
}
function radTerm(c, n, p, first, sign) { // c: BigInt(양수), n: 제곱인수 없는 정수
  const kids = [];
  if (n === 1 && p === 0) kids.push(T(c.toString()));
  else {
    if (c !== 1n) kids.push(T(c.toString()));
    if (p) kids.push(T('π'));
    if (n > 1) kids.push({ k: 'sqrt', c: [T(String(n))] });
  }
  return kids;
}
function exactNode(a, st) {
  // 반환 null 이면 소수 표시 사용
  const ex = a.ex; if (!ex || a.dec) return null;
  if (ex.isZero()) return T('0');
  const terms = ex.t; const p = ex.p;
  if (terms.length > 3) return null;
  if (p && terms.some(([n]) => n > 1) && terms.length > 1) return null;
  if (p && terms.length > 1) return null;
  // 공통 분모
  let D = 1n; for (const [, q] of terms) { const d = q.d; D = (D * d) / bgcd(D, d); }
  let coefs = terms.map(([n, q]) => [n, (q.n * D) / q.d]);
  let g = D; for (const [, c] of coefs) g = bgcd(g, c);
  if (g > 1n) { D /= g; coefs = coefs.map(([n, c]) => [n, c / g]); }
  let tot = digitsOf(D); for (const [, c] of coefs) tot += digitsOf(c);
  const allNeg = coefs.every(([, c]) => c < 0n);
  // 순수 유리수
  if (!p && terms.length === 1 && terms[0][0] === 1) {
    const q = terms[0][1]; const neg = q.n < 0n; const an = babs(q.n);
    if (q.d === 1n) { if (digitsOf(q.n) > 10) return null; return ROW(neg ? T('−') : [], T(an.toString())); }
    if (digitsOf(q.n) + digitsOf(q.d) > 9) return null;
    if (st.frac === 'ab/c' && an > q.d) {
      const w = an / q.d, r = an % q.d;
      return ROW(neg ? T('−') : [], { k: 'mixed', w: T(w.toString()), n: T(r.toString()), d: T(q.d.toString()) });
    }
    return ROW(neg ? T('−') : [], { k: 'frac', n: T(an.toString()), d: T(q.d.toString()) });
  }
  if (tot > 12) return null;
  const flip = allNeg; if (flip) coefs = coefs.map(([n, c]) => [n, -c]);
  if (coefs[0][1] < 0n) { const k = coefs.findIndex(([, c]) => c > 0n); if (k > 0) coefs.unshift(coefs.splice(k, 1)[0]); }
  const num = []; let firstT = true;
  for (const [n, c] of coefs) {
    const neg = c < 0n; const ac = babs(c);
    if (firstT) { if (neg) num.push(T('−')); } else num.push(T(neg ? ' − ' : ' + '));
    num.push(...radTerm(ac, n, p, firstT)); firstT = false;
  }
  const numNode = ROW(num);
  const body = D === 1n ? numNode : { k: 'frac', n: numNode, d: T(D.toString()) };
  return ROW(flip ? T('−') : [], body);
}
function realNode(a, st, forceDec) {
  const fs = (st.fmt === 'Fix' || st.fmt === 'Sci') && nIsRat(a) && a.ex.ratQ().d === 1n && !a.dec;
  if (!forceDec && !fs) { const e = exactNode(a, st); if (e) return e; }
  return decNode(a.f, st);
}
const isExactNode = (a, st) => !!exactNode(a, st);
function absN(a) { return nSign(a) < 0 ? nNeg(a) : a; }
function cxNode(c, st, forceDec) {
  if (st.disp === 'r∠θ') {
    const r = cAbs(c); const th = angOut(Math.atan2(c.im.f, c.re.f), st.angle);
    return ROW(realNode(r, st, forceDec), T('∠'), realNode(th, st, forceDec));
  }
  const kids = [];
  if (!nIsZero(c.re)) kids.push(realNode(c.re, st, forceDec));
  const neg = nSign(c.im) < 0; const ai = absN(c.im);
  if (kids.length) kids.push(T(neg ? ' − ' : ' + ')); else if (neg) kids.push(T('−'));
  const isOne = nIsRat(ai) && ai.ex.ratQ().n === 1n && ai.ex.ratQ().d === 1n && !ai.dec;
  if (!isOne) { const n = realNode(ai, st, forceDec); const simple = !(n.c && n.c.some(x => x.k === 'txt' && /[+−]/.test(x.s) && x.s.length === 3)); kids.push(simple ? n : ROW(T('('), n, T(')'))); }
  kids.push(T('i'));
  return ROW(kids);
}
function valNode(v, st, forceDec) {
  if (v instanceof N) return realNode(v, st, forceDec);
  if (v instanceof Cx) return cxNode(v, st, forceDec);
  const st2 = Object.assign({}, st, { frac: 'd/c' });
  if (v instanceof Mat) return { k: 'mat', rows: v.a.map(r => r.map(x => realNode(x, st2, forceDec))) };
  if (v instanceof Vec) return { k: 'vec', c: v.a.map(x => realNode(x, st2, forceDec)) };
  if (v instanceof Pair) return { k: 'lines', c: [ROW(T(v.l1), valNode(v.a, st, forceDec)), ROW(T(v.l2), valNode(v.b, st, forceDec))] };
  return T(String(v));
}
// 결과가 S⇔D 로 소수 전환 가능한지 (정확표시일 때만 의미 있음)
function canToggle(v, st) {
  if (v instanceof N) return isExactNode(v, st);
  if (v instanceof Cx) return isExactNode(v.re, st) || isExactNode(v.im, st);
  if (v instanceof Mat) return v.a.some(r => r.some(x => isExactNode(x, st)));
  if (v instanceof Vec) return v.a.some(x => isExactNode(x, st));
  return false;
}
function toText(node) {
  if (!node) return '';
  switch (node.k) {
    case 'txt': return node.s;
    case 'row': return node.c.map(toText).join('');
    case 'frac': return '(' + toText(node.n) + ')/(' + toText(node.d) + ')';
    case 'mixed': return toText(node.w) + ' ' + toText(node.n) + '/' + toText(node.d);
    case 'sqrt': return '√(' + node.c.map(toText).join('') + ')';
    case 'sup': return '^' + node.c.map(toText).join('');
    case 'mat': return '[' + node.rows.map(r => '[' + r.map(toText).join(',') + ']').join(',') + ']';
    case 'vec': return '[' + node.c.map(toText).join(',') + ']';
    case 'lines': return node.c.map(toText).join(' ; ');
  }
  return '';
}
// ---- 60진법 ----
function dmsString(f) {
  const neg = f < 0; let a = Math.abs(f); let d = Math.floor(a + 1e-12); let r = (a - d) * 60; let m = Math.floor(r + 1e-9); let s = (r - m) * 60;
  s = Math.round(s * 1e8) / 1e8; if (s >= 60) { s -= 60; m += 1; } if (m >= 60) { m -= 60; d += 1; }
  const ss = Number(s.toFixed(4)).toString();
  return (neg ? '−' : '') + d + '°' + m + '′' + ss + '″';
}
// ---- N진법 ----
function baseStr(v, base) {
  let x = BigInt(Math.trunc(v.f));
  if (base === 10) return x.toString();
  const u = BigInt.asUintN(32, x);
  let s = u.toString(base).toUpperCase();
  if (base === 2) s = s.padStart(1, '0'); return s;
}
function baseFmtNode(v, base) {
  if (!(v instanceof N)) throw MathErr();
  const x = BigInt(Math.trunc(v.f)); const s = baseStr(v, base);
  if (base === 2) { const pad = s.padStart(Math.ceil(s.length / 4) * 4, '0'); return T(pad.replace(/(.{4})(?=.)/g, '$1 ')); }
  return T(s);
}
// ===================== 5. UI : 상태 / 렌더링 / 에디터 =====================
const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
function haptic(kind) { try { if (window.AndroidBridge && AndroidBridge.haptic) AndroidBridge.haptic(kind | 0); else if (navigator.vibrate) navigator.vibrate(kind === 2 ? 22 : kind === 1 ? 14 : 9); } catch (e) { } }

const S = {
  ctx: makeCtx(), mode: 'COMP', shift: false, alpha: false, hyp: false, pend: null,
  main: { tok: [], cur: 0 }, res: null, showDec: false, dms: false, err: null,
  hist: [], hi: -1, screen: 'calc', ovr: false,
  menu: null, grid: null, prm: null, tbl: null, eqr: null,
  stat: { type: '1-VAR', rows: [[null, null, null]], vals: null, freqOn: false, ready: false },
  eqn: { type: 0, cells: null }, table: { f: [], tab: null, rows: null, start: 1, end: 5, step: 1 },
  base: 10, calcMode: null, tableG: false, statOn: false
};
const DISP = { '×': '×', '÷': '÷', '-': '−', 'D10': '10', 'nPr': 'P', 'nCr': 'C', '∠': '∠', 'asin(': 'sin⁻¹(', 'acos(': 'cos⁻¹(', 'atan(': 'tan⁻¹(', 'asinh(': 'sinh⁻¹(', 'acosh(': 'cosh⁻¹(', 'atanh(': 'tanh⁻¹(', 'Abs(': 'Abs(', 'ʳ': 'ʳ', 'ᵍ': 'ᵍ', '▶r': '▶r', '▶g': '▶g', '▶°': '▶°', 'Qd': 'Q(', 'S.xhat(': 'x̂(', 'S.yhat(': 'ŷ(', 'Dot': ' Dot ', 'and': ' and ', 'or': ' or ', 'xor': ' xor ', 'xnor': ' xnor ', '=': '=', 'Not(': 'Not(', 'Neg(': 'Neg(', 'Ran#': 'Ran#', 'S.n': 'n', 'S.sumx': 'Σx', 'S.sumx2': 'Σx²', 'S.sumx3': 'Σx³', 'S.sumx4': 'Σx⁴', 'S.xbar': 'x̄', 'S.sigx': 'σx', 'S.sx': 'sx', 'S.minx': 'minX', 'S.maxx': 'maxX', 'S.sumy': 'Σy', 'S.sumy2': 'Σy²', 'S.sumxy': 'Σxy', 'S.sumx2y': 'Σx²y', 'S.ybar': 'ȳ', 'S.sigy': 'σy', 'S.sy': 'sy', 'S.miny': 'minY', 'S.maxy': 'maxY', 'S.A': 'A', 'S.B': 'B', 'S.C': 'C', 'S.r': 'r', 'S.med': 'Med', 'S.Q1': 'Q₁', 'S.Q3': 'Q₃' };
const CLOSE = { 'F[': ['F|', 'F]'], 'M[': ['M|', 'M|', 'M]'], 'R[': ['R]'], 'C[': ['C]'], 'N[': ['N|', 'N]'], '^[': ['^]'], 'A[': ['A]'], 'L[': ['L|', 'L]'], 'Σ[': ['Σ|', 'Σ|', 'Σ]'], '∫[': ['∫|', '∫|', '∫]'], 'd[': ['d|', 'd]'] };
const CURH = () => '<span class="cur' + (S.ovr ? ' ovr' : '') + '"></span>';

function renderTokens(tok, cur, showCur) {
  let i = 0; const L = tok.length; const showC = showCur !== false;
  function seq(ends) {
    let h = '', cnt = 0;
    for (;;) {
      if (showC && i === cur) h += CURH();
      if (i >= L) break;
      const t = tok[i];
      if (ends && ends.includes(t)) break;
      if (!ends && /[|\]]$/.test(t) && t.length === 2 && '|]'.includes(t[1]) && CLOSE[t[0] + '[']) { i++; continue; }
      const ti = i; i++; h += (STRUCT_START.has(t) || t === '^[') ? one(t) : '<span class="tk" data-ti="' + ti + '">' + one(t) + '</span>'; cnt++;
    }
    return cnt === 0 ? h + '<span class="box" data-ti="' + i + '" data-box="1"></span>' : h;
  }
  function sub(end) { const h = seq([end]); if (i < L && tok[i] === end) i++; return h; }
  function one(t) {
    switch (t) {
      case 'F[': { const n = sub('F|'); const d = sub('F]'); return '<span class="fr"><span class="n">' + n + '</span><span class="d">' + d + '</span></span>'; }
      case 'M[': { const w = sub('M|'); const n = sub('M|'); const d = sub('M]'); return '<span class="mixed">' + w + '<span class="fr"><span class="n">' + n + '</span><span class="d">' + d + '</span></span></span>'; }
      case 'R[': { const c = sub('R]'); return '<span class="sq">'+RADSVG+'<span class="rt">' + c + '</span></span>'; }
      case 'C[': { const c = sub('C]'); return '<span class="nroot"><span class="idx">3</span><span class="sq">'+RADSVG+'<span class="rt">' + c + '</span></span></span>'; }
      case 'N[': { const k = sub('N|'); const c = sub('N]'); return '<span class="nroot"><span class="idx">' + k + '</span><span class="sq">'+RADSVG+'<span class="rt">' + c + '</span></span></span>'; }
      case '^[': { const c = sub('^]'); return '<span class="sup">' + c + '</span>'; }
      case 'A[': { const c = sub('A]'); return '<span class="abs">' + c + '</span>'; }
      case 'L[': { const b = sub('L|'); const a = sub('L]'); return 'log<span class="sup" style="top:.35em">' + b + '</span>(' + a + ')'; }
      case 'Σ[': { const s = sub('Σ|'); const e = sub('Σ|'); const f = sub('Σ]'); return '<span class="sigw"><span class="sig"><span class="u">' + e + '</span><span class="s">Σ</span><span class="l">X=' + s + '</span></span>(' + f + ')</span>'; }
      case '∫[': { const f = sub('∫|'); const lo = sub('∫|'); const hi = sub('∫]'); return '<span class="inte"><span class="sig"><span class="u">' + hi + '</span><span class="s is">∫</span><span class="l">' + lo + '</span></span>' + f + 'dx</span>'; }
      case 'd[': { const f = sub('d|'); const p = sub('d]'); return '<span class="dd"><span class="df"><span class="n">d</span><span class="d">dx</span></span>(' + f + ')<span style="font-size:.7em">|x=</span>' + p + '</span>'; }
    }
    if (/^K\d+$/.test(t)) return esc(CONSTS[Number(t.slice(1)) - 1][0]);
    if (/^Conv\d+$/.test(t)) return 'Conv(' + String(t.slice(4)).padStart(2, '0') + ')';
    if (/^(Mat|Vct)[ABC]$/.test(t) || t === 'MatAns' || t === 'VctAns') return '<span style="font-size:.82em">' + t + '</span>';
    return esc(DISP[t] !== undefined ? DISP[t] : t);
  }
  const html = seq(null);
  let h2 = html; // tokens left over (unmatched closers) are skipped
  return L === 0 ? h2.replace(/<span class="box"[^>]*><\/span>/, '') : h2;
}
const RADSVG = '<svg class="rad" viewBox="0 0 10 20" preserveAspectRatio="none"><path d="M0.6 12.5 L2.6 10.8 L5.6 18.6 L9.6 1 L10 1" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="miter" vector-effect="non-scaling-stroke"/></svg>';
function engNode(x, shift) {
  if (x === 0) return T('0');
  const neg = x < 0; const a = Math.abs(x); let e = Math.floor(Math.log10(a)); e = e - (((e % 3) + 3) % 3) + shift;
  let m = (a / Math.pow(10, e)).toPrecision(10); if (m.includes('e')) m = String(+m); else m = m.replace(/\.?0+$/, '');
  return ROW(neg ? T('−') : [], T(m), T('×10'), { k: 'sup', c: [T(String(e).replace('-', '−'))] });
}
function renderNode(n) {
  switch (n.k) {
    case 'txt': return esc(n.s);
    case 'row': return n.c.map(renderNode).join('');
    case 'frac': return '<span class="fr"><span class="n">' + renderNode(n.n) + '</span><span class="d">' + renderNode(n.d) + '</span></span>';
    case 'mixed': return '<span class="mixed">' + renderNode(n.w) + '<span class="fr"><span class="n">' + renderNode(n.n) + '</span><span class="d">' + renderNode(n.d) + '</span></span></span>';
    case 'sqrt': return '<span class="sq">'+RADSVG+'<span class="rt">' + n.c.map(renderNode).join('') + '</span></span>';
    case 'sup': return '<span class="sup">' + n.c.map(renderNode).join('') + '</span>';
    case 'mat': return '<span class="mx"><span class="br"></span><table>' + n.rows.map(r => '<tr>' + r.map(c => '<td>' + renderNode(c) + '</td>').join('') + '</tr>').join('') + '</table><span class="br r"></span></span>';
    case 'vec': return '<span class="mx"><span class="br"></span><table><tr>' + n.c.map(c => '<td>' + renderNode(c) + '</td>').join('') + '</tr></table><span class="br r"></span></span>';
    case 'lines': return n.c.map(c => '<div style="text-align:right">' + renderNode(c) + '</div>').join('');
  }
  return '';
}
function fmtVal(v, dec) {
  let st = syncSt(S.ctx);
  if (S.cxForce && v === S.res) st = Object.assign({}, st, { disp: S.cxForce });
  if (v === S.res && S.engShift !== null && S.engShift !== undefined && v instanceof N) return engNode(Number(v.f), S.engShift);
  if (S.ctx.mode === 'BASE' && v instanceof N) return baseFmtNode(v, S.base);
  return valNode(v, st, !!dec);
}

// ----- 에디터 -----
function ED() {
  if (S.screen === 'prompt' && S.prm) return S.prm;
  if (S.screen === 'grid' && S.grid) { const g = S.grid; return g.cells[g.r][g.c]; }
  return S.main;
}
function resetMain() { S.main.tok = []; S.main.cur = 0; }
function ins(tokens, off) {
  const E = ED(); if (E.fresh) { E.tok.length = 0; E.cur = 0; E.fresh = false; }
  if (S.ovr && tokens.length === 1 && E.cur < E.tok.length && !CLOSE[E.tok[E.cur]] && !/[|\]]$/.test(E.tok[E.cur] || '  ')) E.tok.splice(E.cur, 1);
  E.tok.splice(E.cur, 0, ...tokens); E.cur += (off === undefined ? tokens.length : off);
}
function prepForInput(isOp) { // 계산 결과 뒤 입력 처리
  if (S.screen !== 'calc') return;
  if (S.res !== null || S.err) {
    if (S.err) { S.err = null; }
    if (isOp) { S.main.tok = ['Ans']; S.main.cur = 1; } else resetMain();
    S.res = null; S.showDec = false; S.dms = false; S.hi = -1; S.calcMode = null;
  }
}
function moveCur(d) {
  const E = ED(); let c = E.cur + d; if (c < 0) c = 0; if (c > E.tok.length) c = E.tok.length; E.cur = c;
}
function vertMove(dir) { // dir: +1 아래, -1 위. 분수/지수/n제곱근 안에서 상하 이동
  const E = ED(); const tok = E.tok; const st = [];
  for (let i = 0; i < E.cur; i++) {
    const t = tok[i];
    if (CLOSE[t]) st.push({ op: t, start: i, seps: [] });
    else if (t.length === 2 && t[1] === '|' && st.length && st[st.length - 1].op[0] === t[0]) st[st.length - 1].seps.push(i);
    else if (t.length === 2 && t[1] === ']' && st.length && st[st.length - 1].op[0] === t[0]) st.pop();
  }
  for (let k = st.length - 1; k >= 0; k--) {
    const f = st[k], slot = f.seps.length;
    if ((f.op === 'F[' || f.op === 'N[')) {
      if (dir > 0 && slot === 0) return setCur(slotEnd(tok, sepAfter(tok, f)));
      if (dir < 0 && slot === 1) return setCur(slotEnd(tok, f.start + 1));
    }
  }
  if (dir < 0 && tok[E.cur] === '^[') return setCur(E.cur + 1);
  if (dir < 0 && E.cur > 0 && tok[E.cur] !== '^[' ) { /* 지수 바로 앞이 아닐 때는 이동 없음 */ }
  return false;
}
// 화면의 숫자를 터치하면 그 자리로 커서 이동
function tapCursor(ev) {
  if (S.screen !== 'calc' && S.screen !== 'prompt') return false;
  if (S.screen === 'calc' && (S.err || S.calcMode === 'calcprompt' || S.solveInfo)) return false;
  const sc = $('#screen'); const box = sc.querySelector('.in'); if (!box) return false;
  const els = box.querySelectorAll('[data-ti]'); if (!els.length) return false;
  const x = ev.clientX, y = ev.clientY; let best = null, bd = Infinity, ba = Infinity;
  els.forEach(el => { const r = el.getBoundingClientRect(); if (!r.width && !r.height) return;
    const dx = Math.max(0, r.left - x, x - r.right), dy = Math.max(0, r.top - y, y - r.bottom); const d = Math.hypot(dx, dy * 1.5), a = r.width * r.height;
    if (d < bd - 0.5 || (Math.abs(d - bd) <= 0.5 && a < ba)) { bd = d; ba = a; best = { el, r }; } });
  if (!best) return false;
  const ti = Number(best.el.dataset.ti); const cur = best.el.dataset.box ? ti : (x > best.r.left + best.r.width / 2 ? ti + 1 : ti);
  if (S.screen === 'calc' && S.res !== null) { S.res = null; S.solveInfo = null; }
  const E = ED(); E.fresh = false; E.cur = Math.max(0, Math.min(E.tok.length, cur)); return true;
}
function slotEnd(tok, j) { // j 위치가 속한 칸의 끝(같은 깊이의 구분자/닫는 토큰 앞)
  let depth = 0;
  for (; j < tok.length; j++) { const t = tok[j]; if (CLOSE[t]) depth++; else if (t.length === 2 && (t[1] === '|' || t[1] === ']') && CLOSE[t[0] + '[']) { if (depth === 0) return j; if (t[1] === ']') depth--; } }
  return j;
}
function setCur(c) { const E = ED(); E.cur = c; return true; }
function sepAfter(tok, f) { // 구조 f 의 첫 구분자 다음 위치
  let depth = 0;
  for (let j = f.start + 1; j < tok.length; j++) { const t = tok[j]; if (CLOSE[t]) depth++; else if (t.length === 2 && t[1] === ']' && CLOSE[t[0] + '[']) { if (depth === 0) break; depth--; } else if (depth === 0 && t === f.op[0] + '|') return j + 1; }
  return f.start + 1;
}
function isOpener(t) { return !!CLOSE[t]; }
function matchEnd(tok, i) { // opener 위치 i -> 닫는 토큰 index
  let depth = 0;
  for (let j = i; j < tok.length; j++) { if (CLOSE[tok[j]]) depth++; else if (/^.[\]]$/.test(tok[j]) && tok[j].length === 2 && CLOSE[tok[j][0] + '[']) { depth--; if (depth === 0) return j; } }
  return -1;
}
function delTok() {
  const E = ED(); if (E.cur === 0) return;
  if (E.fresh) { E.tok.length = 0; E.cur = 0; E.fresh = false; return; }
  const t = E.tok[E.cur - 1];
  if (isOpener(t)) { const e = matchEnd(E.tok, E.cur - 1); const inner = e >= 0 ? E.tok.slice(E.cur, e).every(x => /^.[|\]]$/.test(x) && x.length === 2) : true; if (inner && e >= 0) { E.tok.splice(E.cur - 1, e - (E.cur - 1) + 1); E.cur--; } else E.cur--; return; }
  if (t.length === 2 && (t[1] === '|' || t[1] === ']') && CLOSE[t[0] + '[']) { E.cur--; return; }
  E.tok.splice(E.cur - 1, 1); E.cur--;
}
function takeNumberBefore() {
  const E = ED(); let j = E.cur; while (j > 0 && /^[0-9.]$/.test(E.tok[j - 1])) j--; const num = E.tok.slice(j, E.cur); E.tok.splice(j, E.cur - j); E.cur = j; return num;
}
function insStruct(open, slots) { // 구조 삽입: 열림, 구분자 개수
  const cl = CLOSE[open]; ins([open, ...cl], 1);
}
function ensureVisibleCursor() {
  const el = document.querySelector('.in'); if (!el) return; const cur = el.querySelector('.cur'); if (!cur) return;
  const r = el.getBoundingClientRect(), c = cur.getBoundingClientRect(); const scale = STAGE_SCALE || 1;
  if (c.right > r.right - 6) el.scrollLeft += (c.right - r.right + 30) / scale; else if (c.left < r.left + 6) el.scrollLeft -= (r.left - c.left + 30) / scale;
}
let STAGE_SCALE = 1;
// ===================== 6. 화면 / 메뉴 / 모드 =====================
const MODES = [['COMP', 'COMP'], ['CMPLX', 'CMPLX'], ['STAT', 'STAT'], ['BASE-N', 'BASE'], ['EQN', 'EQN'], ['MATRIX', 'MATRIX'], ['TABLE', 'TABLE'], ['VECTOR', 'VECTOR']];
function setStatus() {
  const c = S.ctx, st = c.st; const f = (id, on, txt) => '<span class="' + (on ? 'on' : '') + '">' + txt + '</span>';
  const memory = c.vars.M && !nIsZero(c.vars.M);
  const m = S.mode;
  $('#status').innerHTML = f('', S.shift, 'S') + f('', S.alpha, 'A') + f('', memory, 'M') + f('', S.pend === 'sto', 'STO') + f('', S.pend === 'rcl', 'RCL') + f('', m === 'STAT', 'STAT') + f('', m === 'CMPLX', 'CMPLX') + f('', m === 'MATRIX', 'MAT') + f('', m === 'VECTOR', 'VCT') + f('', m === 'BASE', 'BASE') + f('', true, c.angle === 'Deg' ? 'D' : c.angle === 'Rad' ? 'R' : 'G') + f('', st.fmt === 'Fix', 'FIX') + f('', st.fmt === 'Sci', 'SCI') + f('', true, 'Math') + f('', S.hyp, 'hyp') + f('', S.ovr, 'INS');
}
// ----- 메뉴 -----
function openMenu(o) { S.menu = Object.assign({ pages: [], page: 0, cont: false, sel: 0, list: false, title: '', hint: '' }, o); S.screen = 'menu'; }
function menuNumberOffset(m, p) { if (!m.cont) return 0; let n = 0; for (let i = 0; i < p; i++) n += m.pages[i].length; return n; }
function drawMenu() {
  const m = S.menu; const items = m.pages[m.page] || []; const off = menuNumberOffset(m, m.page);
  let h = '<div class="menu' + (m.cols === 2 ? ' m2' : '') + '">';
  if (m.title) h += '<div class="t">' + esc(m.title) + '</div>';
  if (m.cols === 2) h += '<div class="g">';
  h += items.map((it, i) => '<div class="i' + (m.list && i === m.sel ? ' sel' : '') + '">' + (m.list ? '' : (off + i + 1) + ':') + esc(typeof it.label === 'function' ? it.label() : it.label) + '</div>').join('');
  if (m.cols === 2) h += '</div>';
  if (m.pages.length > 1) h += '<div class="more">' + (m.page < m.pages.length - 1 ? '▼' : '') + (m.page > 0 ? '▲' : '') + '</div>';
  return h + '</div>';
}
function menuKey(k) { // 반환 true 면 처리됨
  const m = S.menu; if (!m) return false; const items = m.pages[m.page] || [];
  if (k === 'ac') { S.menu = null; S.screen = m.back || 'calc'; return true; }
  if (k === 'down') { if (m.list) { if (m.sel < items.length - 1) m.sel++; else if (m.page < m.pages.length - 1) { m.page++; m.sel = 0; } } else if (m.page < m.pages.length - 1) m.page++; return true; }
  if (k === 'up') { if (m.list) { if (m.sel > 0) m.sel--; else if (m.page > 0) { m.page--; m.sel = m.pages[m.page].length - 1; } } else if (m.page > 0) m.page--; return true; }
  if (k === 'eq' && m.list) { chooseItem(items[m.sel]); return true; }
  const d = /^n(\d)$/.exec(k); if (d && !m.list) { const off = menuNumberOffset(m, m.page); const it = items[Number(d[1]) - off - 1]; if (it) chooseItem(it); return true; }
  if (d && m.list) { m.num = (m.num || '') + d[1]; if (m.num.length >= 2 || Number(m.num) * 10 > m.pages.flat().length) { const idx = Number(m.num) - 1; m.num = ''; const all = m.pages.flat(); if (all[idx]) chooseItem(all[idx]); } return true; }
  return true;
}
function chooseItem(it) { const m = S.menu; S.menu = null; S.screen = m.back || 'calc'; if (it.act) it.act(); render(); }

// ----- 모드 / 설정 -----
function openModeMenu() {
  const a = MODES.map(([n, k]) => ({ label: n, act: () => setMode(k) }));
  openMenu({ title: '', pages: [a], cont: true, cols: 2 });
}
function setMode(k) {
  S.mode = k; S.ctx.mode = k === 'CMPLX' ? 'CMPLX' : k === 'BASE' ? 'BASE' : k; S.ctx.base = 10; S.base = 10; S.res = null; S.err = null; S.hyp = false; S.calcMode = null; resetMain(); S.screen = 'calc';
  if (k === 'STAT') openStatTypeMenu(true); else if (k === 'EQN') openEqnMenu(); else if (k === 'MATRIX') openMatSelect(); else if (k === 'VECTOR') openVecSelect(); else if (k === 'TABLE') startTable();
}
function openSetupMenu() {
  const st = S.ctx.st; const c = S.ctx;
  const setA = a => () => { c.angle = a; };
  const fixPrompt = kind => () => digitPrompt(kind === 'Fix' ? 'Fix 0~9?' : 'Sci 0~9?', v => { st.fmt = kind; st.n = Math.max(0, Math.min(9, v | 0)); });
  const p1 = [{ label: 'MthIO', act: () => { } }, { label: 'LineIO', act: () => { } }, { label: 'Deg', act: setA('Deg') }, { label: 'Rad', act: setA('Rad') }, { label: 'Gra', act: setA('Gra') }, { label: 'Fix', act: fixPrompt('Fix') }, { label: 'Sci', act: fixPrompt('Sci') }, { label: 'Norm', act: () => normPrompt() }];
  const p2 = [{ label: 'ab/c', act: () => { st.frac = 'ab/c'; } }, { label: 'd/c', act: () => { st.frac = 'd/c'; } }, { label: 'CMPLX', act: () => openMenu({ title: 'CMPLX', pages: [[{ label: 'a+bi', act: () => { st.disp = 'a+bi'; } }, { label: 'r∠θ', act: () => { st.disp = 'r∠θ'; } }]] }) }, { label: 'STAT', act: () => openMenu({ title: 'STAT', pages: [[{ label: 'ON', act: () => { S.stat.freqOn = true; S.stat.ready = false; } }, { label: 'OFF', act: () => { S.stat.freqOn = false; S.stat.ready = false; } }]] }) }, { label: 'Disp', act: () => openMenu({ title: 'Disp', pages: [[{ label: 'Dot', act: () => { st.dot = '.'; } }, { label: 'Comma', act: () => { st.dot = ','; } }]] }) }];
  openMenu({ title: 'SETUP', pages: [p1, p2] });
}
function normPrompt() { openMenu({ title: 'Norm', pages: [[{ label: 'Norm1', act: () => { S.ctx.st.fmt = 'Norm1'; } }, { label: 'Norm2', act: () => { S.ctx.st.fmt = 'Norm2'; } }]] }); }
function digitPrompt(label, cb) { S.prm = { label, digit: true, tok: [], cur: 0, fresh: false, onEnter: tok => { const v = Number(tok.join('')); cb(v); S.prm = null; S.screen = 'calc'; } }; S.screen = 'prompt'; }

// ----- 프롬프트 (한 줄 입력) -----
function openPrompt(label, init, onEnter, back) {
  S.prm = { label, tok: init ? init.slice() : [], cur: init ? init.length : 0, fresh: !!init && init.length > 0, onEnter, back: back || 'calc' }; S.screen = 'prompt';
}
function promptEnter() {
  const p = S.prm; if (!p) return; const c = S.ctx;
  try { p.onEnter(p.tok.slice()); } catch (e) { showErr(e); }
}
function showErr(e) {
  S.err = (e instanceof CalcErr) ? e.kind : 'Math ERROR'; if (!(e instanceof CalcErr)) console.error(e); S.res = null; S.screen = 'calc'; S.prm = null; S.grid = null; S.menu = null; S.calcMode = null;
}
function numVal(tok) { const v = evalTokens(tok, S.ctx); if (!(v instanceof N)) throw MathErr(); return v; }

// ----- 격자 (행렬/벡터/통계/방정식) -----
function newGrid(o) {
  const g = Object.assign({ rows: 1, cols: 1, r: 0, c: 0, vals: null, cells: null, heads: null, cmplx: false, onDone: null, onEnter: null, grow: false, title: '' }, o);
  g.cells = Array.from({ length: g.rows }, () => Array.from({ length: g.cols }, () => ({ tok: [], cur: 0, fresh: true })));
  if (!g.vals) g.vals = Array.from({ length: g.rows }, () => Array.from({ length: g.cols }, () => null));
  else g.vals.forEach((row, r) => row.forEach((v, c) => { if (v !== null && v !== undefined) { g.cells[r][c].tok = valToTok(v); g.cells[r][c].cur = g.cells[r][c].tok.length; } }));
  S.grid = g; S.screen = 'grid'; return g;
}
function valToTok(v) { const t = toText(valNode(v, S.ctx.st, true)); return t.replace(/−/g, '-').split(''); }
function gridCommit(g) {
  const cell = g.cells[g.r][g.c]; if (!cell.tok.length) { if (cell.fresh && g.vals[g.r][g.c] !== null) return true; if (g.vals[g.r][g.c] === null) return true; }
  if (cell.fresh && cell.tok.length) return true;
  if (!cell.tok.length) { return true; }
  const v = numVal(cell.tok); g.vals[g.r][g.c] = v; cell.fresh = true; return true;
}
function gridMove(dr, dc, wrap) {
  const g = S.grid; try { gridCommit(g); } catch (e) { showErr(e); return; }
  let r = g.r + dr, c = g.c + dc;
  if (wrap) { if (c >= g.cols) { c = 0; r++; } if (c < 0) { c = g.cols - 1; r--; } }
  if (g.grow && r >= g.rows) { g.rows++; g.cells.push(Array.from({ length: g.cols }, () => ({ tok: [], cur: 0, fresh: true }))); g.vals.push(Array.from({ length: g.cols }, () => null)); }
  g.r = Math.max(0, Math.min(g.rows - 1, r)); g.c = Math.max(0, Math.min(g.cols - 1, c)); const cell = g.cells[g.r][g.c]; cell.fresh = true; cell.cur = cell.tok.length;
}
function drawGrid() {
  const g = S.grid; const st = S.ctx.st; const rowsShown = g.heads ? 4 : 5; let top = Math.max(0, Math.min(g.r - Math.floor(rowsShown / 2), g.rows - rowsShown)); if (top < 0) top = 0;
  let h = '<div class="pr" style="padding:2px 4px">' + (g.title ? '<div style="font-size:11px;font-weight:700">' + esc(g.title) + '</div>' : '') + '<table class="gr">';
  if (g.heads) h += '<tr>' + (g.rowHead ? '<th></th>' : '') + g.heads.map(x => '<th>' + esc(x) + '</th>').join('') + '</tr>';
  const colsShown = Math.min(g.cols, 4); let lc = Math.max(0, Math.min(g.c - 1, g.cols - colsShown));
  for (let r = top; r < Math.min(g.rows, top + rowsShown); r++) {
    h += '<tr>' + (g.rowHead ? '<th>' + esc(g.rowHead(r)) + '</th>' : '');
    for (let c = lc; c < lc + colsShown; c++) {
      const cell = g.cells[r][c]; const sel = r === g.r && c === g.c; let inner = '';
      if (sel) inner = cell.fresh && g.vals[r][c] !== null ? renderNode(fmtVal(g.vals[r][c], false)) : renderTokens(cell.tok, cell.cur, true);
      else inner = g.vals[r][c] !== null ? renderNode(fmtVal(g.vals[r][c], false)) : '';
      h += '<td class="' + (sel ? 'sel' : '') + '">' + (inner || '&nbsp;') + '</td>';
    }
    h += '</tr>';
  }
  return h + '</table></div>';
}

// ----- MATRIX / VECTOR -----
function openMatSelect() { openMenu({ title: 'Matrix?', pages: [['A', 'B', 'C'].map(n => ({ label: 'Mat' + n, act: () => matDimPrompt(n) }))], back: 'calc' }); }
function openVecSelect() { openMenu({ title: 'Vector?', pages: [['A', 'B', 'C'].map(n => ({ label: 'Vct' + n, act: () => vecDimPrompt(n) }))], back: 'calc' }); }
function matDimPrompt(n) {
  const dims = [[3, 3], [3, 2], [3, 1], [2, 3], [2, 2], [2, 1], [1, 3], [1, 2], [1, 1]];
  openMenu({ title: 'Mat' + n + '(m×n)  행×열', pages: [dims.map(([m, c]) => ({ label: m + '×' + c, act: () => matEditor(n, m, c) }))], cols: 2, back: 'calc' });
}
function matEditor(n, m, nn) {
  const old = S.ctx.mats[n]; const vals = Array.from({ length: m }, (_, r) => Array.from({ length: nn }, (_, c) => (old && old.r > r && old.c > c ? old.a[r][c] : null)));
  const g = newGrid({ rows: m, cols: nn, vals, title: 'Mat' + n + '  ' + m + '×' + nn + '   (입력 후 = · 끝나면 AC)', rowHead: r => String(r + 1), heads: Array.from({ length: nn }, (_, c) => String(c + 1)) });
  g.onEnter = () => { gridCommit(g); if (!(g.r === g.rows - 1 && g.c === g.cols - 1)) gridMove(0, 1, true); };
  g.onDone = () => { const a = g.vals.map(r => r.map(v => v || N0)); S.ctx.mats[n] = new Mat(a); };
  g.onDone && (S.ctx.mats[n] = S.ctx.mats[n] || new Mat(vals.map(r => r.map(v => v || N0))));
}
function vecDimPrompt(n) {
  openMenu({ title: 'Vct' + n + '(m)  성분 개수', pages: [[{ label: '3  (x, y, z)', act: () => vecEditor(n, 3) }, { label: '2  (x, y)', act: () => vecEditor(n, 2) }]], back: 'calc' });
}
function vecEditor(n, m) {
  const old = S.ctx.vcts[n]; const vals = [Array.from({ length: m }, (_, c) => (old && old.n > c ? old.a[c] : null))];
  const g = newGrid({ rows: 1, cols: m, vals, title: 'Vct' + n + '  ' + m + '성분   (입력 후 = · 끝나면 AC)', heads: ['x', 'y', 'z'].slice(0, m) });
  g.onEnter = () => { gridCommit(g); if (g.c < g.cols - 1) gridMove(0, 1, false); };
  g.onDone = () => { S.ctx.vcts[n] = new Vec(g.vals[0].map(v => v || N0)); };
  S.ctx.vcts[n] = S.ctx.vcts[n] && S.ctx.vcts[n].n === m ? S.ctx.vcts[n] : new Vec(vals[0].map(v => v || N0));
}
function openMatMenu() {
  const nm = n => ({ label: 'Mat' + n, act: () => ins(['Mat' + n]) });
  const p1 = [{ label: 'Dim', act: () => openMenu({ title: 'Dim', pages: [[{ label: 'MatA', act: () => matDimPrompt('A'), }, { label: 'MatB', act: () => matDimPrompt('B') }, { label: 'MatC', act: () => matDimPrompt('C') }]] }) }, { label: 'Data', act: () => openMatSelect() }, nm('A'), nm('B'), nm('C'), { label: 'MatAns', act: () => ins(['MatAns']) }, { label: 'det(', act: () => ins(['det(']) }, { label: 'Trn(', act: () => ins(['Trn(']) }];
  openMenu({ title: 'MATRIX', pages: [p1, [{ label: 'Ide(', act: () => ins(['Ide(']) }]] });
}
function openVecMenu() {
  const nm = n => ({ label: 'Vct' + n, act: () => ins(['Vct' + n]) });
  const p1 = [{ label: 'Dim', act: () => openVecSelect() }, { label: 'Data', act: () => openVecSelect() }, nm('A'), nm('B'), nm('C'), { label: 'VctAns', act: () => ins(['VctAns']) }, { label: 'Dot', act: () => ins(['Dot']) }, { label: 'Angle(', act: () => ins(['Angle(']) }];
  openMenu({ title: 'VECTOR', pages: [p1, [{ label: 'UnitV(', act: () => ins(['UnitV(']) }]] });
}

// ----- STAT -----
const STAT_TYPES = [['1-VAR', '1-VAR'], ['A+BX', 'Lin'], ['_+CX²', 'Quad'], ['In X', 'Log'], ['e^X', 'e^'], ['A·B^X', 'ab^'], ['A·X^B', 'Pow'], ['1/X', 'Inv']];
function openStatTypeMenu(thenEdit) {
  const a = STAT_TYPES.map(([n, k], i) => ({ label: n, act: () => { S.stat.type = k; S.stat.rows = [[null, null, null]]; S.stat.ready = false; statEditor(); } }));
  openMenu({ title: 'Select Type', pages: [a.slice(0, 4), a.slice(4)], cont: true, back: 'calc' });
}
function statEditor() {
  const s = S.stat; const two = s.type !== '1-VAR'; const ncol = (two ? 2 : 1) + (s.freqOn ? 1 : 0);
  const heads = ['X'].concat(two ? ['Y'] : []).concat(s.freqOn ? ['FREQ'] : []);
  const rows = Math.max(1, s.rows.length); const vals = s.rows.map(r => { const out = [r[0]]; if (two) out.push(r[1]); if (s.freqOn) out.push(r[2]); return out; });
  if (!vals.length) vals.push(new Array(ncol).fill(null));
  const g = newGrid({ rows, cols: ncol, vals, heads, grow: true, rowHead: r => String(r + 1) });
  g.onEnter = () => { gridCommit(g); gridMove(1, 0, false); };   // 실제 계산기처럼 같은 열에서 아래로
  g.onDone = () => { s.rows = g.vals.map(r => { const o = [r[0], null, null]; let k = 1; if (two) o[1] = r[k++]; if (s.freqOn) o[2] = r[k++]; return o; }).filter(r => r[0] !== null); if (!s.rows.length) s.rows = [[null, null, null]]; statCalcAll(); };
  g.delRow = () => { if (g.rows > 1) { g.cells.splice(g.r, 1); g.vals.splice(g.r, 1); g.rows--; if (g.r >= g.rows) g.r = g.rows - 1; } };
}
function statCalcAll() {
  const s = S.stat; const two = s.type !== '1-VAR'; const data = s.rows.filter(r => r[0] !== null).map(r => [r[0].f, two ? (r[1] ? r[1].f : 0) : (s.freqOn ? (r[2] ? r[2].f : 1) : 1), s.freqOn ? (r[2] ? r[2].f : 1) : 1]);
  const ctx = S.ctx; ctx.stat = null; ctx.statReg = null; s.ready = false;
  if (!data.length) return;
  let d2; if (two) d2 = data.map(r => [r[0], r[1], r[2]]); else d2 = data.map(r => [r[0], r[2]]);
  try {
    const st = statCompute(d2, two, s.freqOn); const o = { n: st.n, sumx: st.sumx, sumx2: st.sumx2, sumx3: st.sumx3, sumx4: st.sumx4, xbar: st.mean, sigx: st.sigX, sx: st.sX, minx: st.minX, maxx: st.maxX, med: st.med, Q1: st.Q1, Q3: st.Q3 };
    if (two) { Object.assign(o, { sumy: st.sumy, sumy2: st.sumy2, sumxy: st.sumxy, sumx2y: st.sumx2y, ybar: st.meanY, sigy: st.sigY, sy: st.sY, miny: st.minY, maxy: st.maxY }); try { const R = regress(s.type, st); ctx.statReg = R; Object.assign(o, { A: R.A, B: R.B, C: R.C, r: R.r }); } catch (e) { } }
    ctx.stat = o; s.ready = true;
  } catch (e) { }
}
function openStatMenu() {
  if (S.mode !== 'STAT') { showErr(new CalcErr('Syntax ERROR')); return; }
  const s = S.stat; const two = s.type !== '1-VAR'; const I = (k, l) => ({ label: l, act: () => ins(['S.' + k]) });
  const sum = [I('sumx2', 'Σx²'), I('sumx', 'Σx'), I('n', 'n')].concat(two ? [I('sumy2', 'Σy²'), I('sumy', 'Σy'), I('sumxy', 'Σxy'), I('sumx3', 'Σx³'), I('sumx2y', 'Σx²y'), I('sumx4', 'Σx⁴')] : [I('sumx3', 'Σx³'), I('sumx4', 'Σx⁴')]);
  const vr = [I('n', 'n'), I('xbar', 'x̄'), I('sigx', 'σx'), I('sx', 'sx')].concat(two ? [I('ybar', 'ȳ'), I('sigy', 'σy'), I('sy', 'sy')] : []);
  const mm = [I('minx', 'minX'), I('maxx', 'maxX')].concat(two ? [I('miny', 'minY'), I('maxy', 'maxY')] : [I('Q1', 'Q₁'), I('med', 'Med'), I('Q3', 'Q₃')]);
  const rg = [I('A', 'A'), I('B', 'B'), I('C', 'C'), I('r', 'r'), { label: 'x̂', act: () => ins(['S.xhat(']) }, { label: 'ŷ', act: () => ins(['S.yhat(']) }];
  const m = [{ label: 'Type', act: () => openStatTypeMenu() }, { label: 'Data', act: () => statEditor() }, { label: 'Sum', act: () => openMenu({ title: 'Sum', pages: [sum], back: 'calc' }) }, { label: 'Var', act: () => openMenu({ title: 'Var', pages: [vr], back: 'calc' }) }, { label: 'Min/Max', act: () => openMenu({ title: 'Min/Max', pages: [mm], back: 'calc' }) }];
  if (two) m.push({ label: 'Reg', act: () => openMenu({ title: 'Reg', pages: [rg], back: 'calc' }) });
  openMenu({ title: 'STAT', pages: [m] });
}

// ----- EQN -----
const EQN_TYPES = [['anX+bnY=cn', 2], ['anX+bnY+cnZ=dn', 3], ['aX²+bX+c=0', 'q2'], ['aX³+bX²+cX+d=0', 'q3'], ['aX⁴+…=0', 'q4']];
function openEqnMenu() {
  const a = EQN_TYPES.map(([n, k]) => ({ label: n, act: () => eqnEditor(k) }));
  openMenu({ title: 'EQN', pages: [a.slice(0, 4), a.slice(4)], back: 'calc' });
}
function eqnEditor(k) {
  S.eqn.type = k; const rows = typeof k === 'number' ? k : 1; const cols = typeof k === 'number' ? k + 1 : (k === 'q2' ? 3 : k === 'q3' ? 4 : 5);
  const heads = typeof k === 'number' ? (k === 2 ? ['a', 'b', 'c'] : ['a', 'b', 'c', 'd']) : ['a', 'b', 'c', 'd', 'e'].slice(0, cols);
  const keep = S.eqn.cells && S.eqn.k === k ? S.eqn.cells : null;
  const g = newGrid({ rows, cols, heads, vals: keep, rowHead: typeof k === 'number' ? (r => 'abc'[r] + 'n'.slice(0, 0) + String(r + 1)) : null, title: '' }); S.eqn.k = k;
  g.onEnter = () => { gridCommit(g); if (g.c < g.cols - 1) gridMove(0, 1, false); else if (g.r < g.rows - 1) gridMove(1, -(g.cols - 1), false); else { eqnSolveNow(g); } };
  g.onDone = () => { S.eqn.cells = g.vals.map(r => r.slice()); };
}
function eqnSolveNow(g) {
  const k = S.eqn.k; const v = g.vals.map(r => r.map(x => x || N0)); S.eqn.cells = g.vals.map(r => r.slice()); const cm = S.mode; let sol = [];
  if (k === 2 || k === 3) { const x = eqnSimul(v, k); sol = x.map((val, i) => ['X', 'Y', 'Z'][i] + '=' ).map((l, i) => [l, x[i]]); }
  else { const co = v[0]; let roots; if (k === 'q2') roots = eqnQuad(co[0], co[1], co[2], true).roots; else if (k === 'q3') roots = eqnCubic(co[0], co[1], co[2], co[3]); else roots = eqnQuartic(co); sol = roots.map((r, i) => ['X' + (k === 'q2' ? ['₁', '₂'][i] : ['₁', '₂', '₃', '₄'][i]) + '=', r]); }
  S.eqr = { sol, i: 0, dec: false }; S.screen = 'eqr'; S.grid = null;
}
function drawEqr() {
  const e = S.eqr; const shown = e.sol.slice(e.i, e.i + 2); let h = '<div class="pr">';
  h += shown.map(([l, v]) => '<div style="margin-bottom:3px;font-size:19px">' + esc(l) + ' ' + renderNode(fmtVal(v, e.dec)) + '</div>').join('');
  return h + '<div class="more" style="position:absolute;right:5px;bottom:2px;font-size:11px">' + (e.i + 2 < e.sol.length ? '▼' : '') + (e.i > 0 ? '▲' : '') + '</div></div>';
}

// ----- TABLE -----
function startTable() { S.table.tab = null; openPrompt('f(X)=', S.table.f, ft => { S.table.f = ft; if (S.tableG) openPrompt('g(X)=', S.table.g || [], gt => { S.table.g = gt; tableRange(); }); else tableRange(); }); S.prm.noClear = true; }
function tableRange() {
  openPrompt('Start?', [String(S.table.start)], a => { S.table.start = Number(numVal(a).f); openPrompt('End?', [String(S.table.end)], b => { S.table.end = Number(numVal(b).f); openPrompt('Step?', [String(S.table.step)], c => { S.table.step = Number(numVal(c).f); tableRun(); }); }); });
}
function tableRun() {
  const t = S.table; const rows = tableCalc(t.f, S.tableG ? t.g : null, S.ctx, nFloat(t.start), nFloat(t.end), nFloat(t.step)); t.rows = rows; t.i = 0; S.screen = 'table'; S.prm = null;
}
function drawTable() {
  const t = S.table; const rowsShown = 5; const top = Math.max(0, Math.min(t.i - 2, t.rows.length - rowsShown)); let h = '<div class="pr" style="padding:2px 4px"><table class="gr"><tr><th>X</th><th>f(X)</th>' + (S.tableG ? '<th>g(X)</th>' : '') + '</tr>';
  for (let r = top; r < Math.min(t.rows.length, top + rowsShown); r++) { const row = t.rows[r]; const cell = v => v === null || v === undefined ? 'ERROR' : renderNode(fmtVal(v, true)); h += '<tr' + (r === t.i ? ' style="background:rgba(0,0,0,.12)"' : '') + '><td>' + cell(row.x) + '</td><td>' + cell(row.f) + '</td>' + (S.tableG ? '<td>' + cell(row.g) + '</td>' : '') + '</tr>'; }
  return h + '</table></div>';
}

// ----- 화면 그리기 -----
function render() {
  setStatus(); const sc = $('#screen'); let h = '';
  const st = S.ctx.st;
  switch (S.screen) {
    case 'menu': h = drawMenu(); break;
    case 'grid': h = drawGrid(); break;
    case 'eqr': h = drawEqr(); break;
    case 'table': h = drawTable(); break;
    case 'prompt': { const p = S.prm; h = '<div class="pr"><div style="font-size:13px;font-weight:700;margin-bottom:6px">' + esc(p.label) + '</div><div class="in" style="position:static;height:auto;font-size:22px;border-top:1px dotted rgba(0,0,0,.3);padding-top:4px"><span class="inner">' + (p.fresh && p.tok.length ? renderTokens(p.tok, p.cur, false) : renderTokens(p.tok, p.cur, true)) + '</span></div></div>'; break; }
    default: {
      if (S.err) { h = '<div class="err"><div class="m">' + esc(S.err) + '</div><small>[AC] :Cancel<br>[◀][▶]:Goto</small></div>'; break; }
      if (S.calcMode === 'calcprompt') { h = '<div class="pr"><div style="font-size:13px;font-weight:700">' + esc(S.prm.label) + '</div>'; }
      const exprHtml = '<div class="in' + (S.res === null ? ' solo' : '') + '"><span class="inner">' + renderTokens(S.main.tok, S.main.cur, S.res === null) + '</span></div>';
      let outHtml = '';
      if (S.res !== null) {
        let node; try { if (S.dms && S.res instanceof N) node = T(dmsString(S.res.f)); else node = fmtVal(S.res, S.showDec); } catch (e) { node = T('Math ERROR'); }
        outHtml = '<div class="out">' + renderNode(node) + '</div>' + (S.stdHint ? '<div class="std">' + esc(S.stdHint) + '</div>' : '');
        if (S.solveInfo) outHtml = '<div class="out" style="font-size:16px">' + S.solveInfo + '</div>';
      }
      let hint = '';
      if (S.mode === 'BASE' && S.res === null) hint = '<div class="hint">x²=DEC  ^=HEX  log=BIN  ln=OCT   now: ' + ({ 10: 'DEC', 16: 'HEX', 2: 'BIN', 8: 'OCT' })[S.base] + '</div>';
      if (S.res === null && S.main.tok.length === 0 && S.mode === 'STAT' && !S.stat.ready) hint = '<div class="hint">SHIFT 1 → STAT menu</div>';
      h = exprHtml + outHtml + hint;
    }
  }
  sc.innerHTML = h;
  const vk = S.screen + '|' + (S.menu ? S.menu.title + S.menu.page : '') + '|' + (S.err ? 'e' : '') + '|' + (S.prm ? S.prm.label : '');
  if (vk !== render.vk && sc.firstElementChild) sc.firstElementChild.classList.add('enter');
  if (S.res !== null && S.res !== render.res) { const o = sc.querySelector('.out'); if (o) o.classList.add('pop'); }
  render.vk = vk; render.res = S.res;
  fitScreen(sc);
  if (S.screen === 'calc') { const inn = sc.querySelector('.in'); if (inn) ensureVisibleCursor(); }
}

// 내용이 화면보다 크면 글자 크기를 줄여 잘리지 않게 한다
function fitScreen(sc) {
  const inn = sc.querySelector('.in'); const out = sc.querySelector('.out');
  if (inn && inn.style.position !== 'static') {
    const inner = inn.querySelector('.inner'); const wantW = S.res !== null; let fs = 20; inn.style.fontSize = fs + 'px';
    if (inner) while (fs > 11 && (inner.offsetHeight > inn.clientHeight || (wantW && inner.offsetWidth > inn.clientWidth))) { fs--; inn.style.fontSize = fs + 'px'; }
  }
  if (out) {
    const maxH = sc.clientHeight - (inn ? Math.min(inn.offsetHeight, inn.querySelector('.inner') ? inn.querySelector('.inner').offsetHeight + 6 : 70) : 0) - 4;
    let fs = parseFloat(out.style.fontSize) || 24; out.style.fontSize = fs + 'px';
    while (fs > 11 && (out.scrollWidth > out.clientWidth + 1 || out.offsetHeight > maxH)) { fs--; out.style.fontSize = fs + 'px'; }
  }
}
// ===================== 7. 키 정의 / 입력 처리 / 초기화 =====================
const VARKEY = { neg: 'A', dms: 'B', hyp: 'C', sin: 'D', cos: 'E', tan: 'F', rp: 'X', sd: 'Y', mp: 'M' };
const KEYS = [
  // [id, 라벨, class, shift 라벨, alpha 라벨]
  ['shift', 'SHIFT', 'sh'], ['alpha', 'ALPHA', 'al'], ['pad'], ['mode', 'MODE', 'dk', 'SETUP'], ['on', '⚡', 'dk', 'TOOLS'],
  ['calc', 'CALC', 'dk', 'SOLVE', '='], ['int', '∫<i style="font-size:.7em">▫</i>dx', 'dk', 'd/dx'], ['inv', 'x<sup>-1</sup>', 'dk', 'x!'], ['logab', 'log<sub style="font-size:.6em">▫</sub>▫', 'dk', 'Σ▫'],
  ['frac', '<span class="fr2">▫<i></i>▫</span>', 'dk', 'a b/c'], ['sqrt', '√▫', 'dk', '∛▫'], ['sq', 'x<sup>2</sup>', 'dk', 'x³'], ['pow', 'x<sup>▫</sup>', 'dk', '▫√▫'], ['log', 'log', 'dk', '10ˣ'], ['ln', 'ln', 'dk', 'eˣ', 'e'],
  ['neg', '(−)', 'dk', '∠', 'A'], ['dms', '° ′ ″', 'dk', '▶DMS', 'B'], ['hyp', 'hyp', 'dk', '', 'C'], ['sin', 'sin', 'dk', 'sin⁻¹', 'D'], ['cos', 'cos', 'dk', 'cos⁻¹', 'E'], ['tan', 'tan', 'dk', 'tan⁻¹', 'F'],
  ['sto', 'STO', 'dk', 'RCL'], ['eng', 'ENG', 'dk', 'i'], ['lp', '(', 'dk', 'Abs'], ['rp', ')', 'dk', ',', 'X'], ['sd', 'S⇔D', 'dk', 'ab/c⇔d/c', 'Y'], ['mp', 'M+', 'dk', 'M−', 'M']
];
const KEYS2 = [
  ['n7', '7', 'light', 'CONST'], ['n8', '8', 'light', 'CONV'], ['n9', '9', 'light', 'CLR'], ['del', 'DEL', 'ac', 'INS'], ['ac', 'AC', 'ac', ''],
  ['n4', '4', 'light', 'MATRIX'], ['n5', '5', 'light', 'VECTOR'], ['n6', '6', 'light', ''], ['mul', '×', 'op', 'nPr'], ['div', '÷', 'op', 'nCr'],
  ['n1', '1', 'light', 'STAT'], ['n2', '2', 'light', 'CMPLX'], ['n3', '3', 'light', 'BASE'], ['add', '+', 'op', 'Pol'], ['sub', '−', 'op', 'Rec'],
  ['n0', '0', 'light', 'Rnd'], ['dot', '.', 'light', 'Ran#', 'RanInt'], ['exp', '×10<sup>x</sup>', 'light', 'π', 'e'], ['ans', 'Ans', 'op', 'DRG▶'], ['eq', '=', 'eq', '%']
];
const OPKEYS = new Set(['inv', 'sq', 'pow', 'mul', 'div', 'add', 'sub', 'exp']);

function typeTok(tokens, isOp, off) { prepForInput(isOp); S.solveInfo = null; ins(tokens, off); }
function finishCalc(v) {
  S.stdHint = null; S.engShift = null; S.cxForce = null; S.res = v; S.showDec = false; S.dms = false; S.solveInfo = null; commitAns(S.ctx, v); S.hist.push({ tok: S.main.tok.slice(), val: v }); if (S.hist.length > 60) S.hist.shift(); S.hi = -1;
  if (S.ctx.mode === 'CMPLX' || true) { /* Pol/Rec 결과 변수 갱신은 엔진에서 */ }
}
function doEquals() {
  const tok = S.main.tok; if (!tok.length) return;
  if (S.res !== null) { // 재계산: Ans 뒤 연산 반복
    return;
  }
  let t = tok, force = null;
  if (t.length && (t[t.length - 1] === '▶r∠θ' || t[t.length - 1] === '▶a+bi')) { force = t[t.length - 1] === '▶r∠θ' ? 'r∠θ' : 'a+bi'; t = t.slice(0, -1); }
  try { finishCalc(evalTokens(t, S.ctx)); S.cxForce = force; if (tok.includes('°') && S.res instanceof N) S.dms = true; } catch (e) { showErr(e); }
}
function curValue() { // 현재 표시값 혹은 식의 값
  if (S.res !== null) return S.res; if (S.main.tok.length) { const v = evalTokens(S.main.tok, S.ctx); finishCalc(v); return v; } return S.ctx.ans;
}
function promptVars(vars, i, then, solveVar) {
  const v = vars[i]; const cur = S.ctx.vars[v];
  openPrompt((solveVar === v ? 'Solve for ' : '') + v + '?', cur ? valToTok(cur) : ['0'], tok => {
    S.ctx.vars[v] = evalTokens(tok, S.ctx); S.prm = null; S.screen = 'calc';
    if (i + 1 < vars.length) promptVars(vars, i + 1, then, solveVar); else then();
  });
}
function doCalc() {
  const tok = S.main.tok; if (!tok.length) return; if (tok.includes('=')) { showErr(new CalcErr('Syntax ERROR')); return; }
  const vars = usedVars(tok); S.res = null; S.err = null; if (!vars.length) { doEquals(); return; }
  S.calcMode = 'calc'; promptVars(vars, 0, () => { try { finishCalc(evalTokens(tok, S.ctx)); } catch (e) { showErr(e); } });
}
function doSolve() {
  const tok = S.main.tok; if (!tok.length) return; const vars = usedVars(tok); if (!vars.length) { showErr(new CalcErr('Syntax ERROR')); return; }
  const sv = vars.includes('X') ? 'X' : vars[0]; S.res = null; S.err = null;
  promptVars(vars, 0, () => {
    try {
      const guess = S.ctx.vars[sv] && S.ctx.vars[sv] instanceof N ? S.ctx.vars[sv].f : 0; const r = solveFor(tok, S.ctx, sv, guess);
      S.ctx.vars[sv] = r.x; const st = syncSt(S.ctx);
      S.solveInfo = '<div>' + sv + '= ' + renderNode(valNode(r.x, st, false)) + '</div><div style="font-size:13px">L−R= ' + renderNode(valNode(Math.abs(Number(r.lr.f)) < 1e-11 ? N0 : r.lr, st, false)) + '</div>';
      S.res = r.x; commitAns(S.ctx, r.x); S.showDec = false; S.calcMode = 'solve';
    } catch (e) { showErr(e); }
  }, sv);
}
function storeVar(v) {
  try { const val = curValue(); S.ctx.vars[v] = val; if (S.res === null) { S.res = val; } } catch (e) { showErr(e); }
}
function histNav(dir) {
  if (!S.hist.length) return; let i = S.hi;
  if (dir < 0) i = i === -1 ? S.hist.length - 1 : Math.max(0, i - 1); else { if (i === -1) return; i = i + 1; if (i >= S.hist.length) { S.hi = -1; resetMain(); S.res = null; return; } }
  S.hi = i; const e = S.hist[i]; S.main.tok = e.tok.slice(); S.main.cur = e.tok.length; S.res = e.val; S.showDec = false; S.solveInfo = null;
}
function setBase(b) { S.base = b; S.ctx.base = b; }
function lstMenu(title, items, pick) { openMenu({ title, pages: [items.map((l, i) => ({ label: l, act: () => pick(i + 1) }))], list: true, back: S.screen === 'menu' ? 'calc' : S.screen }); }
function openConst() { lstMenu('CONST', CONSTS.map((c, i) => String(i + 1).padStart(2, '0') + ' ' + c[0] + '  ' + Number(c[1]).toPrecision(5)), n => typeTok(['K' + n], false)); S.menu.pages = chunk(S.menu.pages[0], 6); }
function openConv() { lstMenu('CONV', CONVS.map((c, i) => String(i + 1).padStart(2, '0') + ' ' + c[0]), n => typeTok(['Conv' + n], true)); S.menu.pages = chunk(S.menu.pages[0], 6); }
function chunk(a, n) { const o = []; for (let i = 0; i < a.length; i += n) o.push(a.slice(i, i + n)); return o; }
function openDrg() { openMenu({ title: 'DRG▶', pages: [[{ label: '°', act: () => typeTok(['°'], true) }, { label: 'ʳ', act: () => typeTok(['ʳ'], true) }, { label: 'ᵍ', act: () => typeTok(['ᵍ'], true) }, { label: '▶r', act: () => typeTok(['▶r'], true) }, { label: '▶g', act: () => typeTok(['▶g'], true) }, { label: '▶°', act: () => typeTok(['▶°'], true) }]] }); }
function openClr() {
  const confirm = (t, fn) => () => openMenu({ title: t, pages: [[{ label: '[=] :Yes', act: fn }, { label: '[AC]:Cancel' }]], confirm: true });
  const rs = () => { S.ctx.st = { fmt: 'Norm1', n: 2, frac: 'ab/c', disp: 'a+bi', eng: false, dot: '.', angle: 'Deg' }; S.ctx.angle = 'Deg'; };
  const rm = () => { S.ctx.vars = {}; S.ctx.mats = {}; S.ctx.vcts = {}; S.ctx.ans = N0; S.ctx.preAns = N0; };
  const ra = () => { rs(); rm(); S.stat.rows = [[null, null, null]]; S.stat.ready = false; S.hist = []; S.table.f = []; S.eqn.cells = null; S.mode = 'COMP'; S.ctx.mode = 'COMP'; resetMain(); S.res = null; };
  openMenu({ title: 'CLR', pages: [[{ label: 'Setup', act: confirm('Reset Setup?', rs) }, { label: 'Memory', act: confirm('Clear Memory?', rm) }, { label: 'All', act: confirm('Reset All?', ra) }]] });
}

// ----- 키 처리 -----
function press(id) {
  if (id === 'shift') { S.shift = !S.shift; S.alpha = false; render(); return; }
  if (id === 'alpha') { S.alpha = !S.alpha; S.shift = false; render(); return; }
  const sh = S.shift, al = S.alpha; S.shift = false; S.alpha = false;
  try { dispatch(id, sh, al); } catch (e) { showErr(e); }
  render();
}
function dispatch(id, sh, al) {
  const scr = S.screen;
  if (id === 'replay') { S.menu = null; S.prm = null; S.screen = 'calc'; openFormulas(); return; }
  // 전역
  if (id === 'ac' && sh) { S.shift = false; return; } // 끄기는 상단바 ✕ 에서만
  if (scr === 'menu') { const m = S.menu; if (m && m.confirm && id === 'eq') { chooseItem(m.pages[0][0]); return; } const map = { up: 'up', down: 'down', left: 'up', right: 'down' }; menuKey(map[id] || id); return; }
  if (scr === 'table') { const t = S.table; if (id === 'up' && t.i > 0) t.i--; else if (id === 'down' && t.i < t.rows.length - 1) t.i++; else if (id === 'ac') { S.screen = 'calc'; startTable(); } return; }
  if (scr === 'eqr') { const e = S.eqr; if (id === 'up' && e.i > 0) e.i--; else if ((id === 'down' || id === 'eq') && e.i + 2 < e.sol.length) e.i++; else if (id === 'sd') e.dec = !e.dec; else if (id === 'ac') { S.eqr = null; eqnEditor(S.eqn.k); } return; }
  if (S.pend) { const v = VARKEY[id] || (id === 'exp' && al ? null : null); if (id === 'ac') { S.pend = null; return; } if (v || id === 'ans') { const p = S.pend; S.pend = null; if (p === 'sto') storeVar(v || 'M'); else typeTok([v || 'Ans'], false); return; } S.pend = null; }
  if (scr === 'prompt' && S.prm && S.prm.digit && /^n\d$/.test(id)) { S.prm.tok = [id.slice(1)]; promptEnter(); return; }
  if (scr === 'prompt') { const p = S.prm; if (id === 'eq') { promptEnter(); return; } if (id === 'ac') { S.prm = null; S.screen = p.back || 'calc'; return; } }
  if (scr === 'grid') {
    const g = S.grid;
    if (id === 'eq') { g.onEnter(); return; } if (id === 'ac') { try { gridCommit(g); } catch (e) { } g.onDone && g.onDone(); S.grid = null; S.screen = 'calc'; resetMain(); S.res = null; return; }
    const E = g.cells[g.r][g.c];
    if (id === 'left') { if (!E.fresh && E.cur > 0) E.cur--; else gridMove(0, -1, false); return; } if (id === 'right') { if (!E.fresh && E.cur < E.tok.length) E.cur++; else gridMove(0, 1, false); return; }
    if (id === 'up') { gridMove(-1, 0, false); return; } if (id === 'down') { gridMove(1, 0, false); return; }
    if (id === 'del') { if (!E.tok.length && g.delRow) g.delRow(); else delTok(); return; }
  }
  if (scr === 'calc') {
    if (id === 'ac') { S.err = null; S.res = null; S.solveInfo = null; S.calcMode = null; S.hi = -1; resetMain(); return; }
    if (id === 'left') { if (S.err) { S.err = null; S.main.cur = S.main.tok.length; return; } if (S.res !== null) { S.res = null; S.solveInfo = null; S.main.cur = S.main.tok.length; return; } moveCur(-1); return; }
    if (id === 'right') { if (S.err) { S.err = null; S.main.cur = 0; return; } if (S.res !== null) { S.res = null; S.solveInfo = null; S.main.cur = 0; return; } moveCur(1); return; }
    if (id === 'up') { if (S.res === null && !S.err && vertMove(-1)) return; if (S.res !== null || !S.main.tok.length || S.hi >= 0) histNav(-1); return; }
    if (id === 'down') { if (S.res === null && !S.err && vertMove(1)) return; if (S.hi >= 0) histNav(1); return; }
    if (S.err) { S.err = null; }
    if (id === 'del') { if (S.res !== null) { S.res = null; S.solveInfo = null; S.main.cur = S.main.tok.length; } if (sh) { S.ovr = !S.ovr; return; } delTok(); return; }
    if (id === 'del' && sh) { S.ovr = !S.ovr; return; }
  }
  if (id === 'del') { if (sh) { S.ovr = !S.ovr; return; } delTok(); return; }
  if (id === 'ac') { if (scr === 'prompt') { S.prm = null; S.screen = 'calc'; } return; }
  if (id === 'left') { moveCur(-1); return; } if (id === 'right') { moveCur(1); return; } if (id === 'up' || id === 'down') { vertMove(id === 'down' ? 1 : -1); return; }
  // 일반 키 (입력)
  const digit = /^n(\d)$/.exec(id);
  if (digit) { if (S.mode === 'STAT' && sh && '1'.includes(digit[1]) === false) { } return keyDigit(digit[1], sh, al); }
  keyOther(id, sh, al);
}
function keyDigit(d, sh, al) {
  if (sh) {
    switch (d) {
      case '7': return openConst(); case '8': return openConv(); case '9': return openClr();
      case '4': return openMatMenu(); case '5': return openVecMenu();
      case '1': if (S.mode === 'STAT') return openStatMenu(); return openStatOrMode('STAT');
      case '2': if (S.mode === 'CMPLX') return openCmplxMenu(); return setMode('CMPLX');
      case '3': if (S.mode === 'BASE') return openLogicMenu(); return setMode('BASE');
      case '0': return typeTok(['Rnd('], false);
    }
    return;
  }
  if (al) { return; }
  typeTok([d], false);
}
function openStatOrMode(m) { setMode(m); }
function openCmplxMenu() {
  openMenu({ title: 'CMPLX', pages: [[{ label: 'arg(', act: () => typeTok(['arg('], false) }, { label: 'Conjg(', act: () => typeTok(['Conjg('], false) },
    { label: '▶r∠θ', act: () => typeTok(['▶r∠θ'], true) }, { label: '▶a+bi', act: () => typeTok(['▶a+bi'], true) },
    { label: 'Re(', act: () => typeTok(['Re('], false) }, { label: 'Im(', act: () => typeTok(['Im('], false) }]], back: 'calc' });
}
function openLogicMenu() {
  openMenu({ title: 'LOGIC', pages: [[{ label: 'and', act: () => typeTok(['and'], true) }, { label: 'or', act: () => typeTok(['or'], true) }, { label: 'xor', act: () => typeTok(['xor'], true) },
    { label: 'xnor', act: () => typeTok(['xnor'], true) }, { label: 'Not(', act: () => typeTok(['Not('], false) }, { label: 'Neg(', act: () => typeTok(['Neg('], false) }]], back: 'calc' });
}
function keyOther(id, sh, al) {
  const base = S.mode === 'BASE';
  if (al && VARKEY[id]) { typeTok([VARKEY[id]], false); return; }
  switch (id) {
    case 'on': openTools(); return;
    case 'mode': return sh ? openSetupMenu() : openModeMenu();
    case 'calc': if (al) return typeTok(['='], true); return sh ? doSolve() : (S.res !== null && S.calcMode !== 'calc' && !S.main.tok.includes('=') ? doCalc() : doCalc());
    case 'int': return sh ? typeTok(['d[', 'd|', 'd]'], false, 1) : typeTok(['∫[', '∫|', '∫|', '∫]'], false, 1);
    case 'inv': return base && sh ? typeTok(['Not('], false) : sh ? typeTok(['!'], true) : typeTok(['^[', '-', '1', '^]'], true);
    case 'logab': return sh ? typeTok(['Σ[', 'Σ|', 'Σ|', 'Σ]'], false, 1) : typeTok(['L[', 'L|', 'L]'], false, 1);
    case 'frac': { prepForInput(false); if (sh) { ins(['M[', 'M|', 'M|', 'M]'], 1); return; } const num = takeNumberBefore(); ins(['F[', ...num, 'F|', 'F]'], 1 + num.length); const E = ED(); E.cur = E.cur + 1 + 0; /* 분모 칸 */ if (!num.length) E.cur = E.cur - 1; return; }
    case 'sqrt': return sh ? typeTok(['N[', '3', 'N|', 'N]'], false, 3) : typeTok(['R[', 'R]'], false, 1);
    case 'sq': if (base) { setBase(10); return; } return sh ? typeTok(['^[', '3', '^]'], true) : typeTok(['^[', '2', '^]'], true);
    case 'pow': if (base) { setBase(16); return; } return sh ? typeTok(['N[', 'N|', 'N]'], false, 1) : typeTok(['^[', '^]'], true, 1);
    case 'log': if (base) { setBase(2); return; } return sh ? typeTok(['D10', '^[', '^]'], false, 2) : typeTok(['log('], false);
    case 'ln': if (base) { setBase(8); return; } return al ? typeTok(['e'], false) : sh ? typeTok(['e', '^[', '^]'], false, 2) : typeTok(['ln('], false);
    case 'neg': return sh ? typeTok(['∠'], true) : typeTok(['-'], false);
    case 'dms': return base && sh ? typeTok(['Neg('], false) : sh ? dmsToggle() : typeTok([nextDms()], true);
    case 'hyp': S.hyp = !S.hyp; return;
    case 'sin': case 'cos': case 'tan': { let nm = id; if (sh) nm = 'a' + nm; if (S.hyp) { nm = (sh ? 'a' : '') + id + 'h'; S.hyp = false; } return typeTok([nm + '('], false); }
    case 'sto': S.pend = sh ? 'rcl' : 'sto'; return;
    case 'eng': if (base && sh) return typeTok(['xnor'], true); if (sh) return typeTok(['i'], false); if (S.res !== null && S.res instanceof N) { S.engShift = S.engShift === null || S.engShift === undefined ? 0 : S.engShift - 3; S.showDec = false; } return;
    case 'lp': return base && sh ? typeTok(['and'], true) : sh ? typeTok(['A[', 'A]'], false, 1) : typeTok(['('], false);
    case 'rp': return base && sh ? typeTok(['or'], true) : sh ? typeTok([','], false) : typeTok([')'], true);
    case 'sd': if (base && sh) return typeTok(['xor'], true); if (sh) { S.ctx.st.frac = S.ctx.st.frac === 'ab/c' ? 'd/c' : 'ab/c'; return; } if (S.res !== null) { S.showDec = !S.showDec; S.dms = false; } else if (S.screen === 'calc' && S.main.tok.length) { doEquals(); if (S.res !== null && canToggle(S.res, syncSt(S.ctx))) S.showDec = true; } return;
    case 'mp': { const v = curValue(); if (!(v instanceof N)) throw MathErr(); const M = S.ctx.vars.M || N0; S.ctx.vars.M = sh ? nSub(M, v) : nAdd(M, v); return; }
    case 'mul': return sh ? typeTok(['nPr'], true) : typeTok(['×'], true);
    case 'div': return sh ? typeTok(['nCr'], true) : typeTok(['÷'], true);
    case 'add': return sh ? typeTok(['Pol('], false) : typeTok(['+'], true);
    case 'sub': return sh ? typeTok(['Rec('], false) : typeTok(['-'], true);
    case 'dot': return sh ? typeTok(['Ran#'], false) : al ? typeTok(['RanInt('], false) : typeTok(['.'], false);
    case 'exp': return sh ? typeTok(['π'], false) : al ? typeTok(['e'], false) : typeTok(['×', 'D10', '^[', '^]'], true, 3);
    case 'ans': return sh ? openDrg() : al ? typeTok(['PreAns'], false) : typeTok(['Ans'], false);
    case 'eq': if (sh) return typeTok(['%'], true); return doEquals();
  }
}
function dmsToggle() { if (S.res instanceof N) S.dms = !S.dms; }
function nextDms() { const E = ED(); let j = E.cur, marks = ''; while (j > 0 && /^[0-9.°′″]$/.test(E.tok[j - 1])) { if (/[°′″]/.test(E.tok[j - 1])) marks += E.tok[j - 1]; j--; } return marks.includes('′') ? '″' : marks.includes('°') ? '′' : '°'; }

// ----- 초기화 / 입력 장치 -----
function lab(def, kind) { return def[kind] ? '<span class="' + (kind === 3 ? 's1' : 'a1') + '">' + def[kind] + '</span>' : ''; }
function buildKeys() {
  const mk = (def, parent) => {
    const [id, l, cls, sl, al] = def;
    if (id === 'pad') { const p = document.createElement('div'); p.id = 'pad'; p.innerHTML = '<div id="padlab">REPLAY · 공식</div><div class="a u">▲</div><div class="a dn">▼</div><div class="a l">◀</div><div class="a r">▶</div><div class="c"></div>'; parent.appendChild(p); return; }
    const k = document.createElement('div'); k.className = 'key ' + (cls || ''); k.dataset.id = id; k.innerHTML = (sl ? '<span class="s1">' + sl + '</span>' : '') + (al ? '<span class="a1">' + al + '</span>' : '') + '<span class="face">' + l + '</span>'; parent.appendChild(k);
  };
  KEYS.forEach(d => mk(d, $('#kg1'))); KEYS2.forEach(d => mk(d, $('#kg2')));
}
const REPEAT = new Set(['del', 'left', 'right', 'up', 'down']);
function setupInput() {
  const stage = $('#stage'); let rep = null, repT = null;
  const stopRep = () => { clearTimeout(repT); clearInterval(rep); repT = rep = null; };
  const hit = (target, ev) => {
    const k = target.closest('.key'); if (k) return { id: k.dataset.id, el: k };
    const p = target.closest('#pad'); if (p) { const r = p.getBoundingClientRect(); const dx = ev.clientX - (r.left + r.width / 2), dy = ev.clientY - (r.top + r.height / 2); const cen = Math.hypot(dx, dy) < r.width * 0.17; if (cen) return { id: 'replay', el: p.querySelector('.c') }; const id = Math.abs(dx) > Math.abs(dy) ? (dx < 0 ? 'left' : 'right') : (dy < 0 ? 'up' : 'down'); return { id, el: p.querySelector(id === 'left' ? '.l' : id === 'right' ? '.r' : id === 'up' ? '.u' : '.dn') }; }
    return null;
  };
  const active = new Map();
  stage.addEventListener('pointerdown', ev => {
    const h = hit(ev.target, ev); if (!h) return; ev.preventDefault();
    haptic(h.id === 'eq' || h.id === 'ac' ? 2 : (h.id === 'shift' || h.id === 'alpha' || h.id === 'mode') ? 1 : 0);
    h.el.classList.add('pressed'); active.set(ev.pointerId, h.el);
    press(h.id);
    if (REPEAT.has(h.id)) { stopRep(); repT = setTimeout(() => { rep = setInterval(() => { haptic(0); press(h.id); }, 70); }, 380); }
  }, { passive: false });
  const up = ev => { const el = active.get(ev.pointerId); if (el) { el.classList.remove('pressed'); active.delete(ev.pointerId); } stopRep(); };
  stage.addEventListener('pointerup', up); stage.addEventListener('pointercancel', up); stage.addEventListener('pointerleave', up);
  stage.addEventListener('contextmenu', e => e.preventDefault());
  $('#screen').addEventListener('pointerdown', ev => { if (tapCursor(ev)) { ev.preventDefault(); haptic(0); render(); } });
}
function fit() {
  const s = Math.min(window.innerWidth / 360, window.innerHeight / 650); STAGE_SCALE = s * 0.965; const st = $('#stage'); st.style.transform = 'scale(' + s + ')'; st.style.left = Math.max(0, (window.innerWidth - 360 * s) / 2) + 'px'; st.style.top = (document.documentElement.classList.contains('web') ? Math.max(0, (window.innerHeight - 650 * s) / 2) : 0) + 'px';
}
window.addEventListener('resize', fit);
window.addEventListener('DOMContentLoaded', () => { buildKeys(); setupInput(); fit(); render(); setupPet(); });
// 네이티브 → JS
window.CalcApp = { softReset: () => { S.screen = 'calc'; S.menu = null; S.grid = null; S.prm = null; S.eqr = null; S.pend = null; S.err = null; S.res = null; S.shift = S.alpha = S.hyp = false; S.mode = 'COMP'; S.ctx.mode = 'COMP'; S.ctx.st.fmt = 'Norm1'; S.ctx.angle = 'Deg'; resetMain(); render(); }, setOpacity: v => { document.body.style.opacity = v; }, press, resetAll: () => { S.ctx = makeCtx(); } };
// ===== 전기 도구: 공식 / 접두어 / 기록 / 복사 =====
const P_ = t => ['(', ...t, ')'];
const R_ = (...x) => ['R[', ...x.flat(), 'R]'];
const F_ = (n, d) => ['F[', ...n, 'F|', ...d, 'F]'];
const SQ_ = t => [...P_(t), '^[', '2', '^]'];
const SIN_ = c => R_('1', '-', SQ_(c));                 // sinθ = √(1−cos²θ)
const S3 = R_('3');
const E0 = ['8', '.', '8', '5', '4', '×', 'D10', '^[', '-', '1', '2', '^]'];   // ε0 = 8.854×10⁻¹²
const FORMULAS = [
  // --- 전력·전압강하
  { g: 0, n: '3상 전력  P=√3·V·I·cosθ', v: [['V', '선간전압 V [V]'], ['I', '선전류 I [A]'], ['C', '역률 cosθ']], f: a => [...S3, '×', ...P_(a.V), '×', ...P_(a.I), '×', ...P_(a.C)] },
  { g: 0, n: '단상 전력  P=V·I·cosθ', v: [['V', '전압 V [V]'], ['I', '전류 I [A]'], ['C', '역률 cosθ']], f: a => [...P_(a.V), '×', ...P_(a.I), '×', ...P_(a.C)] },
  { g: 0, std: 'mccb', n: '3상 부하전류  I=P/(√3V cosθ)', v: [['P', '전력 P [W]'], ['V', '선간전압 V [V]'], ['C', '역률 cosθ']], f: a => F_(a.P, [...S3, '×', ...P_(a.V), '×', ...P_(a.C)]) },
  { g: 0, n: '역률  cosθ=P/(√3·V·I)', v: [['P', '유효전력 P [W]'], ['V', '선간전압 V [V]'], ['I', '선전류 I [A]']], f: a => F_(a.P, [...S3, '×', ...P_(a.V), '×', ...P_(a.I)]) },
  { g: 0, n: '3상 전압강하  e=√3·I(R cosθ+X sinθ)', v: [['I', '전류 I [A]'], ['R', '저항 R [Ω]'], ['X', '리액턴스 X [Ω]'], ['C', '역률 cosθ']], f: a => [...S3, '×', ...P_(a.I), '×', '(', ...P_(a.R), '×', ...P_(a.C), '+', ...P_(a.X), '×', ...SIN_(a.C), ')'] },
  { g: 0, n: '단상2선 전압강하  e=2I(R cosθ+X sinθ)', v: [['I', '전류 I [A]'], ['R', '저항 R [Ω]'], ['X', '리액턴스 X [Ω]'], ['C', '역률 cosθ']], f: a => ['2', '×', ...P_(a.I), '×', '(', ...P_(a.R), '×', ...P_(a.C), '+', ...P_(a.X), '×', ...SIN_(a.C), ')'] },
  { g: 0, n: '전압변동률  ε=p·cosθ+q·sinθ', v: [['p', '%저항강하 p'], ['q', '%리액턴스강하 q'], ['C', '역률 cosθ']], f: a => [...P_(a.p), '×', ...P_(a.C), '+', ...P_(a.q), '×', ...SIN_(a.C)] },
  // --- 변압기·단락·차단
  { g: 1, n: '변압기 효율 η[%]', v: [['S', '출력 [kVA]'], ['C', '역률 cosθ'], ['Pi', '철손 [kW]'], ['Pc', '동손 [kW]']], f: a => [...F_([...P_(a.S), '×', ...P_(a.C)], [...P_(a.S), '×', ...P_(a.C), '+', ...P_(a.Pi), '+', ...P_(a.Pc)]), '×', '1', '0', '0'] },
  { g: 1, n: '단락전류  Is=100/%Z·In', v: [['Z', '%임피던스 %Z'], ['I', '정격전류 In [A]']], f: a => [...F_(['1', '0', '0'], a.Z), '×', ...P_(a.I)] },
  { g: 1, n: '단락용량  Ps=100/%Z·Pn', v: [['Z', '%임피던스 %Z'], ['P', '기준용량 Pn [MVA]']], f: a => [...F_(['1', '0', '0'], a.Z), '×', ...P_(a.P)] },
  { g: 1, n: '단락용량  Ps=√3·V·Is [MVA]', v: [['V', '정격전압 V [kV]'], ['I', '단락전류 Is [kA]']], f: a => [...S3, '×', ...P_(a.V), '×', ...P_(a.I)] },
  { g: 1, n: '차단용량  =√3·정격전압·정격차단전류', v: [['V', '정격전압 [kV]'], ['I', '정격차단전류 [kA]']], f: a => [...S3, '×', ...P_(a.V), '×', ...P_(a.I)] },
  { g: 1, n: '변압기 용량[kVA]=설비×수용률/(부등률×역률)', std: 'tr', v: [['P', '설비용량 합계 [kW]'], ['d', '수용률 (예: 0.6)'], ['b', '부등률 (없으면 1)'], ['C', '역률 cosθ']], f: a => F_([...P_(a.P), '×', ...P_(a.d)], [...P_(a.b), '×', ...P_(a.C)]) },
  { g: 1, n: '정격전압  Vn=공칭전압×1.2/1.1', v: [['V', '공칭전압 [kV]']], f: a => [...P_(a.V), '×', ...F_(['1', '.', '2'], ['1', '.', '1'])] },
  { g: 1, n: 'BIL[kV]=절연계급×5+50', v: [['V', '공칭전압 [kV]']], f: a => [...F_(P_(a.V), ['1', '.', '1']), '×', '5', '+', '5', '0'] },
  { g: 1, std: 'cap', n: '진상 콘덴서  Qc=P(tanθ1−tanθ2)', v: [['P', '부하 P [kW]'], ['C1', '개선 전 cosθ1'], ['C2', '개선 후 cosθ2']], f: a => [...P_(a.P), '×', '(', ...F_(SIN_(a.C1), a.C1), '-', ...F_(SIN_(a.C2), a.C2), ')'] },
  // --- 전선·이도·장력
  { g: 2, std: 'wire', n: '전선 굵기  A=√(I²·t)/k', v: [['I', '단락전류 I [A]'], ['t', '통전시간 t [s]'], ['k', '계수 k']], f: a => F_(R_(...SQ_(a.I), '×', ...P_(a.t)), a.k) },
  { g: 2, n: '전선 저항  R=ρL/A', v: [['r', '고유저항 ρ [Ω·mm²/m]'], ['L', '길이 L [m]'], ['A', '단면적 A [mm²]']], f: a => F_([...P_(a.r), '×', ...P_(a.L)], a.A) },
  { g: 2, n: '이도  D=W·S²/(8T)', v: [['W', '전선 하중 W [kg/m]'], ['S', '경간 S [m]'], ['T', '수평장력 T [kg]']], f: a => F_([...P_(a.W), '×', ...SQ_(a.S)], ['8', '×', ...P_(a.T)]) },
  { g: 2, n: '수평장력  T=W·S²/(8D)', v: [['W', '전선 하중 W [kg/m]'], ['S', '경간 S [m]'], ['D', '이도 D [m]']], f: a => F_([...P_(a.W), '×', ...SQ_(a.S)], ['8', '×', ...P_(a.D)]) },
  { g: 2, n: '전선 실제길이  L=S+8D²/(3S)', v: [['S', '경간 S [m]'], ['D', '이도 D [m]']], f: a => [...P_(a.S), '+', ...F_(['8', '×', ...SQ_(a.D)], ['3', '×', ...P_(a.S)])] },
  // --- 조명
  { g: 3, n: '입체각  ω=2π(1−cosθ)', v: [['C', 'cosθ (θ: 반각)']], f: a => ['2', 'π', '×', '(', '1', '-', ...P_(a.C), ')'] },
  { g: 3, n: '광속  F=ω·I', v: [['w', '입체각 ω [sr] (구=4π≈12.566)'], ['I', '광도 I [cd]']], f: a => [...P_(a.w), '×', ...P_(a.I)] },
  { g: 3, n: '광도  I=F/ω', v: [['F', '광속 F [lm]'], ['w', '입체각 ω [sr]']], f: a => F_(a.F, a.w) },
  { g: 3, n: '조도(법선)  E=I/r²', v: [['I', '광도 I [cd]'], ['r', '거리 r [m]']], f: a => F_(a.I, SQ_(a.r)) },
  { g: 3, n: '조도(수평면)  E=I·cosθ/r²', v: [['I', '광도 I [cd]'], ['r', '거리 r [m]'], ['C', 'cosθ']], f: a => F_([...P_(a.I), '×', ...P_(a.C)], SQ_(a.r)) },
  { g: 3, n: '평균조도  E=F·U·N/(A·D)', v: [['F', '램프 광속 F [lm]'], ['U', '조명률 U'], ['N', '등 수 N'], ['A', '면적 A [m²]'], ['D', '감광보상률 D']], f: a => F_([...P_(a.F), '×', ...P_(a.U), '×', ...P_(a.N)], [...P_(a.A), '×', ...P_(a.D)]) },
  { g: 3, n: '등 수  N=E·A·D/(F·U)', v: [['E', '조도 E [lx]'], ['A', '면적 A [m²]'], ['D', '감광보상률 D'], ['F', '램프 광속 F [lm]'], ['U', '조명률 U']], f: a => F_([...P_(a.E), '×', ...P_(a.A), '×', ...P_(a.D)], [...P_(a.F), '×', ...P_(a.U)]) },
  // --- 회로·전동기
  { g: 4, n: '유도 리액턴스  XL=2πfL', v: [['f', '주파수 f [Hz]'], ['L', '인덕턴스 L [H]']], f: a => ['2', 'π', '×', ...P_(a.f), '×', ...P_(a.L)] },
  { g: 4, n: '용량 리액턴스  XC=1/(2πfC)', v: [['f', '주파수 f [Hz]'], ['C', '커패시턴스 C [F]']], f: a => F_(['1'], ['2', 'π', '×', ...P_(a.f), '×', ...P_(a.C)]) },
  { g: 4, n: '평행판 커패시턴스  C=ε0·εs·S/d', v: [['e', '비유전율 εs'], ['S', '면적 S [m²]'], ['d', '간격 d [m]']], f: a => F_([...E0, '×', ...P_(a.e), '×', ...P_(a.S)], a.d) },
  { g: 4, n: '직렬공진  f=1/(2π√LC)', v: [['L', '인덕턴스 L [H]'], ['C', '커패시턴스 C [F]']], f: a => F_(['1'], ['2', 'π', ...R_(...P_(a.L), '×', ...P_(a.C))]) },
  { g: 4, n: '직렬 임피던스  |Z|=√(R²+(XL−XC)²)', v: [['R', '저항 R [Ω]'], ['XL', '유도성 XL [Ω]'], ['XC', '용량성 XC [Ω]']], f: a => R_(...SQ_(a.R), '+', ...SQ_([...P_(a.XL), '-', ...P_(a.XC)])) },
  { g: 4, n: '동기속도  Ns=120f/p', v: [['f', '주파수 f [Hz]'], ['p', '극수 p']], f: a => F_(['1', '2', '0', '×', ...P_(a.f)], a.p) },
  { g: 4, n: '슬립  s=(Ns−N)/Ns', v: [['Ns', '동기속도 Ns [rpm]'], ['N', '회전속도 N [rpm]']], f: a => F_([...P_(a.Ns), '-', ...P_(a.N)], a.Ns) },
];
FORMULAS.push(
  { g: 5, n: '%Z 기준용량 환산  %Z′=%Z×Pb/Pn', v: [['Z', '자기용량 기준 %Z'], ['b', '기준용량 Pb [kVA]'], ['P', '자기용량 Pn [kVA]']], f: a => [...P_(a.Z), '×', ...F_(a.b, a.P)] },
  { g: 5, n: 'Ω → %Z  %Z=P·Z/(10V²)', v: [['P', '기준용량 P [kVA]'], ['Z', '임피던스 Z [Ω]'], ['V', '선간전압 V [kV]']], f: a => F_([...P_(a.P), '×', ...P_(a.Z)], ['1', '0', '×', ...SQ_(a.V)]) },
  { g: 5, n: '%Z → Ω  Z=10V²·%Z/P', v: [['Z', '%Z'], ['V', '선간전압 V [kV]'], ['P', '기준용량 P [kVA]']], f: a => F_(['1', '0', '×', ...SQ_(a.V), '×', ...P_(a.Z)], a.P) },
  { g: 5, n: '단락전류[A]  Is=100/%Z × P/(√3V)', std: 'kA', stdDiv: 1000, v: [['Z', '합성 %Z'], ['P', '기준용량 P [kVA]'], ['V', '선간전압 V [kV]']], f: a => [...F_(['1', '0', '0'], a.Z), '×', ...F_(a.P, [...S3, '×', ...P_(a.V)])] },
  { g: 5, n: 'Δ → Y 임피던스  ZY=ZΔ/3', v: [['Z', 'ZΔ [Ω]']], f: a => F_(P_(a.Z), ['3']) },
  { g: 5, n: 'Y → Δ 임피던스  ZΔ=3·ZY', v: [['Z', 'ZY [Ω]']], f: a => ['3', '×', ...P_(a.Z)] },
  { g: 5, n: 'Y결선 상전압  Vp=V/√3', v: [['V', '선간전압 V']], f: a => F_(P_(a.V), S3) },
  { g: 5, n: 'Δ결선 상전류  Ip=I/√3', v: [['I', '선전류 I']], f: a => F_(P_(a.I), S3) },
  { g: 5, n: '역률 개선 후 전류  I2=I1·cosθ1/cosθ2', v: [['I', '개선 전 전류 I1'], ['C1', '개선 전 cosθ1'], ['C2', '개선 후 cosθ2']], f: a => [...P_(a.I), '×', ...F_(P_(a.C1), P_(a.C2))] },
  { g: 5, n: '손실 감소율[%]=(1−(cosθ1/cosθ2)²)×100', v: [['C1', '개선 전 cosθ1'], ['C2', '개선 후 cosθ2']], f: a => ['(', '1', '-', ...SQ_(F_(P_(a.C1), P_(a.C2))), ')', '×', '1', '0', '0'] },
);
const FGROUPS = ['전력·전압강하', '변압기·단락·차단', '전선·이도·장력', '조명', '회로·전동기', '%Z·결선·역률개선'];
// ----- 표준 규격 (시험 문제에 표가 주어지면 그 표가 우선) -----
const STD = {
  wire: { t: '전선 공칭단면적 [mm²]', u: 'mm²', v: [1.5, 2.5, 4, 6, 10, 16, 25, 35, 50, 70, 95, 120, 150, 185, 240, 300, 400, 500, 630] },
  tr: { t: '변압기 표준용량 [kVA]', u: 'kVA', v: [5, 7.5, 10, 15, 20, 30, 50, 75, 100, 150, 200, 250, 300, 400, 500, 750, 1000, 1500, 2000, 2500, 3000, 5000] },
  mccb: { t: '차단기 정격전류 [A]', u: 'A', v: [15, 20, 30, 40, 50, 60, 75, 100, 125, 150, 175, 200, 225, 250, 300, 350, 400, 500, 600, 630, 800, 1000, 1200, 1600, 2000, 2500, 3200, 4000] },
  cap: { t: '진상 콘덴서 표준용량 [kVA]', u: 'kVA', v: [10, 15, 20, 25, 30, 40, 50, 75, 100, 150, 200, 300, 400, 500] },
  ct: { t: 'CT 1차 정격전류 [A]', u: 'A', v: [5, 10, 15, 20, 30, 40, 50, 60, 75, 100, 150, 200, 300, 400, 500, 600, 750, 800, 1000, 1200, 1500, 2000, 2500, 3000] },
  kA: { t: '차단기 정격차단전류 [kA]', u: 'kA', v: [8, 12.5, 16, 20, 25, 31.5, 40, 50, 63] },
  volt: { t: '공칭전압 → 정격(최고)전압 [kV]', u: '', v: [], list: ['0.22 → —', '0.38 → —', '3.3 → 3.6', '6.6 → 7.2', '22.9 → 25.8', '66 → 72.5', '154 → 170', '345 → 362', '765 → 800'] },
  la: { t: '피뢰기 정격전압 [kV]', u: '', v: [], list: ['22.9kV 배전선로 → 18', '22.9kV 변전소 → 21', '66kV → 72', '154kV → 144', '345kV → 288'] },
};
const STD_ORDER = ['wire', 'tr', 'mccb', 'cap', 'ct', 'kA', 'volt', 'la'];
function stdPick(key, x) { const v = STD[key].v; for (const s of v) if (s >= x - 1e-9) return s; return null; }
function numTok(x) { return String(x).split(''); }
function openStdTables() {
  openMenu({ title: '표준 규격표', pages: chunk(STD_ORDER.map(k => ({ label: STD[k].t, act: () => openStd(k) })), 5), list: true, back: 'calc' });
}
function openStd(k) {
  const d = STD[k];
  const items = d.list ? d.list.map(l => ({ label: l, act: () => { } }))
                       : d.v.map(x => ({ label: x + ' ' + d.u, act: () => typeTok(numTok(x), false) }));
  openMenu({ title: d.t, pages: chunk(items, 5), list: true, back: 'calc' });
}
function openFormulas() {
  openMenu({ title: '전기 공식', pages: [FGROUPS.map((g, gi) => ({ label: g, act: () => openGroup(gi) }))], back: 'calc' });
}
function openGroup(gi) {
  const items = FORMULAS.filter(f => f.g === gi).map(f => ({ label: f.n, act: () => startFormula(f) }));
  openMenu({ title: FGROUPS[gi], pages: chunk(items, 5), list: true, back: 'calc' });
}
function startFormula(f) { askFormula(f, 0, {}); }
function askFormula(f, i, vals) {
  const [k, label] = f.v[i];
  openPrompt(label + ' ?', null, tok => {
    vals[k] = tok.length ? tok : ['0']; S.prm = null; S.screen = 'calc';
    if (i + 1 < f.v.length) askFormula(f, i + 1, vals);
    else { const t = f.f(vals); resetMain(); S.main.tok = t; S.main.cur = t.length; S.res = null; S.err = null; try { const v = evalTokens(t, S.ctx); finishCalc(v); if (f.std && v instanceof N) { const x = Number(v.f) / (f.stdDiv || 1); const pick = stdPick(f.std, x); S.stdHint = pick !== null ? '표준 선정 → ' + pick + ' ' + STD[f.std].u + (f.stdDiv ? ' (' + (+x.toPrecision(4)) + ' ' + STD[f.std].u + ')' : '') : '표준 규격 범위 초과'; } } catch (e) { showErr(e); } }
  });
}
const PREFIX = [['p  (10⁻¹²)', ['-', '1', '2']], ['n  (10⁻⁹)', ['-', '9']], ['μ  (10⁻⁶)', ['-', '6']], ['m  (10⁻³)', ['-', '3']], ['k  (10³)', ['3']], ['M  (10⁶)', ['6']], ['G  (10⁹)', ['9']], ['T  (10¹²)', ['1', '2']]];
function openPrefix() {
  const items = PREFIX.map(([l, e]) => ({ label: l, act: () => { const t = ['×', 'D10', '^[', ...e, '^]']; typeTok(t, true, t.length); } }));
  items.push({ label: '√3', act: () => typeTok(['×', 'R[', '3', 'R]'], true, 4) });
  items.push({ label: '∠ (위상각)', act: () => typeTok(['∠'], true) });
  openMenu({ title: '단위 접두어', pages: chunk(items, 5), list: true, back: 'calc' });
}
const TXT = { 'R[': '√(', 'R]': ')', 'C[': '∛(', 'C]': ')', 'F[': '(', 'F|': ')/(', 'F]': ')', '^[': '^(', '^]': ')', 'D10': '10', '-': '−' };
const tokText = tok => tok.map(t => TXT[t] !== undefined ? TXT[t] : (DISP[t] !== undefined ? DISP[t] : t)).join('');
function valText(v, dec) { try { return toText(fmtVal(v, dec)); } catch (e) { return ''; } }
function openHistory() {
  if (!S.hist.length) { S.err = null; return; }
  const idx = S.hist.map((e, i) => i).reverse();
  const items = idx.map(i => { const e = S.hist[i]; return { label: tokText(e.tok) + ' = ' + valText(e.val, false), act: () => { S.hi = i; S.main.tok = e.tok.slice(); S.main.cur = e.tok.length; S.res = e.val; S.showDec = false; S.solveInfo = null; } }; });
  openMenu({ title: '계산 기록', pages: chunk(items, 5), list: true, back: 'calc' });
}
function copyResult() {
  let v = S.res; if (v === null || v === undefined) v = S.ctx.ans; if (v === null || v === undefined) return;
  const txt = valText(v, true).replace(/\s+/g, ''); if (!txt) return;
  try { if (window.AndroidBridge && AndroidBridge.copy) AndroidBridge.copy(txt); else if (navigator.clipboard) navigator.clipboard.writeText(txt); } catch (e) { }
  window.__copied = txt;
}
function openTools() {
  openMenu({ title: '전기 도구', pages: [[
    { label: '전기 공식', act: openFormulas }, { label: '표준 규격표 (전선·변압기·차단기…)', act: openStdTables }, { label: '단위 접두어 k M m μ', act: openPrefix },
    { label: '계산 기록', act: openHistory }, { label: '결과 복사', act: copyResult },
    { label: '업데이트 확인', act: () => { try { if (window.AndroidBridge && AndroidBridge.checkUpdate) AndroidBridge.checkUpdate(); else location.reload(); } catch (e) { } } }]], back: 'calc' });
}
// LCD 탭 동작 없음 (실수로 복사되지 않도록). 복사·기록은 ⚡ 메뉴에서.

// 웹(아이폰·PC) 실행: 배경색, 오프라인 저장(서비스 워커)
if (!window.AndroidBridge) {
  document.documentElement.classList.add('web');
  if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => { });
}

// ===== 창 버튼 / 픽셀 캐릭터 / 구글 AI 대화창 =====
const NB = () => (window.AndroidBridge && typeof window.AndroidBridge.cmd === 'function') ? window.AndroidBridge : null;
function nativeCmd(op, arg) { const b = NB(); if (b) { try { b.cmd(op, arg || ''); return true; } catch (e) { } } return false; }
const PET_PAL = { k: '#3a2622', b: '#f2c89c', d: '#dba779', w: '#fdf8ef', r: '#cf6a40', R: '#a94b2c', e: '#2a1a18', h: '#e8674a', y: '#ffd36e', p: '#f3a99b' };
function petFrame(step) { // 20x21 격자에 그린 뒤 자동 외곽선
  const W = 20, H = 21, g = Array.from({ length: H }, () => Array(W).fill(''));
  const set = (x, y, c) => { if (x >= 0 && x < W && y >= 0 && y < H) g[y][x] = c; };
  const rect = (x0, y0, x1, y1, c) => { for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) set(x, y, c); };
  rect(4, 6, 15, 17, 'b'); rect(4, 16, 15, 17, 'd'); rect(14, 7, 15, 16, 'd');       // 몸
  rect(6, 8, 13, 12, 'w'); for (let x = 6; x <= 13; x++) { set(x, 7, 'k'); set(x, 13, 'k'); } for (let y = 8; y <= 12; y++) { set(5, y, 'k'); set(14, y, 'k'); } // 얼굴 화면
  set(8, 10, 'e'); set(11, 10, 'e'); set(9, 11, 'e'); set(10, 11, 'e'); set(7, 11, 'p'); set(12, 11, 'p');
  set(12, 15, 'h'); set(13, 15, 'h'); set(10, 15, 'k');                              // 하트와 표시
  rect(3, 4, 11, 5, 'r'); rect(5, 3, 10, 3, 'r'); rect(3, 6, 11, 6, 'R'); set(6, 2, 'r'); // 베레모
  set(14, 5, 'k'); set(14, 4, 'k'); set(14, 2, 'y'); set(13, 2, 'y'); set(15, 2, 'y'); set(14, 1, 'y'); set(14, 3, 'y'); // 안테나 별
  if (step) { set(2, 10, 'b'); set(1, 9, 'b'); set(17, 10, 'b'); set(18, 9, 'b'); rect(5, 18, 6, 18, 'b'); rect(13, 18, 14, 18, 'b'); }
  else { set(2, 12, 'b'); set(1, 13, 'b'); set(17, 12, 'b'); set(18, 13, 'b'); rect(6, 18, 7, 18, 'b'); rect(12, 18, 13, 18, 'b'); }
  const out = g.map(r => r.slice());
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (!g[y][x]) { const n = [[1, 0], [-1, 0], [0, 1], [0, -1]].some(([dx, dy]) => { const v = (g[y + dy] || [])[x + dx]; return v && v !== 'y' && v !== 'k'; }); if (n) out[y][x] = 'k'; }
  const c = document.createElement('canvas'); c.width = W; c.height = H; const x2 = c.getContext('2d');
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (out[y][x]) { x2.fillStyle = PET_PAL[out[y][x]]; x2.fillRect(x, y, 1, 1); }
  return c;
}
const PET = { x: 150, dir: 1, tx: 150, wait: 1.5, frame: 0, ft: 0, el: null, cv: null, frames: [], last: 0, chat: false };
function setupPet() {
  const el = $('#pet'); if (!el) return; PET.el = el; PET.frames = [petFrame(0), petFrame(1)];
  const cv = document.createElement('canvas'); cv.width = 20; cv.height = 21; el.appendChild(cv); PET.cv = cv; drawPet();
  el.addEventListener('pointerdown', ev => { ev.preventDefault(); ev.stopPropagation(); haptic(1); el.classList.remove('hop'); void el.offsetWidth; el.classList.add('hop'); toggleChat(); });
  const tips = ['눌러서 물어봐!', '오늘도 합격각!', '공식 필요해?', '계산 도와줄게', '√3 = 1.732...'];
  setInterval(() => { if (PET.chat || Math.random() < .55) return; const t = $('#pettip'); t.textContent = tips[Math.floor(Math.random() * tips.length)]; t.style.left = Math.max(4, Math.min(250, PET.x - 20)) + 'px'; t.style.top = '-2px'; t.style.opacity = 1; setTimeout(() => { t.style.opacity = 0; }, 2200); }, 9000);
  requestAnimationFrame(petLoop);
  // 창 버튼
  const hasNative = !!NB(); if (!hasNative) { ['#wmove', '#wmin', '#wclose'].forEach(id => { $(id).style.display = 'none'; }); }
  const press = (id, fn) => { const b = $(id); b.addEventListener('pointerdown', ev => { ev.preventDefault(); ev.stopPropagation(); b.classList.add('pressed'); haptic(0); fn(ev); }); const up = () => b.classList.remove('pressed'); b.addEventListener('pointerup', up); b.addEventListener('pointercancel', up); b.addEventListener('pointerleave', up); };
  press('#wmove', () => { const b = NB(); if (b && b.startDrag) b.startDrag(); });
  // 틀(빈 곳) 아무 데나 잡고 끌면 이동
  $('#body').addEventListener('pointerdown', ev => { if (ev.target.closest('.key,#pad,#lcdwrap,#pet,.wb,#chat')) return; const b = NB(); if (b && b.startDrag) b.startDrag(); });
  press('#wclose', () => nativeCmd(5));
  press('#wmin', () => { toggleChat(false); nativeCmd(4); });
  // 투명도 바
  const opr = $('#opr'), opv = $('#opv'); const setOp = v => { v = Math.max(35, Math.min(100, Number(v) || 100)); $('#body').style.opacity = (v / 100).toFixed(2); opr.value = v; opv.textContent = v + '%'; try { localStorage.setItem('bodyOp', String(v)); } catch (e) {} };
  let op0 = 100; try { op0 = Number(localStorage.getItem('bodyOp')) || 100; } catch (e) {} setOp(op0);
  opr.addEventListener('input', () => setOp(opr.value));
  // 대화창
  $('#chatx').addEventListener('pointerdown', ev => { ev.preventDefault(); toggleChat(false); });
  $('#chatsend').addEventListener('click', sendChat);
  $('#chatin').addEventListener('keydown', ev => { if (ev.key === 'Enter') { ev.preventDefault(); sendChat(); } });
  $('#chatcam').addEventListener('click', () => { toggleChat(false); if (!nativeCmd(1)) alert('새 버전 앱(APK)에서 됩니다.'); });
  document.querySelectorAll('#chat .tools div').forEach(d => { d.addEventListener('pointerdown', ev => { ev.preventDefault(); d.classList.add('pressed'); haptic(0); }); d.addEventListener('pointerup', () => { d.classList.remove('pressed'); const c = Number(d.dataset.c); toggleChat(false); if (!nativeCmd(c)) alert('새 버전 앱(APK)에서 됩니다.'); }); });
}
function drawPet() { const x = PET.cv.getContext('2d'); x.clearRect(0, 0, 20, 21); x.drawImage(PET.frames[PET.frame], 0, 0); }
function petLoop(t) {
  const dt = Math.min(.05, (t - (PET.last || t)) / 1000); PET.last = t;
  if (!PET.chat) {
    if (PET.wait > 0) { PET.wait -= dt; if (PET.frame) { PET.frame = 0; drawPet(); } }
    else {
      const d = PET.tx - PET.x; if (Math.abs(d) < 1) { PET.wait = 1 + Math.random() * 3.5; PET.tx = 48 + Math.random() * 188; }
      else { PET.dir = d > 0 ? 1 : -1; PET.x += PET.dir * Math.min(Math.abs(d), 24 * dt); PET.ft += dt; if (PET.ft > .16) { PET.ft = 0; PET.frame ^= 1; drawPet(); } }
    }
  }
  const flip = PET.dir < 0 ? 'scaleX(-1)' : 'scaleX(1)'; PET.el.style.setProperty('--flip', flip);
  PET.el.style.left = PET.x.toFixed(1) + 'px'; PET.el.style.transform = flip + (PET.frame ? ' translateY(-1px)' : '');
  requestAnimationFrame(petLoop);
}
function toggleChat(open) {
  const c = $('#chat'); const want = open === undefined ? !c.classList.contains('open') : open; PET.chat = want;
  if (want) { c.classList.add('open'); nativeCmd(6); setTimeout(() => { const i = $('#chatin'); i.focus(); }, 180); }
  else { c.classList.remove('open'); $('#chatin').blur(); nativeCmd(7); }
}
function sendChat() {
  const q = $('#chatin').value.trim(); if (!q) return; haptic(1);
  if (!nativeCmd(8, q)) window.open('https://www.google.com/search?udm=50&q=' + encodeURIComponent(q), '_blank');
  $('#chatin').value = ''; toggleChat(false);
}
