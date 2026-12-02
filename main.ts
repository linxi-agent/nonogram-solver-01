import { mkdirSync as mkD, readdirSync as rdD, readFileSync as rF, statSync as sS, writeFileSync as wF } from 'node:fs';
import { join as jn } from 'node:path';
const CAP = 1e100, B = { budget: true };
const { min: mn, max: mx, abs: ab, log: lg, exp: ex, floor: flr } = Math;
const F64 = Float64Array, I32 = Int32Array, I16 = Int16Array, I8 = Int8Array, U8 = Uint8Array;
let fC = new F64(0), bC = new F64(0), av = new I32(0), of = new I32(0), nx = new U8(0), sc = new I8(0), sd = new I8(256);
const cF = new U8(256), cE = new U8(256), fl = new F64(256);
function ens(n, S) {
 const nd2 = (n + 1) * S;
 if (fC.length < nd2 || of.length < n + 2 || nx.length < S || sc.length < n || sd.length < n) {
  fC = new F64(nd2); bC = new F64(nd2); av = new I32(nd2);
  of = new I32(n + 2); nx = new U8(S); sc = new I8(n); sd = new I8(n) } }
function mkM(cu) {
 const k = cu.length, off = new I32(k + 1);
 for (let j = 0; j < k; j++) off[j + 1] = off[j] + cu[j] + 1;
 const S = off[k] + 1, t0 = new I16(S).fill(-1), t1 = new I16(S).fill(-1), acc = new U8(S);
 for (let j = 0; j < k; j++) {
  const b = cu[j];
  for (let r = 0; r <= b; r++) {
   const s = off[j] + r;
   if (r < b) t1[s] = s + 1;
   if (!r) t0[s] = off[j];
   else if (r === b) t0[s] = off[j + 1] } }
 t0[off[k]] = off[k]; acc[off[k]] = 1;
 if (k > 0) acc[off[k - 1] + cu[k - 1]] = 1;
 return { S, t0, t1, acc, cu } }
let NV = true;
function lDP(cells, n, m) {
 ens(n, m.S);
 const S = m.S, t0 = m.t0, t1 = m.t1, acc = m.acc;
 let aL = 0;
 fC[0] = 1; av[aL++] = 0; of[0] = 0; of[1] = aL;
 for (let p=0;p<n;p++) {
  const kn=cells[p],b2=p*S,nb=(p+1)*S,a0=of[p],aEnd=of[p+1];
  let nL=0;
  if (kn===1) {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],ns=t1[s];
    if (ns>=0) {
     if (!nx[ns]) { nx[ns]=1;av[aL+nL++]=ns;fC[nb+ns]=0 }
     const v=fC[nb+ns]+fC[b2+s];fC[nb+ns]=v>CAP?CAP:v } }
  } else if (!kn) {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],ns=t0[s];
    if (ns>=0) {
     if (!nx[ns]) { nx[ns]=1;av[aL+nL++]=ns;fC[nb+ns]=0 }
     const v=fC[nb+ns]+fC[b2+s];fC[nb+ns]=v>CAP?CAP:v } }
  } else {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],c=fC[b2+s];
    const ns1=t1[s];
    if (ns1>=0) {
     if (!nx[ns1]) { nx[ns1]=1;av[aL+nL++]=ns1;fC[nb+ns1]=0 }
     const v=fC[nb+ns1]+c;fC[nb+ns1]=v>CAP?CAP:v }
    const ns0=t0[s];
    if (ns0>=0) {
     if (!nx[ns0]) { nx[ns0]=1;av[aL+nL++]=ns0;fC[nb+ns0]=0 }
     const v=fC[nb+ns0]+c;fC[nb+ns0]=v>CAP?CAP:v } } }
  for (let ai=aL;ai<aL+nL;ai++) nx[av[ai]]=0;
  aL+=nL;of[p+2]=aL }
 const eb=n*S;
 for (let ai=of[n];ai<of[n+1];ai++) { const s=av[ai];bC[eb+s]=acc[s]?1:0 }
 for (let p=n-1;p>=0;p--) {
  const kn=cells[p],b2=p*S,nb=(p+1)*S,a0=of[p],aEnd=of[p+1];
  let canF=0,canE=0,fc=0;
  if (kn===1) {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],ns=t1[s],bv=ns>=0?bC[nb+ns]:0;
    bC[b2+s]=bv;
    if (bv>0) { canF=1;fc+=fC[b2+s]*bv } }
  } else if (!kn) {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],ns=t0[s],bv=ns>=0?bC[nb+ns]:0;
    bC[b2+s]=bv;
    if (bv>0) canE=1 }
  } else {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=av[ai],ns1=t1[s],bv1=ns1>=0?bC[nb+ns1]:0,ns0=t0[s],bv0=ns0>=0?bC[nb+ns0]:0,cnt=bv1+bv0;
    bC[b2+s]=cnt>CAP?CAP:cnt;
    if (bv1>0) { canF=1;fc+=fC[b2+s]*bv1 }
    if (bv0>0) canE=1 } }
  cF[p]=canF;cE[p]=canE;fl[p]=fc>CAP?CAP:fc }
 return bC[0] }
const mkP = (W, H, rowClues, colClues) => ({ W, H, N: W * H, rM: rowClues.map(mkM), cM: colClues.map(mkM), nl: H + W, lc: Array(H + W).fill(null) });
function mkS(P) {
 const N = P.N, nl = P.nl;
 return {
  ac: 0, cl: 0, bu: 1 / 0, du: 1 / 0, un: N,
  g: new I8(N).fill(-1), lt: new F64(nl), lu: new I32(nl), rf: new F64(N), cf: new F64(N),
  rm: new F64(N), cm: new F64(N), be: new F64(N),
  rs: new I32(N).fill(-1), rc: Array(N).fill(null), dc: new U8(N), ao: new I32(N).fill(-1), bo: new I32(N), dl: new I16(N) }; }
function clS(st, li) {
 return {
  ac: st.ac, cl: st.cl, bu: st.bu, du: st.du, un: st.un,
  g: st.g.slice(), lt: st.lt.slice(), lu: st.lu.slice(), rf: st.rf.slice(), cf: st.cf.slice(),
  rm: li ? st.rm : st.rm.slice(), cm: li ? st.cm : st.cm.slice(), be: li ? st.be : st.be.slice(),
  rs: st.rs.slice(), rc: st.rc.slice(), dc: st.dc.slice(), ao: st.ao.slice(), bo: st.bo.slice(), dl: st.dl.slice() } }
const C0 = (s) => clS(s, 0), C1 = (s) => clS(s, 1);
const wkOf = (lm) => ({ w: 0, lm });
const PA1 = { ta: 12, bk: 100, dp: 0.2, rd: 150, ri: 0.05 }, PA2 = { ta: 12, bk: 100, dp: 0.5, rd: 50, ri: 0.05 };
const PA3 = { dp: 0.5, rd: 50, ri: 0.05, pc: 3e4 }, PA4 = { dp: 0.5, rd: 40, ri: 0.05 };
function sL(st,P,lid,wk,push) {
 const W=P.W,H=P.H,isR=lid<H,idx=isR?lid:lid-H,m=isR?P.rM[idx]:P.cM[idx],n=isR?W:H;
 wk.w+=n*m.S;
 if (wk.w>wk.lm) throw B;
 ens(n,m.S);
 const g=st.g;
 let ce;
 if (isR) ce=g.subarray(idx*W,idx*W+n);
 else { for (let p=0;p<n;p++) sc[p]=g[p*W+idx];ce=sc }
 const tt=lDP(ce,n,m);
 if (!tt) return -1;
 st.lt[lid]=tt;
 let cg=0,left=0;
 for (let p=0;p<n;p++) {
  const ci=isR?idx*W+p:p*W+idx;
  if (isR) st.rf[ci]=fl[p];else st.cf[ci]=fl[p];
  sd[p]=-1;
  if (g[ci]>=0) continue;
  if (cF[p]&&!cE[p]) { sd[p]=1;cg++ }
  else if (cE[p]&&!cF[p]) { sd[p]=0;cg++ }
  else left++ }
 st.lu[lid]=left;
 if (!cg) return 0;
 let ks=null;
 for (let p=0;p<n;p++) {
  const ci=isR?idx*W+p:p*W+idx;
  if (g[ci]>=0) { if (!ks) ks=[];ks.push(ci) } }
 for (let p=0;p<n;p++) {
  if (sd[p]<0) continue;
  const ci=isR?idx*W+p:p*W+idx;
  g[ci]=sd[p];
  st.rs[ci]=lid;st.dc[ci]=0;st.rc[ci]=ks;
  st.bo[st.ac]=ci;st.ao[ci]=st.ac++;st.dl[ci]=st.cl;st.un--;
  push(isR?H+p:p) }
 return cg }
let sI = new U8(0), sM = new U8(0), lpc = [];
function prop(st, P, se2, wk, sc2) {
 const cap = sc2 ?? 1 / 0;
 if (sI.length < P.nl) sI = new U8(P.nl);
 const inq = sI; inq.fill(0, 0, P.nl);
 if (sM.length < P.nl) sM = new U8(P.nl);
 const mk2 = sM; mk2.fill(0, 0, P.nl);
 const q = [];
 let hd2 = 0, chg;
 const pr = st.pr;
 if (pr) {
  se2 = pr.q; chg = pr.c.slice();
  for (const c of chg) mk2[c] = 1;
  st.pr = null;
 } else chg = [];
 const push = (id) => {
  if (!mk2[id]) { mk2[id] = 1; chg.push(id) }
  if (!inq[id]) { inq[id] = 1; q.push(id) } };
 for (const s of se2) push(s);
 let sv3 = 0, curL = -1;
 try {
  while (hd2 < q.length) {
   const lid = q[hd2++];
   curL = lid; inq[lid] = 0;
   if (sv3 >= cap && st.un > 0) { lpc = chg; return 1 }
   sv3++;
   const r = sL(st, P, lid, wk, push);
   if (r > 0 && !mk2[lid]) { mk2[lid] = 1; chg.push(lid) }
   if (r < 0) { wk.cx = lid; lpc = chg; return 0 } }
 } catch (e) {
  if (e === B) {
   const rem = [curL];
   for (let i = hd2; i < q.length; i++) rem.push(q[i]);
   st.pr = { q: rem, c: chg } }
  throw e }
 lpc = chg;
 return !st.un ? 2 : 1 }
const aL = (P) => [...Array(P.nl).keys()];
function srtL(st, P) {
 const ls2 = [];
 for (let l = 0; l < P.nl; l++) if (st.lu[l] > 0) ls2.push(l);
 return ls2.sort((a, b) => (st.lt[a] - st.lt[b]) || (a - b)); }
function topC(st, P, nL, cap) {
 const ls2 = srtL(st, P), seen = new Set(), out = [], W = P.W, H = P.H, g = st.g;
 for (const l of ls2.slice(0, nL)) {
  const isR = l < H, idx = isR ? l : l - H, n = isR ? W : H;
  for (let p = 0; p < n; p++) {
   const ci = isR ? idx * W + p : p * W + idx;
   if (g[ci] < 0 && !seen.has(ci)) { seen.add(ci); out.push(ci); } } }
 return cap ? out.slice(0, cap) : out; }
function cAn(st, P, sl, ngs) {
 const N = new Map(), dl = st.dl, dc = st.dc, ao = st.ao, g = st.g, rc = st.rc, rs = st.rs;
 for (const [ci, v] of sl) N.set(ci, v);
 const rL = (ci) => {
  if (rc[ci]) {
   const rcs = rc[ci], out = [];
   for (let i = 0; i < rcs.length; i++) out.push(rcs[i], g[rcs[i]]);
   return out }
  if (rs[ci] <= -2 && ngs) {
   const ng = ngs[-rs[ci] - 2];
   if (ng) {
    const out = [];
    for (let i = 0; i < ng.length; i++) if (ng[i][0] !== ci) out.push(ng[i][0], ng[i][1]);
    return out } } };
 const cis = [], vals = [];
 for (let iter = 0; iter < 1e4; iter++) {
  cis.length = 0; vals.length = 0;
  let mxL = -1;
  for (const [ci, v] of N) {
   cis.push(ci); vals.push(v);
   if (dl[ci] > mxL) mxL = dl[ci] }
  let atN = 0, atCi = -1, bCi = -1, bAo = -1, bRl = null, bkL = 0;
  for (let i = 0; i < cis.length; i++) {
   const ci = cis[i], lv = dl[ci];
   if (lv === mxL) {
    atN++; atCi = ci;
    if (!dc[ci] && ao[ci] > bAo) {
     const rl = rL(ci);
     if (rl) { bCi = ci; bAo = ao[ci]; bRl = rl } }
   } else if (lv > bkL) bkL = lv }
  if (atN <= 1) {
   const lt2 = [];
   for (let i = 0; i < cis.length; i++) lt2.push([cis[i], vals[i]]);
   return { lt2, uc: atN === 1 ? atCi : -1, bk: bkL } }
  if (bCi >= 0) {
   N.delete(bCi);
   for (let i = 0; i < bRl.length; i += 2) if (bRl[i] !== bCi) N.set(bRl[i], bRl[i + 1]);
   continue }
  const lt2 = [];
  for (let i = 0; i < cis.length; i++) lt2.push([cis[i], vals[i]]);
  return { lt2, uc: atCi, bk: mx(bkL, mxL - 1) } }
 return { lt2: [...N.entries()], uc: -1, bk: 0 } }
function lKL(st, P, lid) {
 const W = P.W, H = P.H, g = st.g, isR = lid < H, idx = isR ? lid : lid - H, n = isR ? W : H, out = [];
 for (let p = 0; p < n; p++) {
  const ci = isR ? idx * W + p : p * W + idx;
  if (g[ci] >= 0) out.push([ci, g[ci]]) }
 return out }
let cS2 = null;
function cnd(st, P, at) {
 const ls2 = srtL(st, P), N = P.N, W = P.W, H = P.H, g = st.g, lt = st.lt, rf = st.rf, cf = st.cf, be = st.be;
 if (!cS2 || cS2.N !== N) cS2 = { N, seen: new U8(N), ci: new I32(512), p: new F64(512), key: new F64(512), dev: new F64(512), bel: new F64(512), ord: new I32(512) };
 const scr = cS2, seen = scr.seen;
 let cnt = 0;
 const take = mn(4, ls2.length);
 for (let li = 0; li < take; li++) {
  const l = ls2[li], isR = l < H, idx = isR ? l : l - H, n = isR ? W : H;
  for (let p = 0; p < n; p++) {
   const ci = isR ? idx * W + p : p * W + idx;
   if (g[ci] >= 0 || seen[ci]) continue;
   seen[ci] = 1;
   const row = ci / W | 0, col = ci % W, rt = lt[row], ct = lt[H + col];
   const pr = rt > 0 ? rf[ci] / rt : 0.5, pc = ct > 0 ? cf[ci] / ct : 0.5;
   let pF = (pr + pc) / 2;
   pF = pF < 0 ? 0 : pF > 1 ? 1 : pF;
   let dev = ab(pF - 0.5);
   if (at > 0) dev += ((((ci * 2654435761 + at * 40503) >>> 0) % 1e3) / 1e3) * 0.08;
   scr.ci[cnt] = ci; scr.p[cnt] = pF; scr.key[cnt] = mn(rt, ct); scr.dev[cnt] = dev; scr.bel[cnt] = be[ci];
   scr.ord[cnt] = cnt; cnt++ } }
 for (let i = 0; i < cnt; i++) seen[scr.ci[i]] = 0;
 const ord = Array.from(scr.ord.subarray(0, cnt));
 ord.sort((a, b) => (ab(scr.bel[b]) - ab(scr.bel[a])) || (scr.key[a] - scr.key[b]) || (scr.dev[a] - scr.dev[b]) || (scr.ci[a] - scr.ci[b]));
 const out = [], lim = mn(8, cnt);
 for (let i = 0; i < lim; i++) {
  const j = ord[i];
  out.push({ ci: scr.ci[j], p: scr.p[j], bel: scr.bel[j] }) }
 return out }
const pr2 = (st, P, ci, wk, cap) => prop(st, P, [ci / P.W | 0, P.H + (ci % P.W)], wk, cap);
function prb(st, P, ci, wk) {
 const ou = {};
 for (const v of [1, 0]) {
  const ch = C1(st);
  ch.g[ci] = v; ch.un--;
  const r = pr2(ch, P, ci, wk, 400);
  ou[v] = { ct: !r, so: r === 2, det: st.un - ch.un, ch } }
 return ou }
function dfs(st, P, se2, ds, at, wk, T) {
 T.nd++;
 let r = prop(st, P, se2, wk);
 if (!r) return; if (r === 2) return st;
 for (;;) {
  const cs2 = cnd(st, P, at);
  if (!cs2.length) return;
  let bt3 = null, fo = null;
  for (const cd of cs2) {
   const pr = prb(st, P, cd.ci, wk);
   if (pr[1].ct && pr[0].ct) return;
   if (pr[1].ct || pr[0].ct) { fo = { ci: cd.ci, v: pr[1].ct ? 0 : 1 }; break }
   if (pr[1].so) return pr[1].ch;
   if (pr[0].so) return pr[0].ch;
   const sr = pr[1].det + pr[0].det + 3 * mn(pr[1].det, pr[0].det) + ab(cd.bel), pref = ab(cd.bel) > 2 ? (cd.bel >= 0 ? 1 : 0) : ((pr[1].det + cd.p * 8) >= (pr[0].det + (1 - cd.p) * 8) ? 1 : 0);
   if (!bt3 || sr > bt3.sr) bt3 = { ci: cd.ci, pref, sr } }
  if (fo) {
   st.g[fo.ci] = fo.v; st.un--;
   r = pr2(st, P, fo.ci, wk);
   if (!r) return; if (r === 2) return st;
   continue }
  const row = bt3.ci / P.W | 0, col = bt3.ci % P.W;
  for (const [v, ct3] of [[bt3.pref, 0], [1 - bt3.pref, 1]]) {
   if (ct3 > ds) continue;
   const ch = C1(st);
   ch.g[bt3.ci] = v; ch.un--;
   const res = dfs(ch, P, [row, P.H + col], ds - ct3, at, wk, T);
   if (res) return res }
  return } }
let bF = new F64(0), bB = new F64(0), bA = new I32(0), bO = new I32(0), bN = new U8(0), bU = new F64(256);
const bL = new F64(256), bK = new I8(256), bP = new F64(256), bW = new F64(256);
function lMg(m, llr, kc, n, outP, wk, P, lid) {
 wk.w += n * m.S;
 if (wk.w > wk.lm) throw B;
 if (P) {
  const ent = P.lc[lid];
  if (ent && ent.md === NV) {
   let hit = true;
   for (let p = 0; p < n; p++) if (ent.llr[p] !== llr[p] || ent.kn[p] !== kc[p]) { hit = false; break }
   if (hit) { if (ent.ok) outP.set(ent.out.subarray(0, n)); return ent.ok } } }
 const ok = lMgX(m, llr, kc, n, outP);
 if (P) {
  let ent = P.lc[lid];
  if (!ent) { ent = { md: NV, ok, llr: new F64(n), kn: new I8(n), out: new F64(n) }; P.lc[lid] = ent }
  ent.md = NV; ent.ok = ok;
  ent.llr.set(llr.subarray(0, n)); ent.kn.set(kc.subarray(0, n));
  if (ok) ent.out.set(outP.subarray(0, n)) }
 return ok }
function lMgX(m, llr, kc, n, outP) {
 const S = m.S, t0 = m.t0, t1 = m.t1, acc = m.acc, nd2 = (n + 1) * S;
 if (bF.length < nd2 || bO.length < n + 2 || bN.length < S || bU.length < n) {
  bF = new F64(nd2); bB = new F64(nd2); bA = new I32(nd2);
  bO = new I32(n + 2); bN = new U8(S); bU = new F64(n) }
 const F = bF, Bv = bB, act = bA, aOf = bO, iNx = bN, out = bU;
 for (let p = 0; p < n; p++) bW[p] = !kc[p] ? 0 : ex(mx(-30, mn(30, llr[p])));
 let aL = 0;
 F[0] = 1; act[aL++] = 0; aOf[0] = 0; aOf[1] = aL;
 for (let p=0;p<n;p++) {
  const w1=bW[p],b2=p*S,nb=(p+1)*S,a0=aOf[p],aEnd=aOf[p+1];
  let nL=0;
  if (kc[p]>=0) {
   const tt=kc[p]===1?t1:t0,w=kc[p]===1?w1:1;
   for (let ai=a0;ai<aEnd;ai++) {
    const s=act[ai],f=F[b2+s];
    if (!f) continue;
    const ns=tt[s];
    if (ns>=0) {
     if (!iNx[ns]) { iNx[ns]=1;act[aL+nL++]=ns;F[nb+ns]=0 }
     F[nb+ns]+=f*w } }
  } else {
   for (let ai=a0;ai<aEnd;ai++) {
    const s=act[ai],f=F[b2+s];
    if (!f) continue;
    const ns1=t1[s];
    if (ns1>=0) {
     if (!iNx[ns1]) { iNx[ns1]=1;act[aL+nL++]=ns1;F[nb+ns1]=0 }
     F[nb+ns1]+=f*w1 }
    const ns0=t0[s];
    if (ns0>=0) {
     if (!iNx[ns0]) { iNx[ns0]=1;act[aL+nL++]=ns0;F[nb+ns0]=0 }
     F[nb+ns0]+=f } } }
  if (NV) {
   let wp = aL;
   for (let s = 0; s < S; s++) if (iNx[s]) { iNx[s] = 0; act[wp++] = s } }
  let sum = 0;
  if (NV) for (let ai = aL; ai < aL + nL; ai++) sum += F[nb + act[ai]];
  else for (let ai = aL; ai < aL + nL; ai++) { iNx[act[ai]] = 0; sum += F[nb + act[ai]] }
  if (!sum) return false;
  for (let ai = aL; ai < aL + nL; ai++) F[nb + act[ai]] /= sum;
  aL += nL; aOf[p + 2] = aL }
 if (NV) for (let s = 0; s < S; s++) Bv[n * S + s] = acc[s];
 else for (let ai = aOf[n]; ai < aOf[n + 1]; ai++) { const s = act[ai]; Bv[n * S + s] = acc[s] }
 for (let p=n-1;p>=0;p--) {
  const w1=bW[p],b2=p*S,nb=(p+1)*S,a0=aOf[p],a1=aOf[p+1],a2=aOf[p+2];
  if (!NV) for (let ai=a1;ai<a2;ai++) iNx[act[ai]]=1;
  let sum=0;
  if (NV) {
   if (kc[p]>=0) {
    const tt=kc[p]===1?t1:t0,w=kc[p]===1?w1:1;
    for (let s=0;s<S;s++) {
     const ns=tt[s],v=ns>=0?w*Bv[nb+ns]:0;
     Bv[b2+s]=v;sum+=v }
   } else {
    for (let s=0;s<S;s++) {
     let v=0;const ns1=t1[s];
     if (ns1>=0) v+=w1*Bv[nb+ns1];
     const ns0=t0[s];
     if (ns0>=0) v+=Bv[nb+ns0];
     Bv[b2+s]=v;sum+=v } }
  } else {
   if (kc[p]>=0) {
    const tt=kc[p]===1?t1:t0,w=kc[p]===1?w1:1;
    for (let ai=a0;ai<a1;ai++) {
     const s=act[ai],ns=tt[s],v=ns>=0&&iNx[ns]?w*Bv[nb+ns]:0;
     Bv[b2+s]=v;sum+=v }
   } else {
    for (let ai=a0;ai<a1;ai++) {
     const s=act[ai];
     let v=0;const ns1=t1[s];
     if (ns1>=0&&iNx[ns1]) v+=w1*Bv[nb+ns1];
     const ns0=t0[s];
     if (ns0>=0&&iNx[ns0]) v+=Bv[nb+ns0];
     Bv[b2+s]=v;sum+=v } } }
  if (!sum) {
   if (!NV) for (let ai=a1;ai<a2;ai++) iNx[act[ai]]=0;
   return false }
  if (NV) for (let s=0;s<S;s++) Bv[b2+s]/=sum;
  else for (let ai=a0;ai<a1;ai++) Bv[b2+act[ai]]/=sum;
  if (kc[p]<0) {
   let m1=0,m0=0;
   if (NV) {
    for (let ai=a0;ai<a1;ai++) {
     const s=act[ai],f=F[b2+s];
     if (!f) continue;
     const ns1=t1[s];
     if (ns1>=0) m1+=f*w1*Bv[nb+ns1];
     const ns0=t0[s];
     if (ns0>=0) m0+=f*Bv[nb+ns0] }
   } else {
    for (let ai=a0;ai<a1;ai++) {
     const s=act[ai],f=F[b2+s];
     if (!f) continue;
     const ns1=t1[s];
     if (ns1>=0&&iNx[ns1]) m1+=f*w1*Bv[nb+ns1];
     const ns0=t0[s];
     if (ns0>=0&&iNx[ns0]) m0+=f*Bv[nb+ns0] } }
   out[p]=!(m1+m0)?0.5:m1/(m1+m0) }
  if (!NV) for (let ai=a1;ai<a2;ai++) iNx[act[ai]]=0 }
 for (let p=0;p<n;p++) if (kc[p]>=0) out[p]=kc[p];
 outP.set(out.subarray(0,n));
 return true }
const belOf = (st, P) => { for (let ci = 0; ci < P.N; ci++) st.be[ci] = st.rm[ci] + st.cm[ci]; };
function bpR(st, P, wk, pa) {
 const damp = pa.dp, rounds = pa.rn ?? pa.rd, ri = pa.ri || 0, key = `${damp}/${rounds}/${ri}`;
 const g = st.g, be = st.be, W = P.W, H = P.H, rm = st.rm, cm = st.cm;
 let round = 0, idx = 0, mxD = 0;
 if (st.brs && st.brs.key === key) { round = st.brs.rn2; idx = st.brs.idx; mxD = st.brs.mD; st.brs = null; }
 try {
  for (; round < rounds; round++) {
   for (let l = idx; l < P.nl; l++) {
    idx = l;
    const isR = l < H, li = isR ? l : l - H, n = isR ? W : H;
    let llr, kc;
    if (isR) { llr = cm.subarray(li * W, li * W + n); kc = g.subarray(li * W, li * W + n) }
    else { for (let p = 0; p < n; p++) { const ci = p * W + li; bL[p] = rm[ci]; bK[p] = g[ci] } llr = bL; kc = bK }
    lMg(isR ? P.rM[li] : P.cM[li], llr, kc, n, bP, wk, P, l);
    if (isR) {
     const base = li * W;
     for (let p = 0; p < n; p++) {
      const ci = base + p;
      if (g[ci] >= 0) continue;
      const pr = mn(1 - 1e-12, mx(1e-12, bP[p])), out = lg(pr / (1 - pr)) - cm[ci] + ri * be[ci], nv = mx(-25, mn(25, (1 - damp) * out + damp * rm[ci])), d = ab(nv - rm[ci]);
      if (d > mxD) mxD = d;
      rm[ci] = nv } }
    else {
     for (let p = 0; p < n; p++) {
      const ci = p * W + li;
      if (g[ci] >= 0) continue;
      const pr = mn(1 - 1e-12, mx(1e-12, bP[p])), out = lg(pr / (1 - pr)) - rm[ci] + ri * be[ci], nv = mx(-25, mn(25, (1 - damp) * out + damp * cm[ci])), d = ab(nv - cm[ci]);
      if (d > mxD) mxD = d;
      cm[ci] = nv } } }
   belOf(st, P); idx = 0;
   const md = mxD; mxD = 0;
   if (md < 0.02) break }
 } catch (e) {
  if (e === B) st.brs = { key, rn2: round, idx, mD: mxD };
  throw e } }
function bpF(st, P, wk, sl2, maxU) {
 const damp = 0.5, inq = new U8(P.nl);
 let qu, up = 0, hd2 = 0;
 if (st.bs) {
  qu = st.bs.qu; hd2 = st.bs.head; up = st.bs.up;
  for (let i = hd2; i < qu.length; i++) inq[qu[i]] = 1;
  st.bs = null;
 } else {
  qu = [];
  for (const l of sl2) if (!inq[l]) { inq[l] = 1; qu.push(l) } }
 const g = st.g, W = P.W, H = P.H, rm = st.rm, cm = st.cm;
 while (hd2 < qu.length && up < maxU) {
  const l = qu[hd2++];
  inq[l] = 0; up++;
  const isR = l < H, idx = isR ? l : l - H, n = isR ? W : H;
  let llr, kc;
  if (isR) { llr = cm.subarray(idx * W, idx * W + n); kc = g.subarray(idx * W, idx * W + n) }
  else { for (let p = 0; p < n; p++) { const ci = p * W + idx; bL[p] = rm[ci]; bK[p] = g[ci] } llr = bL; kc = bK }
  try { lMg(isR ? P.rM[idx] : P.cM[idx], llr, kc, n, bP, wk, P, l) }
  catch (e) {
   if (e === B) st.bs = { qu, head: hd2 - 1, up: up - 1 };
   throw e }
  if (isR) {
   const base = idx * W;
   for (let p = 0; p < n; p++) {
    const ci = base + p;
    if (g[ci] >= 0) continue;
    const pr = mn(1 - 1e-12, mx(1e-12, bP[p])), old = rm[ci], nv = mx(-25, mn(25, (1 - damp) * (lg(pr / (1 - pr)) - cm[ci]) + damp * old));
    rm[ci] = nv;
    if (ab(nv - old) > 0.02 && !inq[H + p]) { inq[H + p] = 1; qu.push(H + p) } } }
  else {
   for (let p = 0; p < n; p++) {
    const ci = p * W + idx;
    if (g[ci] >= 0) continue;
    const pr = mn(1 - 1e-12, mx(1e-12, bP[p])), old = cm[ci], nv = mx(-25, mn(25, (1 - damp) * (lg(pr / (1 - pr)) - rm[ci]) + damp * old));
    cm[ci] = nv;
    if (ab(nv - old) > 0.02 && !inq[p]) { inq[p] = 1; qu.push(p) } } } }
 belOf(st, P) }
function clueOf(get, n) {
 const out = [];
 let run = 0;
 for (let i = 0; i < n; i++) {
  if (get(i) === 1) run++;
  else if (run > 0) { out.push(run); run = 0; } }
 if (run > 0) out.push(run);
 return out; }
const sameC = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
function vL(st, P) {
 const bad = new U8(P.nl), g = st.g, be = st.be, W = P.W, H = P.H;
 const val = (ci) => g[ci] >= 0 ? g[ci] : (be[ci] >= 0 ? 1 : 0);
 for (let y = 0; y < H; y++) if (!sameC(clueOf((x) => val(y * W + x), W), P.rM[y].cu)) bad[y] = 1;
 for (let x = 0; x < W; x++) if (!sameC(clueOf((y) => val(y * W + x), H), P.cM[x].cu)) bad[H + x] = 1;
 return bad; }
function bOC(st, P, ci, fv, wk, pa, T, dep, nf) {
 const fn = nf || sNBP, row = ci / P.W | 0, col = ci % P.W;
 for (const v of [fv, 1 - fv]) {
  const ch = C0(st);
  ch.g[ci] = v; ch.un--;
  const res = fn(ch, P, [row, P.H + col], wk, pa, T, dep + 1);
  if (res) return res; } }
const nB = (st, T) => { if (st.un < T.mu) { T.mu = st.un; T.bs = C0(st); } };
function pS(ce, P, cx) {
 let pool = ce;
 if (cx >= 0) {
  const inL = ce.filter((b) => cx < P.H ? (b.ci / P.W | 0) === cx : (b.ci % P.W) === cx - P.H);
  if (inL.length > 0) pool = inL; }
 let best = pool[0];
 for (const b of pool) if (ab(b.t) < ab(best.t)) best = b;
 return best; }
function tBD(st, P, wk, T) {
 const sL2 = wk.lm;
 wk.lm = mn(sL2, wk.w + mx(6e6, P.N * 35e3));
 try {
  const res = dfs(C0(st), P, [], 1e9, 0, wk, T);
  wk.lm = sL2;
  return res ? { kd: 2, st2: res } : { kd: 0 };
 } catch (e) {
  wk.lm = sL2;
  if (e !== B) throw e;
  if (wk.w >= sL2) throw B;
  return { kd: 1 }; } }
const wLim = (wk, add, fn, onErr) => {
 const sL2 = wk.lm;
 wk.lm = mn(sL2, wk.w + add);
 try { const r = fn(); wk.lm = sL2; return r }
 catch (e) { wk.lm = sL2; if (wk.w >= sL2) throw e; return typeof onErr === 'function' ? onErr() : onErr } };
function sNBP(st, P, se2, wk, pa, T, dep) {
 T.nd++;
 if (!dep && st.bd && st.bd.br) {
  const br = st.bd.br;
  st.bd = null;
  try { return bOC(br.pre, P, br.ci, br.v, wk, pa, T, dep) }
  catch (e) { if (e === B) st.bd = { br }; throw e } }
 const r = prop(st, P, se2, wk);
 if (!r) return; if (r === 2) return st;
 nB(st, T);
 if (st.un <= 80) return dfs(st, P, [], 1e9, 0, wk, T);
 let lDU = 1 / 0, iS = 0;
 if (!dep && st.bd) { iS = st.bd.it; lDU = st.bd.lD; st.bd = null }
 for (let iter = iS; iter < 80; iter++) {
  try {
   bpR(st, P, wk, !iter && !dep ? pa : { ...pa, rn: 20 });
   if (st.un <= 600 && st.un < lDU - 40) {
    lDU = st.un;
    const t = tBD(st, P, wk, T);
    if (t.kd === 2) return t.st2; if (!t.kd) return }
   const bad = vL(st, P), cd2 = [], W = P.W, H = P.H, g = st.g, be = st.be;
   for (let ci = 0; ci < P.N; ci++) {
    if (g[ci] >= 0) continue;
    const row = ci / W | 0, col = ci % W;
    if (ab(be[ci]) >= pa.ta && !bad[row] && !bad[H + col]) cd2.push({ ci, t: be[ci] }) }
   cd2.sort((a, b) => (ab(b.t) - ab(a.t)) || (a.ci - b.ci));
   const bt2 = cd2.slice(0, pa.bk);
   if (!bt2.length) break;
   const pre = C0(st), ss = new Set();
   for (const b of bt2) {
    g[b.ci] = b.t >= 0 ? 1 : 0; st.un--;
    ss.add(b.ci / W | 0); ss.add(H + (b.ci % W)); }
   const r2 = prop(st, P, [...ss], wk);
   if (r2 === 2) return st;
   if (!r2) {
    const c = pS(bt2, P, wk.cx ?? -1), br = { pre, ci: c.ci, v: c.t >= 0 ? 0 : 1 };
    try { return bOC(br.pre, P, br.ci, br.v, wk, pa, T, dep) }
    catch (e) { if (!dep && e === B) st.bd = { br }; throw e } }
   nB(st, T);
   if (st.un <= 80) return dfs(st, P, [], 1e9, 0, wk, T);
  } catch (e) {
   if (!dep && e === B && !st.bd) st.bd = { it: iter, lD: lDU };
   throw e } }
 let bc = -1, bt = -1;
 const g2 = st.g, be2 = st.be;
 for (let ci = 0; ci < P.N; ci++) {
  if (g2[ci] >= 0) continue;
  const a = ab(be2[ci]);
  if (a > bt) { bt = a; bc = ci } }
 if (bc < 0) return;
 const br = { pre: st, ci: bc, v: be2[bc] >= 0 ? 1 : 0 };
 try { return bOC(br.pre, P, br.ci, br.v, wk, pa, T, dep) }
 catch (e) { if (!dep && e === B) st.bd = { br }; throw e } }
function laP(st, P, ci, v, wk, pc) {
 const ch = C1(st);
 ch.g[ci] = v; ch.un--;
 return wLim(wk, pc, () => ({ r: pr2(ch, P, ci, wk), unk: ch.un }), () => ({ r: 3, unk: ch.un })); }
function laD(st, P, wk, T) {
 return wLim(wk, 6e7, () => dfs(C0(st), P, [], 1e9, 0, wk, T), null); }
function sNLA(st, P, se2, wk, pa, T, dep) {
 T.nd++;
 if (dep > 600) return;
 const r = prop(st, P, se2, wk);
 if (!r) return; if (r === 2) return st;
 nB(st, T);
 const bp10 = { dp: pa.dp, rn: 10, ri: pa.ri };
 if (!dep) {
  st.rm.fill(0); st.cm.fill(0); st.be.fill(0); st.bu = 1 / 0;
  bpR(st, P, wk, bp10) }
 if (st.un <= 80) return laD(st, P, wk, T);
 if (!(T.nd % 20)) bpR(st, P, wk, bp10);
 const pC2 = new Map(), lV = new I32(P.nl), W = P.W, H = P.H, be = st.be;
 let br2 = null;
 for (let rn3 = 0; rn3 < 3; rn3++) {
  const cs2 = topC(st, P, 3, 0), fo = [], sco = [];
  for (const ci of cs2) {
   const row = ci / W | 0, col = ci % W, cc = pC2.get(ci);
   let p0, p1;
   if (cc && (cc.c0 || (cc.rv === lV[row] && cc.cv === lV[H + col]))) p0 = cc.p0;
   else p0 = laP(st, P, ci, 0, wk, pa.pc);
   if (cc && (cc.c1 || (cc.rv === lV[row] && cc.cv === lV[H + col]))) p1 = cc.p1;
   else p1 = laP(st, P, ci, 1, wk, pa.pc);
   pC2.set(ci, { p0, p1, c0: !p0.r, c1: !p1.r, rv: lV[row], cv: lV[H + col] });
   const c0 = !p0.r, c1 = !p1.r;
   if (c0 && c1) return;
   if (c0) fo.push([ci, 1]);
   else if (c1) fo.push([ci, 0]);
   else sco.push({ ci, g0: st.un - p0.unk, g1: st.un - p1.unk }) }
  if (!fo.length) {
   sco.sort((a, b) => (b.g0 * b.g1 + ab(be[b.ci])) - (a.g0 * a.g1 + ab(be[a.ci])));
   br2 = sco[0] || null; break }
  const ss = new Set(), gB = st.g.slice(), g = st.g;
  for (const [ci, v] of fo) {
   if (g[ci] < 0) { g[ci] = v; st.un-- }
   ss.add(ci / W | 0); ss.add(H + (ci % W)) }
  const r2 = prop(st, P, [...ss], wk);
  for (let ci = 0; ci < P.N; ci++) {
   if (g[ci] !== gB[ci]) { lV[ci / W | 0]++; lV[H + (ci % W)]++ } }
  if (!r2) return; if (r2 === 2) return st;
  if (st.un <= 80) return laD(st, P, wk, T);
  if (rn3 === 2) {
   sco.sort((a, b) => (b.g0 * b.g1) - (a.g0 * a.g1));
   br2 = sco[0] || null } }
 if (!br2) return;
 const ci = br2.ci, row = ci / W | 0, col = ci % W;
 const pref = ab(be[ci]) > 2 ? (be[ci] >= 0 ? 1 : 0) : (br2.g1 >= br2.g0 ? 1 : 0);
 for (const v of [pref, 1 - pref]) {
  const ch = C0(st);
  ch.g[ci] = v; ch.un--;
  const res = sNLA(ch, P, [row, H + col], wk, pa, T, dep + 1);
  if (res) return res } }
function sLAE(st0, P, wk, pa, T) {
 const tLim = wk.lm, sW = wk.w, sts = [];
 if (T.bs) sts.push(T.bs); if (T.bcs && T.bcs !== T.bs) sts.push(T.bcs);
 if (!sts.length) sts.push(st0);
 const wdn = (st, ct2) => {
  const cd2 = [], g = st.g, be = st.be, bg = T.bg;
  for (let ci = 0; ci < P.N; ci++) {
   if (g[ci] >= 0 && bg && bg[ci] < 0) cd2.push({ ci, b: ab(be[ci]) }) }
  if (!cd2.length) return; cd2.sort((a, b) => (a.b - b.b) || (a.ci - b.ci));
  const nx2 = C0(st), ss = new Set();
  for (const c of cd2.slice(0, ct2)) {
   nx2.g[c.ci] = -1; nx2.un++;
   ss.add(c.ci / P.W | 0); ss.add(P.H + (c.ci % P.W)) }
  wk.lm = tLim; const r = prop(nx2, P, [...ss], wk);
  return !r ? null : nx2 };
 const phs = [];
 for (const s of sts) phs.push({ st: s, fc2: 0.35 }); for (const s of sts) phs.push({ st: s, wd: 300, fc2: 0.6 });
 for (const s of sts) phs.push({ st: s, wd: 900, fc2: 0.85 });
 phs.push({ st: st0, fc2: 1 }); let cum = 0;
 for (const ph of phs) {
  cum = mx(cum, ph.fc2); let cur = ph.st;
  if (ph.wd) {
   cur = wdn(ph.st, ph.wd);
   if (!cur) continue;
   if (!cur.un) { wk.lm = tLim; return cur } }
  wk.lm = mn(tLim, sW + (tLim - sW) * cum);
  try {
   const res = sNLA(C0(cur), P, [], wk, pa, T, 0); if (res) { wk.lm = tLim; return res }
  } catch (err) { if (wk.w >= tLim) { wk.lm = tLim; throw err } } }
 wk.lm = tLim }
function luby(i) {
 let k = 1;
 while ((1 << k) - 1 < i) k++;
 return i === (1 << k) - 1 ? 1 << (k - 1) : luby(i - (1 << (k - 1)) + 1); }
const nanA = (N) => new F64(N).fill(NaN);
function cCr(P, base) {
 const st = C0(base), N = P.N;
 st.cl = 0;
 return {
  P, base, st, ng: [], nk: new Map(), wa: Array.from({ length: N }, () => []), nw: [],
  ac: new F64(N).fill(1), ph: new I8(N).fill(-1), bp: 1, cn: 0, dn: 0, rt: 0, ld: new I32(N + 1).fill(-1),
  ls: 0, lr: [], se: aL(P), pe: [], di: new Set(aL(P)), csr: 0, ri: 1, gd: false, sv: null, de: false,
  pv: new F64(N), prf: nanA(N), pcf: nanA(N), prt: nanA(N), pct: nanA(N),
  mu: 1 / 0, bs: null, T2: { nd: 0 }, wk: null }; }
function cAs(o, ci, v, id2, rsn, rc) {
 const st = o.st;
 st.g[ci] = v; st.un--;
 st.dc[ci] = id2 ? 1 : 0;
 st.rs[ci] = rsn; st.rc[ci] = rc || null;
 st.bo[st.ac] = ci; st.ao[ci] = st.ac++;
 st.dl[ci] = st.cl; o.ph[ci] = v }
function cUn(o, lv) {
 const P = o.P, st = o.st, se2 = new Set(), un4 = [], g = st.g, dl = st.dl, bo = st.bo;
 o.wk.w += P.N;
 while (st.ac > 0) {
  const ci = bo[st.ac - 1];
  if (dl[ci] <= lv) break;
  st.ac--;
  g[ci] = -1; st.un++; st.dc[ci] = 0; st.rs[ci] = -1; st.rc[ci] = null;
  st.ao[ci] = -1; dl[ci] = 0; un4.push(ci) }
 un4.sort(srt);
 for (const ci of un4) { se2.add(ci / P.W | 0); se2.add(P.H + (ci % P.W)) }
 st.cl = lv;
 return [...se2] }
function cRL(o, ci) {
 const st = o.st;
 if (st.rc[ci]) return st.rc[ci].map((rc) => [rc, st.g[rc]]);
 if (st.rs[ci] <= -2) {
  const ng = o.ng[-st.rs[ci] - 2];
  if (ng) return ng.filter(([nci]) => nci !== ci) } }
function cMn(o, lt2, uc) {
 const st = o.st, set = new Map(lt2), memo = new Map(), dl = st.dl, dc = st.dc;
 const red = (ci, stk) => {
  if (set.has(ci) || !dl[ci]) return true;
  if (memo.has(ci)) return memo.get(ci);
  if (stk.has(ci)) return false;
  if (dc[ci]) { memo.set(ci, false); return false }
  const rl = cRL(o, ci);
  if (!rl) { memo.set(ci, false); return false }
  stk.add(ci);
  let ok = true;
  for (const [rc, rv] of rl) {
   if (set.has(rc) && set.get(rc) === rv) continue;
   if (!red(rc, stk)) { ok = false; break } }
  stk.delete(ci); memo.set(ci, ok);
  return ok };
 for (const [ci] of [...set.entries()]) {
  if (ci === uc || dc[ci]) continue;
  const rl = cRL(o, ci);
  if (!rl) continue;
  let ok = true;
  for (const [rc, rv] of rl) {
   if (set.has(rc) && set.get(rc) === rv) continue;
   if (!red(rc, new Set())) { ok = false; break } }
  if (ok) set.delete(ci) }
 return [...set.entries()] }
function cLn(o, lt2) {
 if (!lt2 || !lt2.length || lt2.length > 1e3) return -1;
 const key = lt2.map(([ci, v]) => ci * 2 + v).sort(srt).join(',');
 if (o.nk.has(key)) return o.nk.get(key);
 const idx = o.ng.length;
 o.nk.set(key, idx);
 const ng = lt2.map((x) => [...x]);
 o.ng.push(ng);
 const wb = ng.length > 1 ? 1 : 0;
 o.nw.push([0, wb]); o.wa[ng[0][0]].push(idx);
 if (wb) o.wa[ng[wb][0]].push(idx);
 return idx }
function cWa(o, ce) {
 const P = o.P, st = o.st, g = st.g, wk = o.wk, qu = [...ce], us = new Set(), W = P.W, H = P.H;
 while (qu.length > 0) {
  const c = qu.pop(), wl = o.wa[c];
  let wr = 0;
  for (let rd = 0; rd < wl.length; rd++) {
   const gi = wl[rd]; wk.w += 2;
   const ng = o.ng[gi], [wa, wb] = o.nw[gi];
   let mp = -1, op = -1;
   if (ng[wa][0] === c) { mp = wa; op = wb }
   else if (ng[wb][0] === c) { mp = wb; op = wa }
   else { wl[wr++] = gi; continue }
   if (g[c] !== ng[mp][1]) { wl[wr++] = gi; continue }
   let moved = false;
   for (let j = 0; j < ng.length; j++) {
    if (j === wa || j === wb) continue;
    const [jci, jv] = ng[j];
    if (g[jci] !== jv) {
     if (mp === wa) o.nw[gi][0] = j; else o.nw[gi][1] = j;
     o.wa[jci].push(gi); moved = true; break } }
   if (moved) continue;
   wl[wr++] = gi;
   const [oci, ov] = ng[op];
   if (g[oci] === ov) return { cf: ng };
   if (g[oci] < 0) {
    cAs(o, oci, 1 - ov, false, -2 - gi, null); qu.push(oci);
    us.add(oci / W | 0); us.add(H + (oci % W)) } }
  wl.length = wr }
 if (wk.w > wk.lm) throw B;
 return { us: [...us] } }
let lvlStamp = new I32(0), lvlEpoch = 0;
function cHC(o, sl) {
 const P = o.P, st = o.st, ac = o.ac, N = P.N; o.cn++; o.csr++;
 if (!st.cl) { o.de = true; return }
 const an = cAn(st, P, sl, o.ng);
 an.lt2 = cMn(o, an.lt2, an.uc);
 o.wk.w += an.lt2.length * 4;
 for (const [ci] of an.lt2) ac[ci] += o.bp; o.bp *= 1.02;
 if (!(o.cn % 1e3)) {
  for (let ci = 0; ci < N; ci++) ac[ci] *= 0.5;
  o.bp *= 0.5 }
 const ngIdx = cLn(o, an.lt2);
 {
  if (lvlStamp.length <= st.cl) lvlStamp = new I32(st.cl + 64);
  lvlEpoch++;
  let lc = 0;
  for (const [ci] of an.lt2) { const lv = st.dl[ci]; if (lvlStamp[lv] !== lvlEpoch) { lvlStamp[lv] = lvlEpoch; lc++ } }
  o.ls += lc; o.lr.push(lc);
  if (o.lr.length > 50) o.lr.shift() }
 const lbdR = o.csr >= 50 && o.lr.length >= 50 && (o.lr.reduce((a, b) => a + b, 0) / 50) > (o.ls / o.cn) * 1.15;
 if (o.csr >= luby(o.ri) * 80 || lbdR) {
  o.ri++; o.rt++; o.csr = 0;
  o.se = cUn(o, 0);
  bpF(st, P, o.wk, aL(P), 1500);
  o.di.clear(); return }
 o.se = cUn(o, an.bk);
 if (an.uc >= 0) {
  const uL = an.lt2.find(([ci]) => ci === an.uc), v = uL ? 1 - uL[1] : 0;
  if (ngIdx >= 0) cAs(o, an.uc, v, false, -2 - ngIdx, null);
  else {
   st.cl = an.bk + 1;
   cAs(o, an.uc, v, true, -1, null); o.ld[st.cl] = an.uc }
  o.pe.push(an.uc); o.se.push(an.uc / P.W | 0, P.H + (an.uc % P.W)) } }
function pCh(st, ci, v) {
 const ch = C1(st);
 ch.g[ci] = v; ch.un--;
 ch.dc[ci] = 1; ch.rs[ci] = -1; ch.rc[ci] = null;
 ch.ao[ci] = ch.ac++; ch.dl[ci] = st.cl + 1;
 ch.cl = st.cl + 1;
 return ch }
function pBoth(st, P, ci, wk, cap) {
 const ou = {};
 for (const v of [0, 1]) {
  const ch = pCh(st, ci, v);
  const rr = pr2(ch, P, ci, wk, cap);
  ou[v] = { r: rr, det: st.un - ch.un, cx: wk.cx, ch };
  if (rr === 2) { ou.sv = ch; break; } }
 return ou; }
const rcOf = (ch, P, cx, ci) => lKL(ch, P, cx).map(([kci]) => kci).filter((kci) => kci !== ci);
const d2 = (o, ci) => { o.pe.push(ci); o.se = [ci / o.P.W | 0, o.P.H + (ci % o.P.W)]; };
const cD = (o, ci, v) => { o.st.cl++; cAs(o, ci, v, true, -1, null); o.ld[o.st.cl] = ci; d2(o, ci); };
const srt = (a, b) => a - b;
function dblL(st, P, ci, wk, ou) {
 const lm2 = new Map();
 for (const v of [0, 1]) {
  let ch, cx;
  if (ou) { ch = ou[v].ch; cx = ou[v].cx }
  else { ch = pCh(st, ci, v); pr2(ch, P, ci, wk); cx = wk.cx }
  rcOf2(ch, P, cx, ci, lm2) }
 return [...lm2.entries(), [ci, 0]] }
function cEx(o, s2, dep) {
 const P = o.P, wk = o.wk;
 for (const ci of topC(s2, P, 3, 6)) {
  const un3 = new Map(); let ok = true;
  for (const v of [0, 1]) {
   const ch = pCh(s2, ci, v), rr = pr2(ch, P, ci, wk);
   if (rr === 2) return;
   if (!rr) rcOf2(ch, P, wk.cx, ci, un3);
   else if (dep < 3) {
    const sub = cEx(o, ch, dep + 1);
    if (!sub) { ok = false; break }
    for (const [kci, kv] of sub) if (kci !== ci) un3.set(kci, kv);
   } else { ok = false; break } }
  if (ok) return [...un3.entries()] } }
const rcOf2 = (ch, P, cx, ci, un3) => { for (const [kci, kv] of lKL(ch, P, cx)) if (kci !== ci) un3.set(kci, kv); };
function cRun(o, wk) {
 if (o.sv) return o.sv;
 if (o.de) return;
 NV = false; o.wk = wk;
 const P = o.P, st = o.st, W = P.W, H = P.H, g = st.g;
 try {
  if (!o.gd) {
   if (!o.gb) { bpF(st, P, wk, aL(P), 12e3); o.gb = true }
   const badOf = (s2) => vL(s2, P).reduce((a, b) => a + b, 0);
   if (badOf(st) > 25 && !o.ao) {
    if (!o.ga) o.ga = C0(o.base);
    const g2 = o.ga;
    bpR(g2, P, wk, { dp: 0.2, rd: 200, ri: 0.1 });
    if (badOf(g2) < badOf(st)) { st.rm = g2.rm; st.cm = g2.cm; st.be = g2.be } }
   o.gd = true }
  while (true) {
   let cl2 = null;
   {
    let qu = o.pe; o.pe = [];
    while (true) {
     const pw = cWa(o, qu); qu = [];
     if (pw.cf) { cl2 = pw.cf; break }
     const ss = new Set(o.se);
     for (const s of pw.us) ss.add(s);
     o.se = [];
     const wm = st.pr ? (o.pw ?? st.ac) : st.ac; o.pw = wm;
     const r = prop(st, P, [...ss], wk);
     for (const l of lpc) o.di.add(l);
     if (r === 2) { o.sv = st; return st }
     if (!r) { cl2 = lKL(st, P, wk.cx); break }
     wk.w += P.N;
     for (let ci = 0; ci < P.N; ci++) if (g[ci] >= 0 && st.ao[ci] >= wm) qu.push(ci);
     if (!qu.length && !pw.us.length) break } }
   if (st.un < o.mu) { o.mu = st.un; o.bs = C0(st) }
   if (cl2) { cHC(o, cl2); if (o.de) return; continue }
   if (!o.id) { o.dn++; o.id = true }
   let dd = false;
   if (st.un <= 45) {
    const sLim = wk.lm; wk.lm = mn(sLim, wk.w + 15e6);
    let dres = null, sHit = false;
    try { dres = dfs(C0(st), P, [], 1e9, 0, wk, o.T2) }
    catch (e) { if (e !== B) throw e; sHit = true }
    wk.lm = sLim;
    if (dres) { o.sv = dres; return dres }
    if (wk.w >= sLim) throw B;
    let hd = false;
    for (let ci = 0; ci < P.N && !hd; ci++) {
     if (g[ci] >= 0) continue;
     const ou = pBoth(st, P, ci, wk);
     if (ou.sv) { o.sv = ou.sv; return ou.sv }
     if (!ou[0].r && !ou[1].r) {
      st.cl++; cAs(o, ci, 0, true, -1, null); cHC(o, dblL(st, P, ci, wk, ou)); hd = true;
     } else if (!ou[0].r || !ou[1].r) {
      const v = !ou[0].r ? 1 : 0;
      cAs(o, ci, v, false, ou[1 - v].cx, rcOf(ou[1 - v].ch, P, ou[1 - v].cx, ci));
      d2(o, ci); hd = true } }
    if (!hd && !sHit) {
     const sl = cEx(o, st, 0);
     if (sl && sl.length > 0) { cHC(o, sl); hd = true } }
    if (!hd && !sHit && st.cl > 0) {
     const pl = [];
     for (let ci = 0; ci < P.N; ci++) if (st.dc[ci] && g[ci] >= 0) pl.push([ci, g[ci]]);
     cHC(o, pl); hd = true }
    if (o.de) return;
    if (hd) dd = true }
   if (!dd && st.un <= 200) {
    let bP2 = null;
    for (const ci of topC(st, P, 4, 10)) {
     const ou = pBoth(st, P, ci, wk, 150);
     if (ou.sv) { o.sv = ou.sv; return ou.sv }
     if (!ou[0].r && !ou[1].r) {
      st.cl++; cAs(o, ci, 0, true, -1, null); cHC(o, dblL(st, P, ci, wk, null)); dd = true; break }
     if (!ou[0].r || !ou[1].r) {
      const v = !ou[0].r ? 1 : 0, ch = pCh(st, ci, 1 - v);
      pr2(ch, P, ci, wk);
      cAs(o, ci, v, false, wk.cx, rcOf(ch, P, wk.cx, ci));
      d2(o, ci); dd = true; break }
     const sr = ou[0].det * ou[1].det + ou[0].det + ou[1].det;
     if (!bP2 || sr > bP2.sr) bP2 = { ci, sr, pref: ou[1].det >= ou[0].det ? 1 : 0 } }
    if (o.de) return;
    if (!dd && bP2) {
     cD(o, bP2.ci, o.ph[bP2.ci] >= 0 ? o.ph[bP2.ci] : bP2.pref);
     dd = true } }
   if (!dd) {
    if (!(o.dn % 3)) { bpF(st,P,wk,[...o.di],36); o.di.clear() }
    let bc=-1,bs=-1;
    const be=st.be,rf=st.rf,cf=st.cf,lt=st.lt,prf=o.prf,pcf=o.pcf,prt=o.prt,pct=o.pct,pv=o.pv,ac=o.ac,ph=o.ph;
    for (let row=0;row<H;row++) {
     const rt=lt[row],rb=row*W;
     for (let col=0;col<W;col++) {
      const ci=rb+col;
      if (g[ci]>=0) continue;
      const ct=lt[H+col];
      let lt4;
      if (prf[ci]===rf[ci]&&pcf[ci]===cf[ci]&&prt[ci]===rt&&pct[ci]===ct) lt4=pv[ci];
      else {
       const pr=rt>0?rf[ci]/rt:0.5,pc=ct>0?cf[ci]/ct:0.5;
       let pf=(pr+pc)/2;
       pf=pf<0.001?0.001:pf>0.999?0.999:pf;
       lt4=mn(4,ab(lg(pf/(1-pf))));
       prf[ci]=rf[ci];pcf[ci]=cf[ci];prt[ci]=rt;pct[ci]=ct;pv[ci]=lt4 }
      const s=ac[ci]*(1+ab(be[ci]))+ab(be[ci])+lt4;
      if (s>bs) { bs=s;bc=ci } } }
    if (bc<0) { o.de=true;return }
    cD(o,bc,ab(be[bc])>3?(be[bc]>=0?1:0):(ph[bc]>=0?ph[bc]:(be[bc]>=0?1:0))) }
   o.id = false }
 } catch (e) {
  if (e !== B) throw e;
  if (st.pr) o.se = st.pr.q;
  return } }
function vG(st, P) {
 if (st.un) return false;
 const g = st.g, W = P.W, H = P.H;
 for (let y = 0; y < H; y++) if (!sameC(clueOf((x) => g[y * W + x], W), P.rM[y].cu)) return false;
 for (let x = 0; x < W; x++) if (!sameC(clueOf((y) => g[y * W + x], H), P.cM[x].cu)) return false;
 return true; }
function sPz(P, T, cw, ph2) {
 const area = P.N, cap = cw ?? area * 22e4;
 if (ph2 === 1 || !T.ba) {
  NV = true;
  const base = mkS(P), w0 = wkOf(1 / 0);
  const r0 = prop(base, P, aL(P), w0);
  T.ba = base; T.sp = w0.w; T.at = 0;
  if (r0 === 2 && vG(base, P)) { T.sv = base; return base; }
  if (!r0) { T.sv = base; return base; }
  if (base.un <= 80) {
   const wk = wkOf(cap);
   try {
    const res = dfs(C0(base), P, [], 1e9, 0, wk, T);
    T.sp += wk.w; T.at = 1;
    if (res && vG(res, P)) { T.sv = res; return res; }
   } catch (e) {
    T.sp += wk.w;
    if (e !== B) throw e; }
   return base; }
  T.bg = base.g.slice();
  const as = C0(base), aw2 = wkOf(cap);
  try { bpR(as, P, aw2, PA4) }
  catch (e) { if (e !== B) throw e }
  T.aw = aw2.w; as.bu = as.un; T.as = as;
  T.bc = vL(as, P).reduce((a, b) => a + b, 0);
  T.cd = cCr(P, base) }
 const base = T.ba;
 let rem = cap;
 const spend = (w) => { T.sp += w; rem -= w };
 const spendE = (wk, fn) => {
  try { const r = fn(); spend(wk.w); return r }
  catch (e) { spend(wk.w); if (e !== B) throw e } };
 if (ph2 === 1 && T.aw) { spend(T.aw); T.aw = 0 }
 const tBatch = (sl3, fr) => {
  if (rem <= 0) return;
  NV = true;
  let sSt;
  if (!fr && T.bst) sSt = T.bst;
  else {
   sSt = C0(T.as);
   if (fr) { sSt.rm.fill(0); sSt.cm.fill(0); sSt.be.fill(0); sSt.bu = 1 / 0 }
   else T.bst = sSt }
  const wk = wkOf(mn(sl3, rem)); T.at++;
  const res = spendE(wk, () => sNBP(sSt, P, [], wk, fr ? PA1 : PA2, T, 0));
  if (res && vG(res, P)) return res;
  if (!fr) { T.bru = sSt.un; T.bh = wk.w >= wk.lm - 1000 } };
 const tCdcl = (sl3, alt) => {
  if (rem <= 0) return;
  NV = false;
  if (alt && !T.ca) { T.ca = cCr(P, T.ba); T.ca.ao = true }
  const wk = wkOf(mn(sl3, rem)); T.at++;
  const res = cRun(alt ? T.ca : T.cd, wk); spend(wk.w);
  if (res && vG(res, P)) return res };
 const tLae = (sl3) => {
  if (rem <= 0) return;
  NV = true;
  if (T.cd.bs && (!T.bs || T.cd.bs.un < T.bs.un)) T.bs = C0(T.cd.bs); if (T.cd.bs) T.bcs = T.cd.bs;
  const wk = wkOf(mn(sl3, rem)); T.at++;
  const res = spendE(wk, () => sLAE(C0(T.as), P, wk, PA3, T));
  if (res && vG(res, P)) return res };
 const done = (res) => { if (res) { T.sv = res; return res; } return; };
 const rm2 = (x, r) => mn(x, mx(0, rem - r)), laeS = () => mn(34e7, flr(rem * 0.9));
 if (ph2 === 1) {
  let r;
  if (T.bc <= 45) {
   r = done(tBatch(2e8, false)); r = r || done(tCdcl(16e7));
   if (!r && T.cd.mu <= 260) {
    r = done(tCdcl(16e7));
    if (!r && T.cd.mu <= 60) r = done(tCdcl(rm2(45e7, 4e7)));
   } else if (!r && T.cd.mu <= 900) r = done(tCdcl(rm2(45e7, 4e7)));
   if (!r && T.bh && T.bru <= 600) r = done(tBatch(2e8, false));
   if (!r && T.cd.mu > 800) r = done(tBatch(rm2(15e7, 8e7), true));
   r = r || done(tLae(laeS())); r = r || done(tCdcl(rem));
  } else {
   r = T.bc > 75 ? done(tBatch(15e7, true)) : done(tBatch(6e7, false));
   r = r || done(tCdcl(24e7));
   if (!r && (T.cd.mu <= 900 || T.cd.mu <= T.ba.un * 0.45)) r = done(tCdcl(26e7));
   if (!r && T.cd.mu <= 260) r = done(tCdcl(rm2(45e7, 2e7)));
   if (!r && T.bc <= 75) r = done(tBatch(rm2(2e8, 1e8), true));
   if (!r && T.bc <= 60) r = done(tCdcl(rm2(2e8, 2e7)));
   r = r || done(tLae(laeS())); r = r || done(tCdcl(rem)); }
  return r || base; }
 let r;
 if (T.cd.mu > 60) {
  r = done(tCdcl(flr(cap * 0.55), 1));
  r = r || done(tLae(flr(cap * 0.25)));
  r = r || done(tCdcl(rem));
  return r || base; }
 r = done(tCdcl(flr(cap * 0.65)));
 r = r || done(tLae(flr(cap * 0.35)));
 r = r || done(tCdcl(rem));
 return r || base; }
function parseP(tx2) {
 const ls2 = tx2.trim().split('\n');
 const [W, H] = whOf(tx2);
 const clue = (l) => {
  const t = (l || '').trim();
  return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number).filter((x) => x > 0); };
 const rows = [], cols = [];
 for (let i = 0; i < H; i++) rows.push(clue(ls2[1 + i]));
 for (let i = 0; i < W; i++) cols.push(clue(ls2[1 + H + i]));
 return { W, H, rows, cols }; }
function gTxt(st, P) {
 const out = [], g = st.g, W = P.W;
 for (let y = 0; y < P.H; y++) {
  let row = '';
  for (let x = 0; x < W; x++) row += g[y * W + x] === 1 ? '#' : '.';
  out.push(row) }
 return out.join('\n') + '\n' }
const pzOf = (I, id) => rF(jn(I, id, 'puzzle.txt'), 'utf8');
function fbTxt(tx2) {
 try {
  const [W, H] = whOf(tx2);
  if (W > 0 && H > 0) return Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n';
 } catch { }
 return '.\n' }
const whOf = (tx2) => tx2.trim().split('\n')[0].trim().split(/\s+/).map(Number);
function main() {
 const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
 let ids = [];
 try {
  ids = rdD(I).sort().filter((id) => {
   try { return sS(jn(I, id)).isDirectory() } catch { return false } });
 } catch { ids = [] }
 const tx = new Map(), ar = new Map();
 let ta = 0;
 for (const id of ids) {
  try {
   const text = pzOf(I, id);
   tx.set(id, text);
   const [W, H] = whOf(text), area = W > 0 && H > 0 ? W * H : 0;
   ar.set(id, area); ta += area;
  } catch { } }
 const wo = (id, out) => {
  mkD(jn(O, id), { recursive: true }); wF(jn(O, id, 'solution.txt'), out) };
 const cx3 = new Map();
 let po = 11e8, ra = ta;
 for (const id of ids) {
  try {
   const text = tx.get(id) ?? pzOf(I, id);
   const { W, H, rows, cols } = parseP(text);
   const P = mkP(W, H, rows, cols);
   const T = { nd: 0, at: 0, mu: 1 / 0, sp: 0 };
   const area = ar.get(id) ?? P.N;
   let cap = area * 185e3;
   if (ra > 0) {
    const fair = (po * area) / ra;
    cap = mn(cap, mx(fair * 3, area * 4e4));
    cap = mn(cap, mx(area * 4e4, po - (ra - area) * 3e4)) }
   cap = mn(flr(cap), po); ra -= area;
   const st = sPz(P, T, cap, 1);
   po -= T.sp; cx3.set(id, { P, T });
   wo(id, gTxt(st, P));
  } catch {
   try { wo(id, fbTxt(pzOf(I, id))); }
   catch { wo(id, '.\n'); } } }
 const bcOf = (id) => cx3.get(id).T.bc ?? 999;
 const un2 = ids.filter((id) => cx3.has(id) && !cx3.get(id).T.sv).sort((a, b) => (bcOf(a) - bcOf(b)) || ((ar.get(b) ?? 0) - (ar.get(a) ?? 0)));
 for (let i = 0; i < un2.length; i++) {
  const id = un2[i];
  if (po <= 0) break;
  const { P, T } = cx3.get(id);
  let rv = 0;
  for (let j = i + 1; j < un2.length; j++) rv += (ar.get(un2[j]) ?? 0) * 2e4;
  const cap = mx(0, po - rv);
  if (cap <= 0) continue;
  const spB = T.sp;
  try {
   const st = sPz(P, T, cap, 2);
   po -= T.sp - spB;
   if (T.sv) wo(id, gTxt(st, P));
  } catch { po -= T.sp - spB } } }
main();
