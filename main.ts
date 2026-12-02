// Nonogram solver for make.fun nonogram-solver-01 (program/v1, Node 22).
// Exact per-line DP (automaton forward/backward reachability + completion counts)
// with queue propagation to a fixpoint. Hard puzzles go through a deterministic
// portfolio: BP-guided batch decimation, line-placement decimation, a second
// batch pass with strongly damped BP, and look-ahead search (full probing of
// the least-completion lines) with suspect-expansion restarts from the best
// residuals. All cutoffs are deterministic work counters (DP steps), never the
// clock, so two runs on the same set produce byte-identical output. A fixed
// work pool is shared across the set so the whole run stays well inside the
// 60 s wall budget.
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const CAP = 1e100;
const BUDGET = { budget: true };

// ---- reusable scratch for the line DP ----
let sF = new Uint8Array(0);
let sB = new Uint8Array(0);
let sFc = new Float64Array(0);
let sBc = new Float64Array(0);
let sCells = new Int8Array(0);
const oCanF = new Uint8Array(256);
const oCanE = new Uint8Array(256);
const oFill = new Float64Array(256);

function ensureScratch(n, S) {
  const need = (n + 1) * S;
  if (sF.length < need) {
    sF = new Uint8Array(need);
    sB = new Uint8Array(need);
    sFc = new Float64Array(need);
    sBc = new Float64Array(need);
  }
  if (sCells.length < n) sCells = new Int8Array(n);
}

// Automaton for one clue list. State (j, r): j blocks completed, r cells of block j
// filled so far (r == clues[j] means the block just ended and a gap must follow).
function buildMachine(clues) {
  const k = clues.length;
  const off = new Int32Array(k + 1);
  for (let j = 0; j < k; j++) off[j + 1] = off[j] + clues[j] + 1;
  const S = off[k] + 1;
  const t0 = new Int16Array(S).fill(-1);
  const t1 = new Int16Array(S).fill(-1);
  const acc = new Uint8Array(S);
  for (let j = 0; j < k; j++) {
    const b = clues[j];
    for (let r = 0; r <= b; r++) {
      const s = off[j] + r;
      if (r < b) t1[s] = off[j] + r + 1;
      if (r === 0) t0[s] = off[j];
      else if (r === b) t0[s] = off[j + 1];
    }
  }
  t0[off[k]] = off[k];
  acc[off[k]] = 1;
  if (k > 0) acc[off[k - 1] + clues[k - 1]] = 1;
  return { clues, k, S, t0, t1, acc };
}

// Exact line analysis: for each cell, whether some completion fills it / leaves it
// empty, and how many completions fill it. cells: -1 unknown, 0 empty, 1 filled.
// Writes into oCanF/oCanE/oFill; returns total completions (0 = contradiction).
function lineDP(cells, n, m) {
  ensureScratch(n, m.S);
  const S = m.S, t0 = m.t0, t1 = m.t1, acc = m.acc;
  const F = sF, B = sB, Fc = sFc, Bc = sBc;
  const span = (n + 1) * S;
  F.fill(0, 0, span);
  B.fill(0, 0, span);
  Fc.fill(0, 0, span);
  Bc.fill(0, 0, span);
  F[0] = 1;
  Fc[0] = 1;
  for (let p = 0; p < n; p++) {
    const known = cells[p];
    const base = p * S, nb = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!F[base + s]) continue;
      const c = Fc[base + s];
      if (known !== 0) {
        const ns = t1[s];
        if (ns >= 0) {
          F[nb + ns] = 1;
          const v = Fc[nb + ns] + c;
          Fc[nb + ns] = v > CAP ? CAP : v;
        }
      }
      if (known !== 1) {
        const ns = t0[s];
        if (ns >= 0) {
          F[nb + ns] = 1;
          const v = Fc[nb + ns] + c;
          Fc[nb + ns] = v > CAP ? CAP : v;
        }
      }
    }
  }
  const endBase = n * S;
  for (let s = 0; s < S; s++) {
    B[endBase + s] = acc[s];
    Bc[endBase + s] = acc[s] ? 1 : 0;
  }
  for (let p = n - 1; p >= 0; p--) {
    const known = cells[p];
    const base = p * S, nb = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      let ok = 0, cnt = 0;
      if (known !== 0) {
        const ns = t1[s];
        if (ns >= 0 && B[nb + ns]) { ok = 1; cnt += Bc[nb + ns]; }
      }
      if (known !== 1) {
        const ns = t0[s];
        if (ns >= 0 && B[nb + ns]) { ok = 1; cnt += Bc[nb + ns]; }
      }
      B[base + s] = ok;
      Bc[base + s] = cnt > CAP ? CAP : cnt;
    }
  }
  const total = Bc[0];
  if (total === 0) return 0;
  for (let p = 0; p < n; p++) {
    const known = cells[p];
    const base = p * S, nb = (p + 1) * S;
    let canF = 0, canE = 0, fc = 0;
    if (known !== 0) {
      for (let s = 0; s < S; s++) {
        if (!F[base + s]) continue;
        const ns = t1[s];
        if (ns >= 0 && B[nb + ns]) {
          canF = 1;
          fc += Fc[base + s] * Bc[nb + ns];
        }
      }
    }
    if (known !== 1) {
      for (let s = 0; s < S; s++) {
        if (!F[base + s]) continue;
        const ns = t0[s];
        if (ns >= 0 && B[nb + ns]) { canE = 1; break; }
      }
    }
    oCanF[p] = canF;
    oCanE[p] = canE;
    oFill[p] = fc > CAP ? CAP : fc;
  }
  return total;
}

// Test-facing wrapper around lineDP.
function lineInfo(cellsArr, clues) {
  const m = buildMachine(clues);
  const cells = Int8Array.from(cellsArr);
  const total = lineDP(cells, cells.length, m);
  return {
    total,
    canF: Array.from(oCanF.slice(0, cells.length)),
    canE: Array.from(oCanE.slice(0, cells.length)),
    fill: Array.from(oFill.slice(0, cells.length)),
  };
}

// ---- puzzle context and search state ----
function makeCtx(W, H, rowClues, colClues) {
  return {
    W, H,
    rowM: rowClues.map(buildMachine),
    colM: colClues.map(buildMachine),
    lines: H + W,
  };
}

function makeState(P) {
  return {
    g: new Int8Array(P.W * P.H).fill(-1),
    lt: new Float64Array(P.lines),
    lu: new Int32Array(P.lines),
    rf: new Float64Array(P.W * P.H),
    cf: new Float64Array(P.W * P.H),
    rMsg: new Float64Array(P.W * P.H),
    cMsg: new Float64Array(P.W * P.H),
    bel: new Float64Array(P.W * P.H),
    bpUnk: Infinity,
    dfsUnk: Infinity,
    unk: P.W * P.H,
  };
}

function cloneState(st) {
  return {
    g: st.g.slice(),
    lt: st.lt.slice(),
    lu: st.lu.slice(),
    rf: st.rf.slice(),
    cf: st.cf.slice(),
    rMsg: st.rMsg.slice(),
    cMsg: st.cMsg.slice(),
    bel: st.bel.slice(),
    bpUnk: st.bpUnk,
    dfsUnk: st.dfsUnk,
    unk: st.unk,
  };
}

// Light clone for probing: propagation only mutates g/lt/lu/rf/cf/unk, so the
// BP message arrays can be shared read-only with the parent state.
function cloneLight(st) {
  return {
    g: st.g.slice(),
    lt: st.lt.slice(),
    lu: st.lu.slice(),
    rf: st.rf.slice(),
    cf: st.cf.slice(),
    rMsg: st.rMsg,
    cMsg: st.cMsg,
    bel: st.bel,
    bpUnk: st.bpUnk,
    dfsUnk: st.dfsUnk,
    unk: st.unk,
  };
}

// Solve one line in place; queue perpendicular lines of changed cells via push.
// Returns -1 on contradiction, else the number of cells this line fixed.
function solveLine(st, P, lineId, work, push) {
  const isRow = lineId < P.H;
  const idx = isRow ? lineId : lineId - P.H;
  const m = isRow ? P.rowM[idx] : P.colM[idx];
  const n = isRow ? P.W : P.H;
  work.w += n * m.S;
  if (work.w > work.limit) throw BUDGET;
  ensureScratch(n, m.S);
  const g = st.g;
  if (isRow) {
    const base = idx * P.W;
    for (let p = 0; p < n; p++) sCells[p] = g[base + p];
  } else {
    for (let p = 0; p < n; p++) sCells[p] = g[p * P.W + idx];
  }
  const total = lineDP(sCells, n, m);
  if (total === 0) return -1;
  st.lt[lineId] = total;
  let changed = 0, left = 0;
  for (let p = 0; p < n; p++) {
    const ci = isRow ? idx * P.W + p : p * P.W + idx;
    if (isRow) st.rf[ci] = oFill[p];
    else st.cf[ci] = oFill[p];
    if (g[ci] !== -1) continue;
    const cf = oCanF[p], ce = oCanE[p];
    if (cf && !ce) {
      g[ci] = 1;
      changed++; st.unk--;
      push(isRow ? P.H + p : p);
    } else if (ce && !cf) {
      g[ci] = 0;
      changed++; st.unk--;
      push(isRow ? P.H + p : p);
    } else {
      left++;
    }
  }
  st.lu[lineId] = left;
  return changed;
}

// Propagate from seed lines to a fixpoint. softCap bounds line solves in this call
// (used by probing to estimate gains cheaply; a contradiction found early is real).
// Returns 'solved' | 'stuck' | 'contra'.
function propagate(st, P, seeds, work, softCap) {
  const cap = softCap === undefined ? Infinity : softCap;
  const q = new Int32Array(P.lines);
  const inq = new Uint8Array(P.lines);
  let head = 0, tail = 0;
  const push = (id) => {
    if (!inq[id]) {
      inq[id] = 1;
      q[tail] = id;
      tail = (tail + 1) % P.lines;
    }
  };
  for (const s of seeds) push(s);
  let solves = 0;
  while (head !== tail || inq[q[head]]) {
    if (head === tail && !inq[q[head]]) break;
    const lineId = q[head];
    head = (head + 1) % P.lines;
    inq[lineId] = 0;
    // Never stop on the soft cap with a full grid: remaining queued lines still
    // have to confirm their clues before 'solved' can be claimed.
    if (solves >= cap && st.unk > 0) return 'stuck';
    solves++;
    const r = solveLine(st, P, lineId, work, push);
    if (r < 0) { work.contraLine = lineId; return 'contra'; }
    if (head === tail && !inq[q[head]]) break;
  }
  return st.unk === 0 ? 'solved' : 'stuck';
}

function allLines(P) {
  const out = new Array(P.lines);
  for (let i = 0; i < P.lines; i++) out[i] = i;
  return out;
}

// Candidate branch cells: unknown cells of the lines with fewest completions,
// ranked by constraint then by fill-probability balance.
function candidates(st, P, attempt) {
  const lines = [];
  for (let l = 0; l < P.lines; l++) if (st.lu[l] > 0) lines.push(l);
  lines.sort((a, b) => (st.lt[a] - st.lt[b]) || (a - b));
  const seen = new Map();
  const take = Math.min(4, lines.length);
  for (let li = 0; li < take; li++) {
    const l = lines[li];
    const isRow = l < P.H;
    const idx = isRow ? l : l - P.H;
    const n = isRow ? P.W : P.H;
    for (let p = 0; p < n; p++) {
      const ci = isRow ? idx * P.W + p : p * P.W + idx;
      if (st.g[ci] !== -1 || seen.has(ci)) continue;
      const row = (ci / P.W) | 0, col = ci % P.W;
      const rt = st.lt[row], ct = st.lt[P.H + col];
      const pr = rt > 0 ? st.rf[ci] / rt : 0.5;
      const pc = ct > 0 ? st.cf[ci] / ct : 0.5;
      let pFill = (pr + pc) / 2;
      if (pFill < 0) pFill = 0;
      if (pFill > 1) pFill = 1;
      let dev = Math.abs(pFill - 0.5);
      if (attempt > 0) {
        const h = ((ci * 2654435761 + attempt * 40503) >>> 0) % 1000;
        dev += (h / 1000) * 0.08;
      }
      seen.set(ci, { ci, p: pFill, key: Math.min(rt, ct), dev, bel: st.bel[ci] });
    }
  }
  const arr = [...seen.values()];
  // BP belief (when present) dominates the ranking; without it this reduces to
  // most-constrained-line, most-balanced-cell order.
  arr.sort((a, b) => (Math.abs(b.bel) - Math.abs(a.bel)) || (a.key - b.key) || (a.dev - b.dev) || (a.ci - b.ci));
  return arr.slice(0, 8);
}

// Probe one cell both ways with capped propagation.
function probe(st, P, ci, work) {
  const row = (ci / P.W) | 0, col = ci % P.W;
  const out = {};
  for (const v of [1, 0]) {
    const child = cloneState(st);
    child.g[ci] = v;
    child.unk--;
    const r = propagate(child, P, [row, P.H + col], work, 400);
    out[v] = { contra: r === 'contra', solved: r === 'solved', det: st.unk - child.unk, child };
  }
  return out;
}

// DFS with a discrepancy budget (limited-discrepancy search). `state` arrives
// unpropagated with `seeds` to start from. Returns a solved state or null.
function dfs(st, P, seeds, disc, attempt, work, stats) {
  stats.nodes++;
  let r = propagate(st, P, seeds, work);
  if (r === 'contra') return null;
  if (r === 'solved') return st;
  for (;;) {
    const cands = candidates(st, P, attempt);
    if (cands.length === 0) return null;
    let best = null;
    let forced = null;
    for (const cand of cands) {
      const pr = probe(st, P, cand.ci, work);
      if (pr[1].contra && pr[0].contra) return null;
      if (pr[1].contra || pr[0].contra) {
        forced = { ci: cand.ci, v: pr[1].contra ? 0 : 1 };
        break;
      }
      if (pr[1].solved) return pr[1].child;
      if (pr[0].solved) return pr[0].child;
      const score = pr[1].det + pr[0].det + 3 * Math.min(pr[1].det, pr[0].det) + Math.abs(cand.bel);
      const pref = Math.abs(cand.bel) > 2
        ? (cand.bel >= 0 ? 1 : 0)
        : ((pr[1].det + cand.p * 8) >= (pr[0].det + (1 - cand.p) * 8) ? 1 : 0);
      if (!best || score > best.score) best = { ci: cand.ci, pref, score };
    }
    if (forced) {
      const row = (forced.ci / P.W) | 0, col = forced.ci % P.W;
      st.g[forced.ci] = forced.v;
      st.unk--;
      r = propagate(st, P, [row, P.H + col], work);
      if (r === 'contra') return null;
      if (r === 'solved') return st;
      continue;
    }
    const row = (best.ci / P.W) | 0, col = best.ci % P.W;
    for (const [v, cost] of [[best.pref, 0], [1 - best.pref, 1]]) {
      if (cost > disc) continue;
      const child = cloneState(st);
      child.g[best.ci] = v;
      child.unk--;
      const res = dfs(child, P, [row, P.H + col], disc - cost, attempt, work, stats);
      if (res) return res;
    }
    return null;
  }
}

// ---- belief propagation over row/column line factors ----
// Messages are log-likelihood ratios. A line factor computes exact cell marginals
// under its constraint given incoming messages, via weighted forward/backward DP.
let bF = new Float64Array(0);
let bB = new Float64Array(0);
const bLlr = new Float64Array(256);
const bKc = new Int8Array(256);
const bP = new Float64Array(256);

function lineMarginals(m, llr, knownCells, n, outP, work) {
  work.w += n * m.S;
  if (work.w > work.limit) throw BUDGET;
  const S = m.S, t0 = m.t0, t1 = m.t1, acc = m.acc;
  const need = (n + 1) * S;
  if (bF.length < need) { bF = new Float64Array(need); bB = new Float64Array(need); }
  const F = bF, B = bB;
  F.fill(0, 0, need);
  B.fill(0, 0, need);
  F[0] = 1;
  for (let p = 0; p < n; p++) {
    const w1 = knownCells[p] === 0 ? 0 : Math.exp(Math.max(-30, Math.min(30, llr[p])));
    const w0 = knownCells[p] === 1 ? 0 : 1;
    const base = p * S, nb = (p + 1) * S;
    let sum = 0;
    for (let s = 0; s < S; s++) {
      const f = F[base + s];
      if (f === 0) continue;
      if (w1 > 0) { const ns = t1[s]; if (ns >= 0) F[nb + ns] += f * w1; }
      if (w0 > 0) { const ns = t0[s]; if (ns >= 0) F[nb + ns] += f * w0; }
    }
    for (let s = 0; s < S; s++) sum += F[nb + s];
    if (sum === 0) return false;
    for (let s = 0; s < S; s++) F[nb + s] /= sum;
  }
  for (let s = 0; s < S; s++) B[n * S + s] = acc[s];
  for (let p = n - 1; p >= 0; p--) {
    const w1 = knownCells[p] === 0 ? 0 : Math.exp(Math.max(-30, Math.min(30, llr[p])));
    const w0 = knownCells[p] === 1 ? 0 : 1;
    const base = p * S, nb = (p + 1) * S;
    let sum = 0;
    for (let s = 0; s < S; s++) {
      let v = 0;
      if (w1 > 0) { const ns = t1[s]; if (ns >= 0) v += w1 * B[nb + ns]; }
      if (w0 > 0) { const ns = t0[s]; if (ns >= 0) v += w0 * B[nb + ns]; }
      B[base + s] = v;
      sum += v;
    }
    if (sum === 0) return false;
    for (let s = 0; s < S; s++) B[base + s] /= sum;
  }
  for (let p = 0; p < n; p++) {
    if (knownCells[p] !== -1) { outP[p] = knownCells[p]; continue; }
    const w1 = Math.exp(Math.max(-30, Math.min(30, llr[p])));
    const base = p * S, nb = (p + 1) * S;
    let m1 = 0, m0 = 0;
    for (let s = 0; s < S; s++) {
      const f = F[base + s];
      if (f === 0) continue;
      const ns1 = t1[s];
      if (ns1 >= 0) m1 += f * w1 * B[nb + ns1];
      const ns0 = t0[s];
      if (ns0 >= 0) m0 += f * B[nb + ns0];
    }
    outP[p] = m1 + m0 === 0 ? 0.5 : m1 / (m1 + m0);
  }
  return true;
}

function bpRun(st, P, work, params) {
  const damp = params.damp;
  const rounds = params.roundsNow ?? params.rounds;
  for (let round = 0; round < rounds; round++) {
    let maxDelta = 0;
    for (let y = 0; y < P.H; y++) {
      for (let x = 0; x < P.W; x++) {
        const ci = y * P.W + x;
        bLlr[x] = st.cMsg[ci];
        bKc[x] = st.g[ci];
      }
      lineMarginals(P.rowM[y], bLlr, bKc, P.W, bP, work);
      for (let x = 0; x < P.W; x++) {
        const ci = y * P.W + x;
        if (st.g[ci] !== -1) continue;
        const p = Math.min(1 - 1e-12, Math.max(1e-12, bP[x]));
        const out = Math.log(p / (1 - p)) - st.cMsg[ci] + (params.reinf || 0) * st.bel[ci];
        const nv = Math.max(-25, Math.min(25, (1 - damp) * out + damp * st.rMsg[ci]));
        const d = Math.abs(nv - st.rMsg[ci]);
        if (d > maxDelta) maxDelta = d;
        st.rMsg[ci] = nv;
      }
    }
    for (let x = 0; x < P.W; x++) {
      for (let y = 0; y < P.H; y++) {
        const ci = y * P.W + x;
        bLlr[y] = st.rMsg[ci];
        bKc[y] = st.g[ci];
      }
      lineMarginals(P.colM[x], bLlr, bKc, P.H, bP, work);
      for (let y = 0; y < P.H; y++) {
        const ci = y * P.W + x;
        if (st.g[ci] !== -1) continue;
        const p = Math.min(1 - 1e-12, Math.max(1e-12, bP[y]));
        const out = Math.log(p / (1 - p)) - st.rMsg[ci] + (params.reinf || 0) * st.bel[ci];
        const nv = Math.max(-25, Math.min(25, (1 - damp) * out + damp * st.cMsg[ci]));
        const d = Math.abs(nv - st.cMsg[ci]);
        if (d > maxDelta) maxDelta = d;
        st.cMsg[ci] = nv;
      }
    }
    for (let ci = 0; ci < P.W * P.H; ci++) st.bel[ci] = st.rMsg[ci] + st.cMsg[ci];
    if (maxDelta < 0.02) break;
  }
}

// Lines whose clue the BP rounding grid violates: the suspect region.
function violatedLines(st, P) {
  const bad = new Uint8Array(P.lines);
  const clueOf = (get, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === 1) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const val = (ci) => st.g[ci] !== -1 ? st.g[ci] : (st.bel[ci] >= 0 ? 1 : 0);
  for (let y = 0; y < P.H; y++) {
    if (!same(clueOf((x) => val(y * P.W + x), P.W), P.rowM[y].clues)) bad[y] = 1;
  }
  for (let x = 0; x < P.W; x++) {
    if (!same(clueOf((y) => val(y * P.W + x), P.H), P.colM[x].clues)) bad[P.H + x] = 1;
  }
  return bad;
}

function branchOnCell(st, P, ci, firstVal, work, params, stats, depth, nodeFn) {
  const fn = nodeFn || solveNodeBP;
  const row = (ci / P.W) | 0, col = ci % P.W;
  for (const v of [firstVal, 1 - firstVal]) {
    const ch = cloneState(st);
    ch.g[ci] = v;
    ch.unk--;
    const res = fn(ch, P, [row, P.H + col], work, params, stats, depth + 1);
    if (res) return res;
  }
  return null;
}

// Top-K placements of a line by belief weight (w1 = bel, w0 = -bel), best-first
// over the line automaton with a suffix-max bound. Deterministic tie-breaking.
function topKPlacements(st, P, lineId, K, work) {
  const isRow = lineId < P.H;
  const idx = isRow ? lineId : lineId - P.H;
  const m = isRow ? P.rowM[idx] : P.colM[idx];
  const n = isRow ? P.W : P.H;
  work.w += n * m.S * 2;
  if (work.w > work.limit) throw BUDGET;
  const S = m.S, t0 = m.t0, t1 = m.t1, acc = m.acc;
  const NEG = -1e18;
  const suf = new Float64Array((n + 1) * S).fill(NEG);
  for (let s = 0; s < S; s++) suf[n * S + s] = acc[s] ? 0 : NEG;
  const cellAt = (p) => (isRow ? idx * P.W + p : p * P.W + idx);
  for (let p = n - 1; p >= 0; p--) {
    const ci = cellAt(p);
    const known = st.g[ci];
    const w1 = st.bel[ci], w0 = -st.bel[ci];
    const base = p * S, nb = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      let best = NEG;
      if (known !== 0) { const ns = t1[s]; if (ns >= 0 && suf[nb + ns] > NEG / 2) best = Math.max(best, w1 + suf[nb + ns]); }
      if (known !== 1) { const ns = t0[s]; if (ns >= 0 && suf[nb + ns] > NEG / 2) best = Math.max(best, w0 + suf[nb + ns]); }
      suf[base + s] = best;
    }
  }
  if (suf[0] <= NEG / 2) return [];
  // binary heap keyed by (priority desc, insertion order asc)
  const hPrio = [], hPos = [], hState = [], hW = [], hCh = [], hOrd = [];
  let ord = 0;
  const less = (a, b) => hPrio[a] !== hPrio[b] ? hPrio[a] > hPrio[b] : hOrd[a] < hOrd[b];
  const swap = (a, b) => {
    [hPrio[a], hPrio[b]] = [hPrio[b], hPrio[a]];
    [hPos[a], hPos[b]] = [hPos[b], hPos[a]];
    [hState[a], hState[b]] = [hState[b], hState[a]];
    [hW[a], hW[b]] = [hW[b], hW[a]];
    [hCh[a], hCh[b]] = [hCh[b], hCh[a]];
    [hOrd[a], hOrd[b]] = [hOrd[b], hOrd[a]];
  };
  const push = (prio, pos, state, w, ch) => {
    hPrio.push(prio); hPos.push(pos); hState.push(state); hW.push(w); hCh.push(ch); hOrd.push(ord++);
    let i = hPrio.length - 1;
    while (i > 0) { const par = (i - 1) >> 1; if (less(i, par)) { swap(i, par); i = par; } else break; }
  };
  const pop = () => {
    const top = { pos: hPos[0], state: hState[0], w: hW[0], ch: hCh[0] };
    const last = hPrio.length - 1;
    swap(0, last);
    hPrio.pop(); hPos.pop(); hState.pop(); hW.pop(); hCh.pop(); hOrd.pop();
    let i = 0;
    for (;;) {
      const l = 2 * i + 1, r = l + 1;
      let mIdx = i;
      if (l < hPrio.length && less(l, mIdx)) mIdx = l;
      if (r < hPrio.length && less(r, mIdx)) mIdx = r;
      if (mIdx === i) break;
      swap(i, mIdx);
      i = mIdx;
    }
    return top;
  };
  push(suf[0], 0, 0, 0, new Int8Array(n));
  const out = [];
  let guard = 0;
  while (hPrio.length > 0 && out.length < K && guard++ < 200000) {
    const cur = pop();
    const p = cur.pos, s = cur.state;
    if (p === n) {
      if (acc[s]) out.push({ ch: cur.ch, w: cur.w });
      continue;
    }
    const ci = cellAt(p);
    const known = st.g[ci];
    const w1 = st.bel[ci], w0 = -st.bel[ci];
    const tries = w1 >= w0 ? [[1, t1[s], w1], [0, t0[s], w0]] : [[0, t0[s], w0], [1, t1[s], w1]];
    for (const [v, ns, w] of tries) {
      if (v === 1 && known === 0) continue;
      if (v === 0 && known === 1) continue;
      if (ns < 0 || suf[(p + 1) * S + ns] <= NEG / 2) continue;
      const ch = cur.ch.slice();
      ch[p] = v;
      push(cur.w + w + suf[(p + 1) * S + ns], p + 1, ns, cur.w + w, ch);
    }
  }
  return out;
}

// Line-placement decimation node: refresh BP, fix the most constrained line to
// its max-weight placement, propagate; on failure branch by flipping the
// placement's least confident cell.
function noteBest(st, stats, tag) {
  if (st.unk < stats.minUnk) {
    stats.minUnk = st.unk;
    stats.bestState = cloneState(st);
  }
  if (tag === 'line' && st.unk < (stats.bestLineUnk ?? Infinity)) {
    stats.bestLineUnk = st.unk;
    stats.bestLineState = cloneState(st);
  }
}

function solveNodeLine(st, P, seeds, work, params, stats, depth) {
  stats.nodes++;
  const r = propagate(st, P, seeds, work);
  if (r === 'contra') return null;
  if (r === 'solved') return st;
  noteBest(st, stats, 'line');
  if (st.unk <= 80) return dfs(st, P, [], 1e9, 0, work, stats);
  if (st.unk <= 600 && st.unk < st.dfsUnk - 40) {
    st.dfsUnk = st.unk;
    const t = tryBelDfs(st, P, work, stats);
    if (t.kind === 'solved') return t.state;
    if (t.kind === 'unsat') return null;
  }
  bpRun(st, P, work, depth === 0 ? params : { ...params, roundsNow: 15 });
  st.bpUnk = st.unk;
  // Candidate lines: fewest completions first. Among them pick the line whose
  // top placement beats the runner-up by the largest per-cell weight margin.
  const candLines = [];
  for (let l = 0; l < P.lines; l++) if (st.lu[l] > 0) candLines.push(l);
  candLines.sort((a, b) => (st.lt[a] - st.lt[b]) || (a - b));
  let bl = -1, placements = null, bestMargin = -Infinity;
  for (const l of candLines.slice(0, 6)) {
    const pl = topKPlacements(st, P, l, 2, work);
    if (pl.length === 0) continue;
    const margin = pl.length > 1 ? (pl[0].w - pl[1].w) / Math.max(1, st.lu[l]) : Infinity;
    if (margin > bestMargin) { bestMargin = margin; bl = l; placements = pl; }
  }
  if (bl < 0 || !placements) return null;
  const isRow = bl < P.H;
  const idx = isRow ? bl : bl - P.H;
  const n = isRow ? P.W : P.H;
  const applyPlacement = (placement) => {
    const child = cloneState(st);
    const seedSet = new Set();
    const placed = [];
    for (let p = 0; p < n; p++) {
      const ci = isRow ? idx * P.W + p : p * P.W + idx;
      if (child.g[ci] === -1) {
        child.g[ci] = placement[p];
        child.unk--;
        placed.push(ci);
        seedSet.add((ci / P.W) | 0);
        seedSet.add(P.H + (ci % P.W));
      }
    }
    return { child, seedSet, placed };
  };
  const flipBranch = (placement, placed) => {
    let bc = placed[0];
    for (const ci of placed) if (Math.abs(st.bel[ci]) < Math.abs(st.bel[bc])) bc = ci;
    const pv = placement[isRow ? bc % P.W : (bc / P.W) | 0];
    return branchOnCell(st, P, bc, 1 - pv, work, params, stats, depth, solveNodeLine);
  };
  // Confident line: decimate with the top placement only. Uncertain line:
  // branch over the top two placements.
  const toTry = bestMargin >= 0.15 ? placements.slice(0, 1) : placements;
  for (const pl of toTry) {
    const { child, seedSet, placed } = applyPlacement(pl.ch);
    const r2 = propagate(child, P, [...seedSet], work);
    if (r2 === 'solved') return child;
    if (r2 === 'contra') continue;
    const res = solveNodeLine(child, P, [], work, params, stats, depth + 1);
    if (res) return res;
  }
  const { placed } = applyPlacement(placements[0].ch);
  return flipBranch(placements[0].ch, placed);
}

// Least confident cell among `cells` (array of {ci, t}), preferring a given line.
function pickSuspect(cells, P, contraLine) {
  let pool = cells;
  if (contraLine >= 0) {
    const inLine = cells.filter((b) => contraLine < P.H
      ? ((b.ci / P.W) | 0) === contraLine
      : (b.ci % P.W) === contraLine - P.H);
    if (inLine.length > 0) pool = inLine;
  }
  let best = pool[0];
  for (const b of pool) if (Math.abs(b.t) < Math.abs(best.t)) best = b;
  return best;
}

// Work-sliced exact attempt on a residual: belief-guided probing DFS.
// Returns {kind:'solved', state} | {kind:'unsat'} | {kind:'budget'}.
function tryBelDfs(st, P, work, stats) {
  const savedLimit = work.limit;
  work.limit = Math.min(savedLimit, work.w + Math.max(6000000, P.W * P.H * 35000));
  try {
    const res = dfs(cloneState(st), P, [], 1e9, 0, work, stats);
    work.limit = savedLimit;
    return res ? { kind: 'solved', state: res } : { kind: 'unsat' };
  } catch (e) {
    work.limit = savedLimit;
    if (e !== BUDGET) throw e;
    if (work.w >= savedLimit) throw BUDGET;
    return { kind: 'budget' };
  }
}

// BP-guided decimation node: propagate, then loop { BP, fix a small batch of
// confident cells outside the suspect (violated-line) region, propagate }.
// A batch that contradicts branches on its least confident cell; a small
// residual is handed to exact belief-guided DFS.
function solveNodeBP(st, P, seeds, work, params, stats, depth) {
  stats.nodes++;
  const r = propagate(st, P, seeds, work);
  if (r === 'contra') return null;
  if (r === 'solved') return st;
  noteBest(st, stats, 'batch');
  if (st.unk <= 80) return dfs(st, P, [], 1e9, 0, work, stats);
  let lastDfsUnk = Infinity;
  for (let iter = 0; iter < 80; iter++) {
    bpRun(st, P, work, iter === 0 && depth === 0 ? params : { ...params, roundsNow: 20 });
    if (st.unk <= 600 && st.unk < lastDfsUnk - 40) {
      lastDfsUnk = st.unk;
      const t = tryBelDfs(st, P, work, stats);
      if (t.kind === 'solved') return t.state;
      if (t.kind === 'unsat') return null;
    }
    const bad = violatedLines(st, P);
    const cand = [];
    for (let ci = 0; ci < P.W * P.H; ci++) {
      if (st.g[ci] !== -1) continue;
      const row = (ci / P.W) | 0, col = ci % P.W;
      if (Math.abs(st.bel[ci]) >= params.tau && !bad[row] && !bad[P.H + col]) {
        cand.push({ ci, t: st.bel[ci] });
      }
    }
    cand.sort((a, b) => (Math.abs(b.t) - Math.abs(a.t)) || (a.ci - b.ci));
    const batch = cand.slice(0, params.batchK);
    if (batch.length === 0) break;
    const pre = cloneState(st);
    const seedSet = new Set();
    for (const b of batch) {
      st.g[b.ci] = b.t >= 0 ? 1 : 0;
      st.unk--;
      seedSet.add((b.ci / P.W) | 0);
      seedSet.add(P.H + (b.ci % P.W));
    }
    const r2 = propagate(st, P, [...seedSet], work);
    if (r2 === 'solved') return st;
    if (r2 === 'contra') {
      const c = pickSuspect(batch, P, work.contraLine ?? -1);
      return branchOnCell(pre, P, c.ci, c.t >= 0 ? 0 : 1, work, params, stats, depth);
    }
    noteBest(st, stats, 'batch');
    if (st.unk <= 80) return dfs(st, P, [], 1e9, 0, work, stats);
  }
  let bc = -1, bt = -1;
  for (let ci = 0; ci < P.W * P.H; ci++) {
    if (st.g[ci] !== -1) continue;
    const a = Math.abs(st.bel[ci]);
    if (a > bt) { bt = a; bc = ci; }
  }
  if (bc < 0) return null;
  return branchOnCell(st, P, bc, st.bel[bc] >= 0 ? 1 : 0, work, params, stats, depth);
}

// Look-ahead search: probe every unknown cell of the three lines with fewest
// completions on both values. A side that contradicts forces the other value;
// forced cells are applied and probing repeats. Branch on the cell whose two
// probe gains multiply largest. Expensive per node, but it cracks instances
// where decimation strategies thrash.
function laProbe(st, P, ci, v, work, probeCap) {
  const ch = cloneLight(st);
  ch.g[ci] = v;
  ch.unk--;
  const savedLimit = work.limit;
  work.limit = Math.min(savedLimit, work.w + probeCap);
  try {
    const r = propagate(ch, P, [(ci / P.W) | 0, P.H + (ci % P.W)], work);
    work.limit = savedLimit;
    return { r, unk: ch.unk };
  } catch (e) {
    work.limit = savedLimit;
    if (work.w >= savedLimit) throw e;
    return { r: 'cap', unk: ch.unk };
  }
}

function laDfsSlice(st, P, work, stats) {
  const savedLimit = work.limit;
  work.limit = Math.min(savedLimit, work.w + 60000000);
  try {
    const res = dfs(cloneState(st), P, [], 1e9, 0, work, stats);
    work.limit = savedLimit;
    return res;
  } catch (e) {
    work.limit = savedLimit;
    if (work.w >= savedLimit) throw e;
    return null;
  }
}

function solveNodeLA(st, P, seeds, work, params, stats, depth) {
  stats.nodes++;
  if (depth > 600) return null;
  const r = propagate(st, P, seeds, work);
  if (r === 'contra') return null;
  if (r === 'solved') return st;
  noteBest(st, stats, 'la');
  if (depth === 0) {
    // LA search paths are sensitive to beliefs; use a fresh short BP run
    // rather than the assessment messages.
    st.rMsg.fill(0);
    st.cMsg.fill(0);
    st.bel.fill(0);
    st.bpUnk = Infinity;
    bpRun(st, P, work, { damp: params.damp, roundsNow: 10, reinf: params.reinf });
  }
  if (st.unk <= 80) return laDfsSlice(st, P, work, stats);
  if (stats.nodes % 20 === 0) bpRun(st, P, work, { damp: params.damp, roundsNow: 10, reinf: params.reinf });
  // Probe cache across rounds of this node: a contradiction found under fewer
  // knowns stays a contradiction as knowns grow; gains are reused while the
  // cell's row and column knowns are unchanged.
  const probeCache = new Map();
  const lineVer = new Int32Array(P.lines);
  let branch = null;
  for (let round = 0; round < 3; round++) {
    const lines = [];
    for (let l = 0; l < P.lines; l++) if (st.lu[l] > 0) lines.push(l);
    lines.sort((a, b) => (st.lt[a] - st.lt[b]) || (a - b));
    const cands = [];
    const seen = new Set();
    for (let li = 0; li < Math.min(3, lines.length); li++) {
      const l = lines[li];
      const isRow = l < P.H, idx = isRow ? l : l - P.H, n = isRow ? P.W : P.H;
      for (let p = 0; p < n; p++) {
        const ci = isRow ? idx * P.W + p : p * P.W + idx;
        if (st.g[ci] !== -1 || seen.has(ci)) continue;
        seen.add(ci);
        cands.push(ci);
      }
    }
    const forced = [];
    const scores = [];
    for (const ci of cands) {
      const row = (ci / P.W) | 0, col = ci % P.W;
      const cached = probeCache.get(ci);
      let p0, p1;
      if (cached && (cached.c0 || (cached.rv === lineVer[row] && cached.cv === lineVer[P.H + col]))) {
        p0 = cached.p0;
      } else {
        p0 = laProbe(st, P, ci, 0, work, params.probeCap);
      }
      if (cached && (cached.c1 || (cached.rv === lineVer[row] && cached.cv === lineVer[P.H + col]))) {
        p1 = cached.p1;
      } else {
        p1 = laProbe(st, P, ci, 1, work, params.probeCap);
      }
      probeCache.set(ci, {
        p0, p1,
        c0: p0.r === 'contra', c1: p1.r === 'contra',
        rv: lineVer[row], cv: lineVer[P.H + col],
      });
      const c0 = p0.r === 'contra', c1 = p1.r === 'contra';
      if (c0 && c1) return null;
      if (c0) forced.push([ci, 1]);
      else if (c1) forced.push([ci, 0]);
      else scores.push({ ci, g0: st.unk - p0.unk, g1: st.unk - p1.unk });
    }
    if (forced.length === 0) {
      scores.sort((a, b) => (b.g0 * b.g1 + Math.abs(st.bel[b.ci])) - (a.g0 * a.g1 + Math.abs(st.bel[a.ci])));
      branch = scores[0] || null;
      break;
    }
    const seedSet = new Set();
    const gBefore = st.g.slice();
    for (const [ci, v] of forced) {
      if (st.g[ci] === -1) { st.g[ci] = v; st.unk--; }
      seedSet.add((ci / P.W) | 0);
      seedSet.add(P.H + (ci % P.W));
    }
    const r2 = propagate(st, P, [...seedSet], work);
    for (let ci = 0; ci < P.W * P.H; ci++) {
      if (st.g[ci] !== gBefore[ci]) {
        lineVer[(ci / P.W) | 0]++;
        lineVer[P.H + (ci % P.W)]++;
      }
    }
    if (r2 === 'contra') return null;
    if (r2 === 'solved') return st;
    if (st.unk <= 80) return laDfsSlice(st, P, work, stats);
    if (round === 2) {
      scores.sort((a, b) => (b.g0 * b.g1) - (a.g0 * a.g1));
      branch = scores[0] || null;
    }
  }
  if (!branch) return null;
  const ci = branch.ci;
  const row = (ci / P.W) | 0, col = ci % P.W;
  const pref = Math.abs(st.bel[ci]) > 2 ? (st.bel[ci] >= 0 ? 1 : 0) : (branch.g1 >= branch.g0 ? 1 : 0);
  for (const v of [pref, 1 - pref]) {
    const ch = cloneState(st);
    ch.g[ci] = v;
    ch.unk--;
    const res = solveNodeLA(ch, P, [row, P.H + col], work, params, stats, depth + 1);
    if (res) return res;
  }
  return null;
}

// LA with suspect expansion over multiple residual starts: run LA on the
// line attempt's best residual, then the batch attempt's, then widened
// versions of each (least confident non-base cells unfixed).
function solveLAExpand(st0, P, work, params, stats) {
  const totalLimit = work.limit;
  const startW = work.w;
  const starts = [];
  if (stats.bestLineState) starts.push(stats.bestLineState);
  if (stats.bestState && stats.bestState !== stats.bestLineState) starts.push(stats.bestState);
  if (starts.length === 0) starts.push(st0);
  const widen = (st, count) => {
    const cand = [];
    for (let ci = 0; ci < P.W * P.H; ci++) {
      if (st.g[ci] !== -1 && stats.baseG && stats.baseG[ci] === -1) {
        cand.push({ ci, b: Math.abs(st.bel[ci]) });
      }
    }
    if (cand.length === 0) return null;
    cand.sort((a, b) => (a.b - b.b) || (a.ci - b.ci));
    const next = cloneState(st);
    const seedSet = new Set();
    for (const c of cand.slice(0, count)) {
      next.g[c.ci] = -1;
      next.unk++;
      seedSet.add((c.ci / P.W) | 0);
      seedSet.add(P.H + (c.ci % P.W));
    }
    work.limit = totalLimit;
    const r = propagate(next, P, [...seedSet], work);
    if (r === 'contra') return null;
    return next;
  };
  const phases = [];
  for (const s of starts) phases.push({ st: s, frac: 0.35 });
  for (const s of starts) phases.push({ st: s, widen: 300, frac: 0.6 });
  for (const s of starts) phases.push({ st: s, widen: 900, frac: 0.85 });
  phases.push({ st: st0, frac: 1.0 });
  let cum = 0;
  for (const ph of phases) {
    cum = Math.max(cum, ph.frac);
    let cur = ph.st;
    if (ph.widen) {
      cur = widen(ph.st, ph.widen);
      if (!cur) continue;
      if (cur.unk === 0) { work.limit = totalLimit; return cur; }
    }
    work.limit = Math.min(totalLimit, startW + (totalLimit - startW) * cum);
    try {
      const res = solveNodeLA(cloneState(cur), P, [], work, params, stats, 0);
      if (res) { work.limit = totalLimit; return res; }
    } catch (err) {
      if (work.w >= totalLimit) { work.limit = totalLimit; throw err; }
    }
  }
  work.limit = totalLimit;
  return null;
}

// Attempt budgets are absolute work amounts: strategy work needs do not scale
// with the per-puzzle cap, so proportional slices starve attempts when the
// pool cap is small. LAE takes whatever remains.
const LADDER = [
  { strategy: 'batch', tau: 12, batchK: 100, damp: 0.5, rounds: 50, reinf: 0.05, budget: 260000000 },
  { strategy: 'line', damp: 0.5, rounds: 50, reinf: 0.05, budget: 360000000 },
  { strategy: 'batch', tau: 12, batchK: 100, damp: 0.2, rounds: 150, reinf: 0.05, freshBP: true, budget: 200000000 },
  { strategy: 'lae', damp: 0.5, rounds: 50, reinf: 0.05, probeCap: 30000, budget: Infinity },
];
const SET_WORK_BUDGET = 900000000; // deterministic work pool for a whole set

// Independent check: every row and column clue of the full grid matches.
function verifyGrid(st, P) {
  if (st.unk !== 0) return false;
  const clueOf = (get, n) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === 1) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < P.H; y++) {
    if (!same(clueOf((x) => st.g[y * P.W + x], P.W), P.rowM[y].clues)) return false;
  }
  for (let x = 0; x < P.W; x++) {
    if (!same(clueOf((y) => st.g[y * P.W + x], P.H), P.colM[x].clues)) return false;
  }
  return true;
}

function solvePuzzle(P, stats, capWork) {
  const base = makeState(P);
  const work0 = { w: 0, limit: Infinity };
  const r0 = propagate(base, P, allLines(P), work0);
  stats.baseWork = work0.w;
  if (r0 === 'solved' && verifyGrid(base, P)) { stats.work = work0.w; stats.attempts = 0; return base; }
  if (r0 === 'contra') { stats.work = work0.w; stats.attempts = 0; return base; }
  const area = P.W * P.H;
  const cap = capWork ?? area * 220000;
  if (base.unk <= 80) {
    const work = { w: 0, limit: cap };
    try {
      const res = dfs(cloneState(base), P, [], 1e9, 0, work, stats);
      stats.work = work.w + work0.w;
      stats.attempts = 1;
      if (res && verifyGrid(res, P)) return res;
    } catch (e) {
      stats.work = work.w + work0.w;
      if (e !== BUDGET) throw e;
    }
    return base;
  }
  // Assess BP convergence once: many violated lines means BP beliefs are weak,
  // so lead with line-placement decimation; otherwise batch decimation is faster.
  stats.baseG = base.g.slice();
  const assessed = cloneState(base);
  const assessWork = { w: 0, limit: cap };
  bpRun(assessed, P, assessWork, { damp: 0.5, rounds: 40, reinf: 0.05 });
  assessed.bpUnk = assessed.unk;
  const bad = violatedLines(assessed, P);
  let badCount = 0;
  for (let l = 0; l < P.lines; l++) if (bad[l]) badCount++;
  const ladder = LADDER;
  let spent = assessWork.w;
  for (let a = 0; a < ladder.length; a++) {
    const params = ladder[a];
    let attemptBudget = params.budget;
    // Reserve later attempts' budgets: the first batch must not burn the
    // slice line placement needs; the second batch must leave LAE a slice.
    if (params.strategy === 'batch' && !params.freshBP) {
      attemptBudget = Math.min(attemptBudget, Math.max(120000000, cap - spent - 360000000));
    }
    if (params.freshBP) {
      attemptBudget = Math.min(attemptBudget, Math.max(0, cap - spent - 150000000));
    }
    // On badly non-convergent BP instances line placement rarely wins;
    // shorten it so the strongly-damped batch attempt gets a real slice.
    if (params.strategy === 'line' && badCount > 60) {
      attemptBudget = Math.min(attemptBudget, 150000000);
    }
    const work = { w: 0, limit: Math.min(attemptBudget, Math.max(0, cap - spent)) };
    const nodeFn = params.strategy === 'line' ? solveNodeLine
      : params.strategy === 'lae' ? (st, PP, seeds, wk, pr, sn) => solveLAExpand(st, PP, wk, pr, sn)
      : solveNodeBP;
    // LA finishes residuals best: start from the lowest-unknown residual any
    // earlier attempt reached; expansions unfix its least confident cells.
    const startState = params.strategy === 'lae' && stats.bestState
      ? cloneState(stats.bestState)
      : cloneState(assessed);
    if (params.freshBP) {
      startState.rMsg.fill(0);
      startState.cMsg.fill(0);
      startState.bel.fill(0);
      startState.bpUnk = Infinity;
    }
    if (params.noise) {
      // Deterministic message perturbation: a different BP basin for this attempt.
      for (let ci = 0; ci < P.W * P.H; ci++) {
        const h = ((ci * 2654435761 + a * 40503) >>> 0) % 2000;
        const nv = (h / 1000 - 1) * params.noise;
        startState.rMsg[ci] += nv;
        startState.cMsg[ci] -= nv * 0.7;
        startState.bel[ci] = startState.rMsg[ci] + startState.cMsg[ci];
      }
      startState.bpUnk = Infinity;
    }
    try {
      const res = nodeFn(startState, P, [], work, params, stats, 0);
      spent += work.w;
      if (res && verifyGrid(res, P)) {
        stats.work = spent + work0.w;
        stats.attempts = a + 1;
        return res;
      }
    } catch (e) {
      spent += work.w;
      if (e !== BUDGET) throw e;
    }
    if (spent >= cap) break;
  }
  stats.work = spent + work0.w;
  stats.attempts = ladder.length;
  return base;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = (l || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows = [];
  const cols = [];
  for (let i = 0; i < H; i++) rows.push(clue(lines[1 + i]));
  for (let i = 0; i < W; i++) cols.push(clue(lines[1 + H + i]));
  return { W, H, rows, cols };
}

function gridText(st, P) {
  const out = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += st.g[y * P.W + x] === 1 ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function solveText(text, capWork) {
  const { W, H, rows, cols } = parsePuzzle(text);
  const P = makeCtx(W, H, rows, cols);
  const stats = { nodes: 0, work: 0, baseWork: 0, attempts: 0, minUnk: Infinity };
  const st = solvePuzzle(P, stats, capWork);
  return { text: gridText(st, P), stats, solved: st.unk === 0 };
}

function fallbackText(text) {
  try {
    const [W, H] = text.trim().split('\n')[0].trim().split(/\s+/).map(Number);
    if (W > 0 && H > 0) {
      return Array.from({ length: H }, () => '.'.repeat(W)).join('\n') + '\n';
    }
  } catch { /* fall through */ }
  return '.\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  let ids = [];
  try {
    ids = readdirSync(I).sort().filter((id) => {
      try { return statSync(join(I, id)).isDirectory(); } catch { return false; }
    });
  } catch { ids = []; }
  // Deterministic work pool across the set: each puzzle may borrow up to twice
  // its area-fair share, keeping a minimum reserve for the puzzles after it.
  const texts = new Map();
  const areas = new Map();
  let remainingArea = 0;
  for (const id of ids) {
    try {
      const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
      texts.set(id, text);
      const [W, H] = text.trim().split('\n')[0].trim().split(/\s+/).map(Number);
      const area = W > 0 && H > 0 ? W * H : 0;
      areas.set(id, area);
      remainingArea += area;
    } catch { /* handled per puzzle below */ }
  }
  let pool = SET_WORK_BUDGET;
  for (const id of ids) {
    let out;
    try {
      const text = texts.get(id) ?? readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
      const area = areas.get(id) ?? 0;
      let cap = area * 250000;
      if (remainingArea > 0) {
        const fair = (pool * area) / remainingArea;
        cap = Math.min(cap, Math.max(fair * 4, area * 30000));
        cap = Math.min(cap, Math.max(area * 30000, pool - (remainingArea - area) * 3000));
      }
      const res = solveText(text, cap);
      pool -= res.stats.work;
      remainingArea -= area;
      out = res.text;
    } catch {
      try {
        out = fallbackText(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
      } catch {
        out = '.\n';
      }
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), out);
  }
}

main();

export { buildMachine, lineInfo, lineDP, oCanF, oCanE, oFill, solveText, parsePuzzle, makeCtx, makeState, cloneState, propagate, allLines, bpRun, violatedLines, solveNodeBP, solveNodeLine, solveNodeLA, solveLAExpand, dfs };
