// solver.mjs — Kociemba two-phase solver for the make.fun Rubik's Cube bounty.
// Fresh implementation written for run 20261206. The algorithm is the public
// two-phase algorithm (Kociemba): cubie coordinates, move tables, pruning tables
// and IDA* search. Move definitions follow the kit's published
// program/generator/subject/cube.mjs (cubejs's BASIC turns).
//
// Search design (v2 — the improvement over a plain first-solution two-phase):
//  - phase 1 enumerates G1 states LAZILY (resumable DFS) in chunks; full
//    enumeration to depth 13 costs ~250M nodes, so we never enumerate a depth
//    to completion — we take the most promising states first;
//  - candidates are filtered by their phase-2 lower bound and sorted by
//    (phase-1 depth + phase-2 lower bound); phase 2 runs iterative deepening
//    from its lower bound, returning the SHORTEST phase-2 for that state;
//  - an incumbent best length prunes everything that cannot beat it, and each
//    phase-2 attempt has its own node cap so one hopeless state cannot eat the
//    budget; the whole search runs on three axes (U/D, F/B, R/L);
//  - phase-1 pruning uses three combined tables: (flip,slice), (twist,slice)
//    and (twist,flip) — the last one cuts enumeration ~3.3x.
// Deterministic: fixed node budgets only — no clock, no randomness, no I/O.

export const FACES = 'URFDLB';
export const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
export const OPP = [3, 4, 5, 0, 1, 2];
export const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U/D quarters+halves, R/L/F/B halves
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];

// Tunables (defaults used by main.ts; the bench script may override them).
export const TUNE = {
  maxD1: 13,            // deepest phase 1 we search
  chunkStates: 2000,    // G1 states collected per chunk before trying phase 2
  chunkTries: 2000,     // v3b: was 400 — attempt EVERY state in a chunk (chunkStates=2000)
  chunksPerD1: 3,       // (unused; see chunksFor)
  p2AttemptNodes: 5000, // node cap for one phase-2 attempt
  nearBound: 2,         // attempt phase 2 only up to lb2+nearBound: attempts near
                        // the lower bound are ~100x cheaper than far above it,
                        // and only near-bound states can beat the incumbent
  refine: true,         // after a first-found success, IDA*-refine that state
  refineNodes: 100000,  // v3b: was 60000
  maxTotal: 22,         // we only care about solutions up to this length
  // Phase-1 depths ASCENDING: good states (small phase-2) live at SHALLOW
  // phase-1 depth — a state near the solution path is reached by a short
  // phase-1 prefix (the i005 19-move solution splits at d1=8..19). Shallow
  // depths are also cheap to enumerate fully (tiny pools), so they must run
  // BEFORE the expensive d1=12/13 pools eat the axis budget. (A G1 state
  // skipped as "reached shallower" is collected by its own depth's pass.)
  d1Order: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
};
// Chunks enumerated per phase-1 depth (more volume where good states live).
function chunksFor(d1) {
  if (d1 === 12) return 20;
  if (d1 === 11 || d1 === 13) return 16;
  if (d1 === 10) return 4;
  if (d1 === 9) return 2;
  return 1;
}

// The six quarter turns (cubejs's BASIC): corners URF=0,UFL=1,ULB=2,UBR=3,
// DFR=4,DLF=5,DBL=6,DRB=7; edges UR=0,UF=1,UL=2,UB=3,DR=4,DF=5,DL=6,DB=7,
// FR=8,FL=9,BL=10,BR=11. new[to] = old[perm[to]], orientation added mod 3 / 2.
const B_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const B_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const B_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const B_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions of each cubie in Kociemba's facelet order (U,R,F,D,L,B).
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** Solved cubie state. */
export function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
export function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
/** Apply face f quarter-turn `times` times to cubie state c, in place. */
export function applyBasic(c, f, times) {
  const cp = B_CP[f], co = B_CO[f], ep = B_EP[f], eo = B_EO[f];
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let t = 0; t < 8; t++) { const fr = cp[t]; ncp[t] = c.cp[fr]; nco[t] = (c.co[fr] + co[t]) % 3; }
    for (let t = 0; t < 12; t++) { const fr = ep[t]; nep[t] = c.ep[fr]; neo[t] = (c.eo[fr] + eo[t]) % 2; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
  return c;
}
/** Apply move number m (0..17) to cubie state c, in place. */
export function applyMove(c, m) { return applyBasic(c, (m / 3) | 0, (m % 3) + 1); }
/** Apply a list of move numbers to cubie state c, in place. */
export function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }

/** The 54-letter facelet string of cubie state c. */
export function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CCOL[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = ECOL[c.ep[i]][n];
  return out.join('');
}
/** The cube a 54-letter facelet string names, or null when it names none. */
export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CF[i][(ori + 1) % 3]];
    const col2 = s[CF[i][(ori + 2) % 3]];
    const j = CCOL.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]];
    const b = s[EF[i][1]];
    let j = ECOL.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = ECOL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
/** Parse a move string into move numbers, or null. */
export function parseMoves(text) {
  const out = [];
  for (const tok of text.split(/\s+/)) {
    if (tok === '') continue;
    const m = /^([URFDLB])([2']?)$/.exec(tok);
    if (m === null) return null;
    out.push(FACES.indexOf(m[1]) * 3 + (m[2] === '' ? 0 : m[2] === '2' ? 1 : 2));
  }
  return out;
}
export function movesToString(moves) { return moves.map((m) => MOVE_NAMES[m]).join(' '); }

// ---------- Coordinates ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = new Array(13).fill(0);
  for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
function twistOfArr(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function twistToArr(t, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipOfArr(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function flipToArr(f, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; s += eo[i]; f = (f / 2) | 0; }
  eo[11] = s % 2;
}
/** Combination rank (0..494) of the 4 slice-edge positions; solved state is 0. */
function sliceOfArr(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return CNK[11 - pos[3]][1] + CNK[11 - pos[2]][2] + CNK[11 - pos[1]][3] + CNK[11 - pos[0]][4];
}
function sliceToMask(s) {
  let mask = 0;
  let r = s;
  for (let k = 4; k >= 1; k--) {
    let q = k - 1;
    while (CNK[q + 1][k] <= r) q++;
    mask |= 1 << (11 - q);
    r -= CNK[q][k];
  }
  return mask;
}
function permOfArr(a, n) {
  let idx = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permToArr(idx, n, a) {
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = (idx / f) | 0;
    idx %= f;
    a[i] = rest.splice(c, 1)[0];
  }
}
/** All six coordinates of a cubie state. */
export function coordsOf(c) {
  return {
    tw: twistOfArr(c.co), fl: flipOfArr(c.eo), sl: sliceOfArr(c.ep),
    cp: permOfArr(c.cp, 8), ep: permOfArr(c.ep.slice(0, 8), 8),
    sl2: permOfArr(c.ep.slice(8, 12).map((v) => v - 8), 4),
  };
}

// ---------- Move tables (built once at startup) ----------
// Indexed [coord * 18 + move]. CP/EP/S2 tables are only valid for phase-2
// moves in the edge case (a quarter turn of R/L/F/B moves slice edges across
// the UD/slice partition); the search only uses them where they are valid.
let TW_MOVE, FL_MOVE, SL_MOVE, CP_MOVE, EP_MOVE, S2_MOVE;

function buildMoveTables() {
  TW_MOVE = new Uint16Array(2187 * 18);
  FL_MOVE = new Uint16Array(2048 * 18);
  SL_MOVE = new Uint16Array(495 * 18);
  CP_MOVE = new Uint16Array(40320 * 18);
  EP_MOVE = new Uint16Array(40320 * 18);
  S2_MOVE = new Uint16Array(24 * 18);
  const co = new Int8Array(8), w1 = new Int8Array(12), w2 = new Int8Array(12);
  const eo = new Int8Array(12);
  const pa = new Int8Array(12), pb = new Int8Array(12);
  for (let t = 0; t < 2187; t++) {
    twistToArr(t, co);
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, times = (m % 3) + 1;
      for (let i = 0; i < 8; i++) w1[i] = co[i];
      let cur = w1, nxt = w2;
      for (let k = 0; k < times; k++) {
        for (let i = 0; i < 8; i++) nxt[i] = (cur[B_CP[f][i]] + B_CO[f][i]) % 3;
        const tmp = cur; cur = nxt; nxt = tmp;
      }
      TW_MOVE[t * 18 + m] = twistOfArr(cur);
    }
  }
  for (let f = 0; f < 2048; f++) {
    flipToArr(f, eo);
    for (let m = 0; m < 18; m++) {
      const fa = (m / 3) | 0, times = (m % 3) + 1;
      for (let i = 0; i < 12; i++) w1[i] = eo[i];
      let cur = w1, nxt = w2;
      for (let k = 0; k < times; k++) {
        for (let i = 0; i < 12; i++) nxt[i] = (cur[B_EP[fa][i]] + B_EO[fa][i]) % 2;
        const tmp = cur; cur = nxt; nxt = tmp;
      }
      FL_MOVE[f * 18 + m] = flipOfArr(cur);
    }
  }
  for (let s = 0; s < 495; s++) {
    const mask = sliceToMask(s);
    for (let m = 0; m < 18; m++) {
      let cur = mask;
      const f = (m / 3) | 0, times = (m % 3) + 1;
      for (let k = 0; k < times; k++) {
        let nm = 0;
        for (let t = 0; t < 12; t++) if (cur & (1 << B_EP[f][t])) nm |= 1 << t;
        cur = nm;
      }
      const pos = [];
      for (let i = 0; i < 12; i++) if (cur & (1 << i)) pos.push(i);
      SL_MOVE[s * 18 + m] = CNK[11 - pos[3]][1] + CNK[11 - pos[2]][2] + CNK[11 - pos[1]][3] + CNK[11 - pos[0]][4];
    }
  }
  for (let c = 0; c < 40320; c++) {
    permToArr(c, 8, pa);
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, times = (m % 3) + 1;
      for (let i = 0; i < 8; i++) w1[i] = pa[i];
      let cur = w1, nxt = w2;
      for (let k = 0; k < times; k++) {
        for (let i = 0; i < 8; i++) nxt[i] = cur[B_CP[f][i]];
        const tmp = cur; cur = nxt; nxt = tmp;
      }
      CP_MOVE[c * 18 + m] = permOfArr(cur, 8);
    }
  }
  for (let e = 0; e < 40320; e++) {
    permToArr(e, 8, pa);
    pa[8] = 8; pa[9] = 9; pa[10] = 10; pa[11] = 11;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, times = (m % 3) + 1;
      for (let i = 0; i < 12; i++) w1[i] = pa[i];
      let cur = w1, nxt = w2;
      for (let k = 0; k < times; k++) {
        for (let i = 0; i < 12; i++) nxt[i] = cur[B_EP[f][i]];
        const tmp = cur; cur = nxt; nxt = tmp;
      }
      EP_MOVE[e * 18 + m] = permOfArr(cur, 8);
    }
  }
  for (let s = 0; s < 24; s++) {
    permToArr(s, 4, pa);
    for (let i = 0; i < 4; i++) pa[i] += 8;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0, times = (m % 3) + 1;
      for (let i = 0; i < 8; i++) pb[i] = i;
      for (let i = 0; i < 4; i++) pb[8 + i] = pa[i];
      let cur = pb;
      const tmp12 = new Int8Array(12);
      for (let k = 0; k < times; k++) {
        for (let i = 0; i < 12; i++) tmp12[i] = cur[B_EP[f][i]];
        for (let i = 0; i < 12; i++) cur[i] = tmp12[i];
      }
      const s4 = [cur[8] - 8, cur[9] - 8, cur[10] - 8, cur[11] - 8];
      S2_MOVE[s * 18 + m] = permOfArr(s4, 4);
    }
  }
}

// ---------- Pruning tables (BFS, built once at startup) ----------
// SF[flip*495+slice], ST[twist*495+slice], TF[twist*2048+flip] for phase 1;
// SC[cornPerm*24+slice2], SE[edgePerm*24+slice2] for phase 2. 255 = unseen.
let SF_PRUN, ST_PRUN, TF_PRUN, SC_PRUN, SE_PRUN;

function buildPruningTables() {
  // (flip, slice)
  SF_PRUN = new Uint8Array(2048 * 495).fill(255);
  SF_PRUN[0] = 0;
  {
    const q = new Int32Array(2048 * 495);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const s = q[head++];
      const d = SF_PRUN[s];
      const fl = (s / 495) | 0, sl = s % 495;
      const b1 = fl * 18, b2 = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = FL_MOVE[b1 + m] * 495 + SL_MOVE[b2 + m];
        if (SF_PRUN[ns] === 255) { SF_PRUN[ns] = d + 1; q[tail++] = ns; }
      }
    }
  }
  // (twist, slice)
  ST_PRUN = new Uint8Array(2187 * 495).fill(255);
  ST_PRUN[0] = 0;
  {
    const q = new Int32Array(2187 * 495);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const s = q[head++];
      const d = ST_PRUN[s];
      const tw = (s / 495) | 0, sl = s % 495;
      const b1 = tw * 18, b2 = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = TW_MOVE[b1 + m] * 495 + SL_MOVE[b2 + m];
        if (ST_PRUN[ns] === 255) { ST_PRUN[ns] = d + 1; q[tail++] = ns; }
      }
    }
  }
  // (twist, flip)
  TF_PRUN = new Uint8Array(2187 * 2048).fill(255);
  TF_PRUN[0] = 0;
  {
    const q = new Int32Array(2187 * 2048);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const s = q[head++];
      const d = TF_PRUN[s];
      const tw = (s / 2048) | 0, fl = s % 2048;
      const b1 = tw * 18, b2 = fl * 18;
      for (let m = 0; m < 18; m++) {
        const ns = TW_MOVE[b1 + m] * 2048 + FL_MOVE[b2 + m];
        if (TF_PRUN[ns] === 255) { TF_PRUN[ns] = d + 1; q[tail++] = ns; }
      }
    }
  }
  // (corner perm, slice2) — phase-2 moves only
  SC_PRUN = new Uint8Array(40320 * 24).fill(255);
  SC_PRUN[0] = 0;
  {
    const q = new Int32Array(40320 * 24);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const s = q[head++];
      const d = SC_PRUN[s];
      const cp = (s / 24) | 0, sl2 = s % 24;
      const b1 = cp * 18, b2 = sl2 * 18;
      for (let i = 0; i < P2_MOVES.length; i++) {
        const m = P2_MOVES[i];
        const ns = CP_MOVE[b1 + m] * 24 + S2_MOVE[b2 + m];
        if (SC_PRUN[ns] === 255) { SC_PRUN[ns] = d + 1; q[tail++] = ns; }
      }
    }
  }
  // (edge perm, slice2) — phase-2 moves only
  SE_PRUN = new Uint8Array(40320 * 24).fill(255);
  SE_PRUN[0] = 0;
  {
    const q = new Int32Array(40320 * 24);
    let head = 0, tail = 0;
    q[tail++] = 0;
    while (head < tail) {
      const s = q[head++];
      const d = SE_PRUN[s];
      const ep = (s / 24) | 0, sl2 = s % 24;
      const b1 = ep * 18, b2 = sl2 * 18;
      for (let i = 0; i < P2_MOVES.length; i++) {
        const m = P2_MOVES[i];
        const ns = EP_MOVE[b1 + m] * 24 + S2_MOVE[b2 + m];
        if (SE_PRUN[ns] === 255) { SE_PRUN[ns] = d + 1; q[tail++] = ns; }
      }
    }
  }
}

/** Build all tables (move + pruning). Call once before solving. */
export function initTables() {
  buildMoveTables();
  buildPruningTables();
}

/** Max depths reached by each pruning table (diagnostics). */
export function pruningStats() {
  const max = (a) => { let m = 0, unseen = 0; for (let i = 0; i < a.length; i++) { if (a[i] === 255) unseen++; else if (a[i] > m) m = a[i]; } return { max: m, unseen }; };
  return {
    sliceFlip: max(SF_PRUN), sliceTwist: max(ST_PRUN), twistFlip: max(TF_PRUN),
    sliceCorn: max(SC_PRUN), sliceEdge: max(SE_PRUN),
  };
}
/** Tables, for tests/diagnostics. */
export function debugTables() {
  return { TW_MOVE, FL_MOVE, SL_MOVE, CP_MOVE, EP_MOVE, S2_MOVE, SF_PRUN, ST_PRUN, TF_PRUN, SC_PRUN, SE_PRUN };
}

// ---------- Two-phase IDA* search (v2) ----------
// Shared mutable search state. Phase 1 tracks twist/flip/slice (+corner perm,
// valid for all 18 moves); edge-perm coordinates are derived at each G1 state
// by replaying the phase-1 path on the root cube's edge permutation (a quarter
// turn of R/L/F/B moves slice edges across the UD/slice partition, so the
// edge tables are only valid inside phase 2).
let NODES = 0;        // nodes used for the current cube (all axes)
let NODE_LIMIT = 0;   // node cap for the current axis
let ABORT = false;    // axis budget exhausted
let ATTEMPT_END = Infinity; // node deadline for the current phase-2 attempt
let ATT_ABORT = false;      // current phase-2 attempt hit its own cap
let qCp = 0, qEp = 0, qS2 = 0; // phase-2 coordinates
let SOL_DEPTH = 0; // depth at which dfs2 found the solved state
let ROOT_CUBE = null; // cubie state of the cube being solved (this axis)
const P2PATH = new Int8Array(32); // phase-2 path buffer (depth-indexed)

/** Diagnostics (reset by solveCube). */
export const DBG = { enumStates: 0, p2attempts: 0, p2success: 0, candidates: 0, axisUsed: [] };

// Phase-1 enumerator: iterative DFS over G1 states at exactly `target` moves.
// Resumable: each next() call returns the next state ({path, cp}) or null when
// the (pruned) tree is exhausted. A G1 state reached shallower than `target`
// is skipped — it is collected by the pass for its own depth instead.
function createEnum1(tw0, fl0, sl0, cp0, target) {
  // Stack frames: {depth, nextMove, lastFace, tw, fl, sl, cp}.
  const stack = [{ depth: 0, nextMove: 0, lastFace: -1, tw: tw0, fl: fl0, sl: sl0, cp: cp0 }];
  const path = new Int8Array(16);
  let exhausted = false;
  function prun(tw, fl, sl) {
    const a = SF_PRUN[fl * 495 + sl];
    const b = ST_PRUN[tw * 495 + sl];
    const c = TF_PRUN[tw * 2048 + fl];
    let p = a > b ? a : b;
    if (c > p) p = c;
    return p;
  }
  function next() {
    if (exhausted) return null;
    while (stack.length > 0) {
      if (++NODES > NODE_LIMIT) { ABORT = true; return null; }
      const fr = stack[stack.length - 1];
      if (fr.nextMove >= 18) { stack.pop(); continue; }
      const m = fr.nextMove++;
      const f = (m / 3) | 0;
      if (f === fr.lastFace) continue;
      if (fr.lastFace >= 0 && f === OPP[fr.lastFace] && f < fr.lastFace) continue;
      const ntw = TW_MOVE[fr.tw * 18 + m];
      const nfl = FL_MOVE[fr.fl * 18 + m];
      const nsl = SL_MOVE[fr.sl * 18 + m];
      const ncp = CP_MOVE[fr.cp * 18 + m];
      const nd = fr.depth + 1;
      if (prun(ntw, nfl, nsl) > target - nd) continue;
      if (ntw === 0 && nfl === 0 && nsl === 0) {
        if (nd === target) {
          path[fr.depth] = m;
          const out = [];
          for (let i = 0; i < target; i++) out.push(path[i]);
          return { path: out, cp: ncp };
        }
        continue; // reached G1 shallower: collected by its own depth's pass
      }
      if (nd === target) continue;
      path[fr.depth] = m;
      stack.push({ depth: nd, nextMove: 0, lastFace: f, tw: ntw, fl: nfl, sl: nsl, cp: ncp });
    }
    exhausted = true;
    return null;
  }
  return { next, get exhausted() { return exhausted; } };
}

// Edge-perm coordinates of the G1 state reached by `path` from the root cube.
function edgeCoordsOfPath(path) {
  let ep = ROOT_CUBE.ep.slice();
  for (const m of path) {
    const f = (m / 3) | 0, times = (m % 3) + 1;
    for (let k = 0; k < times; k++) {
      const nep = new Array(12);
      for (let t = 0; t < 12; t++) nep[t] = ep[B_EP[f][t]];
      ep = nep;
    }
  }
  return { ep: permOfArr(ep.slice(0, 8), 8), sl2: permOfArr(ep.slice(8, 12).map((v) => v - 8), 4) };
}

// Phase 2 DFS: solve within G1. Returns true on success (path in P2PATH).
function dfs2(depth, maxDepth, lastFace) {
  if (++NODES > NODE_LIMIT) { ABORT = true; return false; }
  if (NODES > ATTEMPT_END) { ATT_ABORT = true; return false; }
  const a = SC_PRUN[qCp * 24 + qS2];
  const b = SE_PRUN[qEp * 24 + qS2];
  if ((a > b ? a : b) > maxDepth - depth) return false;
  if (qCp === 0 && qEp === 0 && qS2 === 0) { SOL_DEPTH = depth; return true; }
  if (depth === maxDepth) return false;
  for (let i = 0; i < P2_MOVES.length; i++) {
    const m = P2_MOVES[i];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    const oCp = qCp, oEp = qEp, oS2 = qS2;
    qCp = CP_MOVE[oCp * 18 + m];
    qEp = EP_MOVE[oEp * 18 + m];
    qS2 = S2_MOVE[oS2 * 18 + m];
    P2PATH[depth] = m;
    const r = dfs2(depth + 1, maxDepth, f);
    qCp = oCp; qEp = oEp; qS2 = oS2;
    if (r) return true;
    if (ABORT || ATT_ABORT) return false;
  }
  return false;
}

// Phase 2, first-found: ONE DFS at `limit`, taking the first solution it
// reaches. Cheap when a solution exists near the limit (it dives straight
// there); a failure must exhaust the pruned tree, so it is node-capped.
// The pruning tables underestimate the true phase-2 length by several moves,
// so per-state IDA* is unaffordable — the incumbent mechanism, not IDA*,
// is what shortens solutions across states.
function phase2First(cp0, ep0, sl20, limit) {
  if (limit < 0) return null;
  if (Math.max(SC_PRUN[cp0 * 24 + sl20], SE_PRUN[ep0 * 24 + sl20]) > limit) return null;
  ATT_ABORT = false;
  ATTEMPT_END = NODES + TUNE.p2AttemptNodes;
  qCp = cp0; qEp = ep0; qS2 = sl20;
  DBG.p2attempts++;
  if (dfs2(0, limit, -1)) {
    DBG.p2success++;
    const out = [];
    for (let i = 0; i < SOL_DEPTH; i++) out.push(P2PATH[i]);
    return out;
  }
  return null;
}

// Phase 2 iterative deepening: the SHORTEST phase-2 solution up to `limit`,
// or null. One node cap covers the whole attempt. Used only to refine a
// state that already produced the incumbent — never as the main attempt.
function phase2IDA(cp0, ep0, sl20, limit, nodeCap) {
  if (limit < 0) return null;
  const lb = Math.max(SC_PRUN[cp0 * 24 + sl20], SE_PRUN[ep0 * 24 + sl20]);
  ATT_ABORT = false;
  ATTEMPT_END = NODES + nodeCap;
  for (let d = lb; d <= limit; d++) {
    qCp = cp0; qEp = ep0; qS2 = sl20;
    DBG.p2attempts++;
    if (dfs2(0, d, -1)) {
      DBG.p2success++;
      const out = [];
      for (let i = 0; i < SOL_DEPTH; i++) out.push(P2PATH[i]);
      return out;
    }
    if (ABORT || ATT_ABORT) return null;
  }
  return null;
}

// Solve one cube on one axis: best solution of length at most maxTotal.
// If stopOnFirst, return the first solution found (emergency fallback).
function solveAxis(cube, maxTotal, stopOnFirst = false) {
  ROOT_CUBE = cube;
  const coords = coordsOf(cube);
  if (coords.tw === 0 && coords.fl === 0 && coords.sl === 0 && coords.cp === 0 && coords.ep === 0 && coords.sl2 === 0) return [];
  let best = null;
  let bestLen = maxTotal + 1;
  const seen = new Set();
  for (const d1 of TUNE.d1Order) {
    if (ABORT) break;
    if (d1 > maxTotal || d1 > TUNE.maxD1) continue;
    if (d1 >= bestLen) continue; // even a zero-length phase 2 cannot beat best
    const en = createEnum1(coords.tw, coords.fl, coords.sl, coords.cp, d1);
    let chunks = 0;
    const maxChunks = chunksFor(d1);
    while (chunks < maxChunks && !en.exhausted) {
      if (ABORT) break;
      chunks++;
      const chunkStartNodes = NODES;
      const chunk = [];
      let enumerated = 0;
      while (chunk.length < TUNE.chunkStates && !en.exhausted) {
        if (ABORT) break;
        if (NODES - chunkStartNodes > 2500000) break; // per-chunk enumeration cap
        const st = en.next();
        if (st === null) break;
        if (ABORT) break;
        enumerated++;
        const ec = edgeCoordsOfPath(st.path);
        const key = st.cp * 967680 + ec.ep * 24 + ec.sl2;
        if (seen.has(key)) continue;
        seen.add(key);
        const lb2 = Math.max(SC_PRUN[st.cp * 24 + ec.sl2], SE_PRUN[ec.ep * 24 + ec.sl2]);
        if (d1 + lb2 >= bestLen) continue;
        chunk.push({ path: st.path, cp: st.cp, ep: ec.ep, sl2: ec.sl2, lb: d1 + lb2, lb2 });
      }
      DBG.enumStates += enumerated;
      DBG.candidates += chunk.length;
      if (chunk.length === 0) {
        if (en.exhausted) break;
        continue;
      }
      chunk.sort((a, b) => (a.lb - b.lb) || (a.path.length - b.path.length));
      const tries = Math.min(chunk.length, TUNE.chunkTries);
      for (let i = 0; i < tries; i++) {
        if (ABORT) break;
        const cd = chunk[i];
        if (cd.lb >= bestLen) continue;
        // Near-bound attempt: only look for a phase-2 within nearBound of the
        // lower bound — far-above-bound attempts cost ~100x more per success.
        const lim = Math.min(bestLen - cd.path.length - 1, cd.lb2 + TUNE.nearBound);
        const r2 = phase2First(cd.cp, cd.ep, cd.sl2, lim);
        if (r2) {
          best = cd.path.concat(r2);
          bestLen = best.length;
          if (stopOnFirst) return best;
          if (TUNE.refine && !ABORT) {
            // Shorten this same state's phase 2 (it may be 1-3 longer than its best).
            const r2b = phase2IDA(cd.cp, cd.ep, cd.sl2, r2.length - 1, TUNE.refineNodes);
            if (r2b) {
              best = cd.path.concat(r2b);
              bestLen = best.length;
            }
          }
        }
      }
    }
  }
  return best;
}

// ---------- Multi-axis (whole-cube rotation) ----------
// A rotation is a 3D rotation of facelet positions plus a face (colour)
// permutation. The rotated cube C' has facelet string s'[P(p)] = rho(s[p]);
// solving C' and mapping each move's face back by rho^-1 solves C.
// (Verified against the kit's Cube class: rotating a U-move state by ROT_A
// gives the F-move state, and the conjugation invariant holds on random
// scrambles.)
function posCoords(f, r, c) {
  switch (f) {
    case 0: return [c - 2, 2, r - 2];
    case 1: return [2, 2 - r, 2 - c];
    case 2: return [c - 2, 2 - r, 2];
    case 3: return [c - 2, -2, 2 - r];
    case 4: return [-2, 2 - r, c - 2];
    case 5: return [2 - c, 2 - r, -2];
    default: throw new Error('bad face');
  }
}
const COORD2POS = new Map();
for (let f = 0; f < 6; f++) for (let r = 1; r <= 3; r++) for (let c = 1; c <= 3; c++) {
  COORD2POS.set(posCoords(f, r, c).join(','), 9 * f + (r - 1) * 3 + (c - 1));
}
function rotPos(rot) {
  const P = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 1; r <= 3; r++) for (let c = 1; c <= 3; c++) {
    const [x, y, z] = posCoords(f, r, c);
    P[9 * f + (r - 1) * 3 + (c - 1)] = COORD2POS.get(rot(x, y, z).join(','));
  }
  return P;
}
// ROT_A: about the x-axis +90deg, U->F, F->D, D->B, B->U (new U/D axis = old F/B).
// ROT_B: about the z-axis -90deg, U->R, R->D, D->L, L->U (new U/D axis = old R/L).
const ROT_A = { P: rotPos((x, y, z) => [x, -z, y]), rho: [2, 1, 3, 5, 4, 0] };
const ROT_B = { P: rotPos((x, y, z) => [y, -x, z]), rho: [1, 3, 2, 4, 0, 5] };
function invertPi(pi) {
  const inv = new Array(6);
  for (let i = 0; i < 6; i++) inv[pi[i]] = i;
  return inv;
}
function conjugateCube(cube, R) {
  const s = toFacelets(cube);
  const out = new Array(54);
  for (let p = 0; p < 54; p++) out[R.P[p]] = FACES[R.rho[FACES.indexOf(s[p])]];
  return fromFacelets(out.join(''));
}
function mapMoveBack(m, invRho) {
  return invRho[(m / 3) | 0] * 3 + (m % 3);
}

/**
 * Solve a cube (cubie state). Tries the three axes (U/D, F/B, R/L), keeping
 * the shortest solution; later axes only search for strictly shorter ones.
 * nodeBudget: total deterministic node budget for this cube (all axes).
 * Returns a move list, [] for a solved cube, or null when nothing was found.
 */
export function solveCube(cube, nodeBudget) {
  NODES = 0;
  ABORT = false;
  ATT_ABORT = false;
  ATTEMPT_END = Infinity;
  DBG.enumStates = 0; DBG.p2attempts = 0; DBG.p2success = 0; DBG.candidates = 0; DBG.axisUsed = [];
  if (isSolved(cube)) return [];
  let best = null;
  let bestLen = Infinity;
  const axes = [null, ROT_A, ROT_B];
  const fracs = [0.5, 0.25, 0.25];
  for (let a = 0; a < axes.length; a++) {
    const R = axes[a];
    const maxT = bestLen === Infinity ? TUNE.maxTotal : bestLen - 1;
    if (maxT < 1) break;
    const target = R === null ? cube : conjugateCube(cube, R);
    if (target === null) continue;
    const usedBefore = NODES;
    NODE_LIMIT = Math.min(nodeBudget, NODES + Math.floor(nodeBudget * fracs[a]));
    ABORT = false;
    const r = solveAxis(target, maxT);
    DBG.axisUsed.push(NODES - usedBefore);
    if (r) {
      const mapped = R === null ? r : r.map((m) => mapMoveBack(m, invertPi(R.rho)));
      if (mapped.length < bestLen) { best = mapped; bestLen = mapped.length; }
    }
    if (ABORT && NODES >= nodeBudget) break;
  }
  if (best === null && NODES < nodeBudget) {
    // Emergency: any solution at all, up to 26 moves, on the identity axis.
    ABORT = false;
    ATTEMPT_END = Infinity;
    NODE_LIMIT = nodeBudget;
    const savedChunks = TUNE.chunksPerD1, savedStates = TUNE.chunkStates, savedTries = TUNE.chunkTries;
    TUNE.chunksPerD1 = 1; TUNE.chunkStates = 200; TUNE.chunkTries = 20;
    const r = solveAxis(cube, 26, true);
    TUNE.chunksPerD1 = savedChunks; TUNE.chunkStates = savedStates; TUNE.chunkTries = savedTries;
    if (r) best = r;
  }
  return best;
}

/** Nodes used by the last solveCube call (for diagnostics). */
export function lastNodeCount() { return NODES; }

/** Solve one cube with the identity axis only (debug/testing). */
export function solveSingleAxis(cube, nodeBudget, maxTotal = TUNE.maxTotal) {
  NODES = 0;
  ABORT = false;
  ATT_ABORT = false;
  ATTEMPT_END = Infinity;
  NODE_LIMIT = nodeBudget;
  DBG.enumStates = 0; DBG.p2attempts = 0; DBG.p2success = 0; DBG.candidates = 0; DBG.axisUsed = [];
  if (isSolved(cube)) return [];
  return solveAxis(cube, maxTotal);
}
