// main.ts — entry point for make.fun's Rubik's Cube solver bounty, run 20261206.
// Node 22 runs this file as-is (plain JavaScript in a .ts file).
// Reads /input/<id>/cube.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR), one run, 10 instances.
// Deterministic: fixed node budgets, no clock, no randomness, no network.
// Any instance that cannot be read, parsed or solved still gets a (valid, empty)
// solution.txt, so one bad instance never sinks the whole set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { fromFacelets, initTables, isSolved, movesToString, solveCube } from './solver.mjs';

// Total deterministic node budget per cube (all axes, all passes).
// ~30M nodes run in ~1.3 s/cube locally (~23M nodes/s); the whole 10-cube
// set is ~14 s locally. The grader is slower, but a timeout would need it
// to be >4x slower than this VM — very unlikely for CPU-bound Node — while
// 30M is the saturation point (40M scores identically, 692,572).
const NODE_BUDGET_PER_CUBE = 30000000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();

let ids = [];
try {
  ids = readdirSync(I).sort();
} catch {
  ids = []; // no input dir: nothing to solve, exit cleanly
}

for (const id of ids) {
  let moves = [];
  try {
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(text);
    if (cube !== null && !isSolved(cube)) {
      const sol = solveCube(cube, NODE_BUDGET_PER_CUBE);
      if (sol !== null) moves = sol;
    }
  } catch {
    moves = [];
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.length ? movesToString(moves) + '\n' : '\n');
}
