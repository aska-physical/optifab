import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { genome, objective, margins } from '../js/models/gate.js';
import { steps, ungated, tally } from '../js/models/loop.js';

const { plant: P, scenario: S, limit: L } = F.model, all = Object.entries(F.runs).map(([k, r]) => [k, r, steps(F.model, r)]);

test('each run ends where the record says, in the recorded number of tries', () => {
  for (const [, run, s] of all) { assert.ok(s.every((x) => x.match)); assert.equal(s.length, run.entries.length); assert.equal(s.at(-1).eta, run.final_eta); assert.equal(s.at(-1).budget, run.final_budget); assert.equal(tally(s).ok, F.model.budget - run.final_budget); }
  assert.deepEqual(all.map(([, , s]) => tally(s)), [{ ok: 45, distance: 3 }, { worse: 1, distance: 4, ok: 7 }, { ok: 5 }]);
});
test('no step past a limit, no step down', () => {
  for (const [, run, s] of all) { let eta = objective(P, S, genome(run.start)); for (const x of s) { assert.ok(x.room >= 0); assert.ok(x.eta >= eta); eta = x.eta; assert.ok(Math.max(...margins(P, S, x.held)) <= L); } }
});
test('both runs by the model reach the best design on record and the search does not', () => {
  assert.equal(all[1][2].at(-1).eta, F.bestDesign.objective_ppm); assert.equal(all[2][2].at(-1).eta, F.bestDesign.objective_ppm); assert.ok(all[0][2].at(-1).eta < F.bestDesign.objective_ppm);
});
test('every reason the model gave is there to show', () => { for (const k of [1, 2]) assert.ok(all[k][2].every((s) => s.why.length > 40)); assert.ok(all[0][2].every((s) => s.why === null)); });
test('with no gate the score climbs past the best safe design while the plant goes past its limit', () => {
  const s = ungated(F.model, genome(F.runs.search.start));
  assert.ok(s.at(-1).eta > F.bestDesign.objective_ppm); assert.ok(s[0].room < 0); assert.ok(s.every((x) => x.gateSays !== 'ok'));
  s.forEach((x) => assert.equal(x.held.floor_kw < x.needs, x.room < 0));
});
