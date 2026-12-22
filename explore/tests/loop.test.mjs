import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { genome, objective, margins } from '../js/models/gate.js';
import { steps, ungated, tally, computing, saved } from '../js/models/loop.js';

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
test('the saving is the same computing at two scores, and is what the lower idle load would give', () => {
  const a = objective(P, S, genome(F.runs.search.start)), b = F.bestDesign.objective_ppm, x = saved(F.model, a, b);
  assert.equal(computing(F.model), 68200); assert.ok(Math.abs(x - 431.5) < 1, String(x));
  // 600 kW down to 392 kW for 2,000 hours, with its own cooling on top, is nearly all of it
  const idle = ((F.runs.search.start[3] - F.bestDesign.design.floor_kw) / 1000) * S.low_demand_hours; assert.ok(x > idle && x < idle * 1.05, `${idle}`);
  assert.equal(ungated(F.model, genome(F.runs.search.start)).findIndex((s) => s.room < 0), 0);
});
