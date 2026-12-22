import test from 'node:test';
import assert from 'node:assert/strict';
import facts from '../data/facts.js';
import { FLOOR, cassette } from '../js/models/floor.js';
import { at, erfc, furnace, inside, GLUED, GROUTED, SHELL, lost } from '../js/models/fire.js';

const c = facts.floors.iso834_120min_fire_crossover;
const near = (x, y, tol) => assert.ok(Math.abs(x - y) <= tol, `${x} against ${y}`);

test('two hours in the furnace match the certificate', () => {
  const a = at(120);
  near(a.need, c.H_fire_120min_demand_kN, 0.01); near(a.ours, c.T_protected_channel_120min_C, 0.05); near(a.glue, c.T_unprotected_20mm_epoxy_120min_C, 0.05);
  near(a.gluedHolds, c.H_cap_epoxy_only_120min_kN, 0.005); near(a.oursHolds, c.H_cap_hybrid_fesma_mortar_120min_kN, 0.3);
});
test('the furnace follows the ISO 834 curve', () => { near(furnace(0), 20, 1e-9); near(furnace(120), 1049, 0.05); near(furnace(60), 945.3, 0.05); });
test('the error function is right', () => { near(erfc(0), 1, 1e-12); near(erfc(0.5), 0.4795001222, 1e-9); near(erfc(2), 0.004677734981, 1e-9); near(erfc(4), 1.541725790e-8, 1e-13); });
test('heat arrives later deeper down, and only ever rises', () => {
  for (let t = 1; t < 120; t++) { assert.ok(inside(GLUED, t) > inside(GROUTED, t)); assert.ok(inside(GROUTED, t + 1) >= inside(GROUTED, t)); }
});
test('glue gives way early, ours lasts the two hours', () => { assert.ok(lost(15) > 1 && lost(15) < 10); assert.equal(lost(15, 'ours'), null); assert.ok(lost(75, 'ours') !== null); });
test('figures written into the text are the ones the sums give', () => {
  const a = at(120); near(a.oursHolds / a.need, 3.3, 0.05); near(a.oursHolds - 2592 * 0.65, 2218, 0.5);
  near(a.shell, 513, 0.5); assert.equal(SHELL, FLOOR.shell);
  assert.ok(cassette({ live: 34.1 }).squeeze > 50 && cassette({ live: 33.8 }).squeeze < 50);      // the arch crushes at about 34 kPa
});
