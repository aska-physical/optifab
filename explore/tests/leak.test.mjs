import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { shift, rib, impedance, wetFor, DRY, SOAKED, PITCHES_KHZ } from '../js/models/leak.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const c = F.floors.embodied_carbon_and_eis_leak_twin;

test('a soaked rib shifts the 50 kHz reading as certified', () => near(Math.abs(shift(1)), c.eis_50khz_coolant_leak_reactance_shift_pct, 0.005));
test('a loaded rib does not shift it', () => { near(shift(0, true), c.eis_50khz_rack_load_crosstalk_pct, 0.00005); near(shift(1, true), shift(1), 1e-6); });
test('the shift grows steadily with wetness', () => { let last = 0; for (let w = 0.05; w <= 1; w += 0.05) { const s = Math.abs(shift(w)); assert.ok(s > last); last = s; } });
test('the ends of the slider are the two certified ribs', () => {
  for (const f of PITCHES_KHZ) { near(impedance(f, rib(0)).im, impedance(f, DRY).im, 1e-12); near(impedance(f, rib(1)).im, impedance(f, SOAKED).im, 1e-9); }
  near(impedance(1e-9, DRY).re, 640, 0.01); near(Math.abs(shift(wetFor(10))), 10, 1e-6);
});
test('load adds the same resistance at every pitch, about 0.14 ohm', () => { for (const f of PITCHES_KHZ) { const a = impedance(f, rib(0, true)), b = impedance(f, DRY); near(a.re - b.re, 0.1386, 1e-6); near(a.im, b.im, 1e-9); } });
