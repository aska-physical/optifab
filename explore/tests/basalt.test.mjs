import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as M from '../js/models/basalt.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling;

test('size of the store matches the certificate and the study', () => {
  near(M.density(d.basalt_battery_volume_m3), 225.5, 0.05); // docs/ENGINEERING_STUDIES.md, table II.2
  near(M.impliedHeat(d.basalt_media_mass_tonnes), 1.23, 0.005);
});
test('the declared yearly cost of rock equals the rock alone spread over 50 years', () => { near(d.basalt_media_cost_usd / M.FULL_KWH / 50, d.annualized_capex_basalt_usd_kWh, 5e-4); });
test('rock is hot above the front, cool below it, and never outside the range', () => {
  for (const s of [0, 0.25, 0.5, 0.75, 1]) for (let y = 0; y <= 1; y += 0.05) { const t = M.rockTemp(y, s); assert.ok(t >= 100 && t <= 600); assert.ok(M.rockTemp(y + 0.05, s) >= t); }
  near(M.rockTemp(0.5, 0.5), 350, 1e-9); near(M.rockTemp(0, 1), 600, 0); near(M.rockTemp(1, 0), 100, 0);
});
test('a half-full bed holds half the heat', () => { let e = 0; const n = 2000; for (let i = 0; i < n; i++) e += (M.rockTemp((i + 0.5) / n, 0.5) - 100) / 500 / n; near(e, 0.5, 1e-6); });
test('the example day fills the store in the cheap hours and empties it in the evening', () => {
  let e = 0; for (let h = 22; h < 30; h += 0.25) e = M.step(e, M.plan(h % 24), 0.25); near(e, M.FULL_KWH, 1e-6); near(M.fillRate(M.hoursIn(M.CHEAP)), 2.5, 1e-9);
  for (let h = 6; h < 22; h += 0.25) e = M.step(e, M.plan(h), 0.25); near(e, 0, 1e-6);
});
test('what the panel prints is what the certificate says', async () => {
  const s = (await import('../js/stations/basalt.js')).default, text = JSON.stringify([s.value, s.hood]);
  for (const v of [`$${(d.basalt_media_cost_usd / M.FULL_KWH).toFixed(2)}`, `${Math.round(d.basalt_media_mass_tonnes)} tonnes`, `${Math.round(d.basalt_battery_volume_m3)} m³`, String(d.annualized_capex_basalt_usd_kWh), String(d.annualized_capex_liion_usd_kWh), `${(d.annualized_capex_liion_usd_kWh / d.annualized_capex_basalt_usd_kWh).toFixed(1)} times`, `${(d.annualized_capex_liion_usd_kWh * 50).toFixed(2)} dollars over 50 years`]) assert.ok(text.includes(v), v);
});
