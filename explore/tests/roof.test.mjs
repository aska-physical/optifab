import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import * as R from '../js/models/roof.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_1_funicular_radiative_roof;

test('the strip at its design load matches the certificate', () => {
  const s = R.strip(R.Q_DESIGN);
  near(s.H, d.H_service_kN, 0.005); near(s.squeeze, d.fc_crown_MPa, 0.005); near(s.sag, d.delta_vault_mm, 0.005);
  near((R.SPAN * 1000) / s.sag, d.span_over_delta_vault, 0.05);
  near(R.FC_ALLOW, d.fc_allow_service_MPa, 0.005); near(R.DEAD_KG, d.dead_mass_kg_m2, 0.005);
  near((1 - R.DEAD_KG / R.ORDINARY_KG) * 100, d.mass_reduction_vs_460kg_ballasted_roof_pct, 0.005);
});
test('the glass-fibre string cracks the crown, and no string is worse', () => {
  near(R.strip(R.Q_DESIGN, 'glass').pull, d.ft_crown_passive_gfrp_MPa, 0.005);
  for (const q of [0, 5, 11.5, 30]) assert.ok(R.strip(q, 'glass').pull > R.CRACK && R.strip(q, 'none').pull > R.strip(q, 'glass').pull);
});
test('uplift matches, and weight alone does not hold the ordinary roof', () => {
  near(R.uplift(), d.tornado_net_uplift_kN, 0.005);
  assert.ok(d.tornado_tiedown_capacity_kN > 1.5 * R.uplift()); near(R.uplift(R.ORDINARY_KG), 154.09, 0.01);
});
test('our strip passes its limit only well past the design load', () => {
  const a = R.loadAt(R.FC_ALLOW), b = R.loadAt(R.FC_STRENGTH);
  assert.ok(a > 1.9 * R.Q_DESIGN && b > a); near(R.strip(a).squeeze, R.FC_ALLOW, 1e-6);
});
test('small sums', () => { near(R.footSlideToFlat(), 0.0757, 0.0001); near(R.tonnes(R.Q_DESIGN), 84.4, 0.05); near(R.uRoof(), d.U_roof_W_m2K, 0.00005); near((R.DEAD_KG * R.AREA) / 1000, 15.8, 0.05); near((R.SPAN * 1000) / 360, 67, 0.4); });
test('the squeeze dips to 7.6 MPa near 10 kPa and passes the limit at 22.9, as the chart says', () => {
  let low = [0, 99]; for (let q = 0; q < 30; q += 0.1) { const v = R.strip(q).squeeze; if (v < low[1]) low = [q, v]; }
  near(low[0], 10, 0.15); near(low[1], 7.64, 0.01); near(R.strip(0).squeeze, 8.54, 0.01); near(R.loadAt(R.FC_ALLOW), 22.88, 0.01);
});
