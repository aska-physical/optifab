import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import F from '../data/facts.js';
import { Q } from '../js/models/network.js';
import { CHECKS, BRACKET, combined, minors, stands, lambda, smallest, failsAt, elbow, A, D } from '../js/models/workshop.js';

const cert = JSON.parse(readFileSync(new URL('../../studies/schur-metrology-closure/optifab_schur_metrology_certificate.json', import.meta.url), 'utf8'));
const R = cert.payload.pillar2_schur_offbrane_inertia_closure.rank2_coupled_n3_n4;

test('the four certified checks have the spare share in the certificate', () => {
  for (const c of CHECKS.slice(0, 4)) { const m = F.campus.margins.vector.find((v) => v.limit_state === c.id); assert.ok(Math.abs(1 - m.utilisation - Q(c.spare).value) < 1.1e-6, c.id); }
  const d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, vib = F.campus.margins.vector.find((v) => v.limit_state === 'rack_vibration');
  assert.ok(Math.abs(1 - vib.utilisation - D[0][0].value) < 1e-6);
  assert.ok(Math.abs(1 - (d.T_recooling_design_C - 18) / (d.T_recooling_max_for_design_cop_C - 18) - D[1][1].value) < 1e-4);
});
test('every case in the study is reproduced exactly', () => {
  for (const k of ['bracket_lower_spd', 'bracket_upper_collapsed', 'insufficient_calibration_eta_1_4', 'restored_calibration_eta_1_2']) {
    const r = R[k], m = minors(combined(r.tau_q, Q(r.eta_cal_q)));
    assert.deepEqual(m.map(String), r.schur_leading_minors_q, k); assert.equal(stands(r.tau_q, Q(r.eta_cal_q)), r.schur_strictly_spd, k);
  }
});
test('it fails inside the recorded bracket while every check alone still holds', () => {
  assert.deepEqual(BRACKET, [R.bracket_lower_spd.tau_q, R.bracket_upper_collapsed.tau_q]);
  assert.ok(lambda(BRACKET[0]) > 0); assert.ok(lambda(BRACKET[1]) < 0);
  const t = failsAt(); assert.ok(t >= Q(BRACKET[0]).value && t <= Q(BRACKET[1]).value, String(t));
  assert.ok(A.every((a) => a.value > 0)); assert.ok(smallest(D) > 0);
});
test('calibration by a half brings it back at full coupling, by a quarter does not', () => {
  assert.equal(stands('1', Q(0)), false); assert.equal(stands('1', Q('1/4')), false); assert.equal(stands('1', Q('1/2')), true);
  assert.ok(Math.abs(failsAt(Q('1/2')) - 1.5 * failsAt()) < 1e-6);
});
test('the drawn arm reaches the point it is given', () => {
  for (const [x, y] of [[1.4, 0.4], [3, 0.6], [5, 0.3]]) { const a = 2.9, b = 2.8, q = elbow(x, y, a, b), u = q.shoulder, v = u + q.elbow; assert.ok(Math.hypot(a * Math.cos(u) + b * Math.cos(v) - x, a * Math.sin(u) + b * Math.sin(v) - y) < 1e-6); }
});
