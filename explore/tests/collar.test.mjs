import test from 'node:test';
import assert from 'node:assert/strict';
import facts from '../data/facts.js';
import { ORDINARY, OURS, punch, twist, limit } from '../js/models/collar.js';

const p = facts.floors.aci318_punching_collar_313psf, a = p.funi_floor_with_collar, b = p.baseline_250mm_pt_uncollared_fails;
const late = facts.since.find((s) => s.id === 'collar_pattern_load').since;
const near = (x, y, tol) => assert.ok(Math.abs(x - y) <= tol, `${x} against ${y}`);

test('our column head at the design load matches the certificate', () => {
  const c = punch(OURS, 15);
  near(c.V, a.Vu_313psf_kN, 0.02); near(c.R, a.phi_Vn_active_collar_kN, 0.005); near(c.bare, a.phi_Vc_uncollared_kN, 0.005); near(c.use, a.utilization_active_collar, 0.00005);
});
test('the ordinary slab matches the certificate', () => {
  const c = punch(ORDINARY, 15); near(c.V, b.Vu_313psf_kN, 0.005); near(c.R, b.phi_Vc_uncollared_kN, 0.005); assert.ok(c.use > 1);
});
test('racks on one side only match the later result', () => {
  const c = punch(OURS, 15, true);
  near(twist(15), late.unbalanced_moment_kNm, 0.005); near(c.v, late.vu_total_MPa, 0.00006); near(c.r, late.phi_vn_MPa, 0.00006); near(c.use, late.utilisation, 0.00006); assert.ok(c.use > 1);
});
test('the limits sit on either side of the design load', () => {
  assert.ok(limit(ORDINARY) < 15 && limit(OURS) > 15 && limit(OURS, true) < 15);
});
