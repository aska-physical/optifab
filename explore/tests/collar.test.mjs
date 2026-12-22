import test from 'node:test';
import assert from 'node:assert/strict';
import facts from '../data/facts.js';
import { ORDINARY, OURS, PSF, punch, twist, limit } from '../js/models/collar.js';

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
test('figures written into the text are the ones the sums give', () => {
  const slab310 = { ...ORDINARY, d: 270, dead: (744 * 9.80665) / 1000 }, lop = punch(OURS, 15, true);
  assert.equal(Math.floor(limit(OURS, true) / PSF), 289);
  near(punch(slab310, 15).use, 2.14, 0.005); near(punch(OURS, 15).R / 0.75, 3675, 0.5);
  near(punch({ ...OURS, col: 700 }, 15, true).use, 0.84, 0.005);
  near(lop.even, 1.973, 0.0005); near(lop.extra, 0.674, 0.0005); near(lop.r, 2.463, 0.0005);
  near((punch(OURS, 7.5).even + lop.extra) / lop.r, 0.73, 0.005);      // only the racks that are there
});
