import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { collar, wakeSpeed, CUT_IN, FLUTTER_HZ, NEWER, BETA, REEDS, DUCT_M } from '../js/models/venturi.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const c = F.venturi, node = c.hybrid_cfrp_pcb_coil_sweep[2].P_total_harvested_mW / c.telemetry_power_margin_at_4ms_x;

test('every certified point of the sweep is reproduced', () => {
  for (const r of c.hybrid_cfrp_pcb_coil_sweep) {
    const q = collar(r.U_duct_m_s);
    near(q.Ut, r.U_throat_m_s, 0.0006); near(q.dP, r.dP_total_Pa, 0.0006); near(q.lost, r.P_fluid_loss_mW, 0.006);
    near(q.power, r.P_total_harvested_mW, 0.00006); near(q.piezo, r.P_piezo_only_mW, 0.00006); near(q.strain, r.peak_cfrp_strain_pct, 0.00006);
    near(CUT_IN, r.U_crit_throat_m_s, 0.0006); near(FLUTTER_HZ, r.f_flutter_Hz, 0.006);
  }
  assert.equal(REEDS, c.duct_geometry.reeds); assert.equal(BETA, c.duct_geometry.throat_area_ratio_beta); assert.equal(DUCT_M * 1000, c.duct_geometry.diam_mm);
});
test('a straight duct is dead at low airflow, and the throat is not', () => {
  assert.equal(collar(1.5, 1).power, 0); assert.equal(collar(1.8, 1).power, 0); assert.ok(collar(1.8).power > node);
  assert.equal(collar(1.4).power, 0); assert.equal(wakeSpeed(5), null);
  near(collar(wakeSpeed(node)).power, node, 1e-6);
});
test('the small sensor fits at 1.8 m/s and the larger one does not', () => {
  const m = F.campus.margins, big = m.sensor_with_larger_node;
  near(node, m.vector.find((r) => r.limit_state === 'sensor_power_at_airflow_turndown').demand, 1e-6);
  near(big.larger_node_mW / collar(1.8).power, big.utilisation_with_larger_node, 0.0005);
});
test('the newer version of the model gives the figures published since', () => {
  const s = F.since.find((q) => q.id === 'venturi_power').since;
  near(collar(1.8, BETA, NEWER).power, s.power_mW_at_1_8, 0.00006); near(collar(4, BETA, NEWER).dP, s.pressure_Pa_at_4, 0.0006);
});
