import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { TONES, STAGES, STEEL, level, along, dB, lateCopy, pass, rings, th } from '../js/models/vibration.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const d = F.frame.domain_3_broadband_vibration_cascade, lim = d.oem_switch_limit_g_rms;
const { springs, head, seat } = STAGES, all = [springs, head, seat], steel = Object.values(STEEL);

test('what reaches the rack matches the certificate', () => {
  near(level(all), d.rack_g_rms_funi_frame, 5.1e-7); near(level(steel), d.rack_g_rms_conventional_steel, 5.1e-7);
  near((level(all) / lim) * 100, d.oem_utilization_pct, 0.0051); near(dB(level(all) / level(steel)), d.isolation_improvement_vs_steel_dB, 0.0051);
});
test('each break on its own and in pairs', () => {
  near(level([]), 0.15796, 1e-5); near(level([head, seat]), 0.003942, 1e-6); near(level([springs, head]), 0.000883, 1e-6); near(level([springs, seat]), 0.000224, 1e-6);
  assert.ok(level([springs, seat]) < lim && level([springs, head]) > lim && level([head, seat]) > lim);
});
test('levels along the path only fall, and end at the rack', () => { const a = along(all); assert.equal(a.length, 4); assert.ok(a.every((v, i) => !i || v < a[i - 1])); near(a[3], level(all), 1e-15); });
test('a spring only helps well above its own frequency', () => { assert.ok(th(4.5, 4.5, 0.16) > 1 && th(29.5, 4.5, 0.16) < 0.03); });
test('late anti-noise matches the certificate for both delays', () => {
  const L = F.campus.loop_timing;
  for (const t of L.plant_tones) {
    near(lateCopy(t.tone_Hz, L.slow_latency_ms / 1000), t.residual_slow, 0.00051); near(lateCopy(t.tone_Hz, L.fast_latency_ms / 1000), t.residual_fast, 0.00051);
    near(dB(lateCopy(t.tone_Hz, L.slow_latency_ms / 1000)), t.change_dB_slow, 0.051);
  }
  assert.deepEqual(TONES.map((t) => t[0]), L.plant_tones.map((t) => t.tone_Hz));
});
test('the target has one ring for every ten times', () => { near(rings(lim, lim), 1, 1e-12); near(rings(lim * 100, lim), 3, 1e-12); assert.equal(rings(lim / 100, lim), 0); });
test('the ordinary frame is caught by one tone near its own frequency', () => {
  const share = (f, a) => a * steel.reduce((q, z) => q * pass(z, f), 1), rest = Math.sqrt(TONES.slice(1).reduce((s, [f, a]) => s + share(f, a) ** 2, 0));
  near(share(...TONES[0]), 0.137, 0.0005); near(rest, 0.0035, 0.00005); near(rest / lim, 7, 0.1); near(lim / level(all), 5.6, 0.05);
});
