import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { rideThrough, shedNeeded, volume, waterCold, PCM_KWH, PCM_KWH_M3, WATER_KWH_M3 } from '../js/models/store.js';

const near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const tb = F.campus.plant.thermal_budget, d = F.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, ml = F.campus.plant.minimum_load;

test('ride-through matches the certificate at every share shed', () => {
  for (const [s, min] of Object.entries(tb.ride_through_min_by_shed_fraction)) near(rideThrough(PCM_KWH, 10, +s), min, 1e-9);
  near(rideThrough(PCM_KWH, 10, 0, ml.envelope_gain_MW + ml.other_overhead_MW), tb.full_load_ride_through_min_with_fixed_heat_load, 0.005);
});
test('share to shed matches the certificate', () => { for (const [m, s] of Object.entries(tb.shed_fraction_to_bridge_outage_min)) near(shedNeeded(PCM_KWH, 10, +m), s, 1e-9); });
test('volumes and the water comparison match', () => {
  near(volume(PCM_KWH, PCM_KWH_M3), d.pcm_ride_through_volume_m3, 0.005); near(volume(PCM_KWH, WATER_KWH_M3), d.water_equivalent_volume_m3, 0.005);
  near(rideThrough(d.pcm_ride_through_volume_m3 * WATER_KWH_M3, 10, 0), d.water_only_ride_through_in_same_volume_min, 0.005);
});
test('what the panel prints is what the certificate says', async () => {
  const s = (await import('../js/stations/store.js')).default, text = JSON.stringify([s.value, s.site, s.hood]);
  for (const v of [`${tb.full_load_ride_through_min} min`, `${d.water_only_ride_through_in_same_volume_min} min`, `${Math.round(d.pcm_ride_through_volume_m3)} m³`, `${Math.round(d.water_equivalent_volume_m3)} m³`, `${Math.round((1 - d.pcm_ride_through_volume_m3 / d.water_equivalent_volume_m3) * 100)}% less room`, `${tb.full_load_ride_through_min_with_fixed_heat_load} minutes`]) assert.ok(text.includes(v), v);
});
test('water allowed to warm by 20 degrees lasts twice as long', () => { near(rideThrough(d.pcm_ride_through_volume_m3 * waterCold(20), 10, 0), 11.5, 0.005); near(volume(PCM_KWH, waterCold(20)), 109, 0.5); assert.equal(waterCold(10), WATER_KWH_M3); });
test('11.5 kWh in a cubic metre of water is a rise of about 10 degrees, not 9', () => { near(WATER_KWH_M3 / (998 * 4.18 / 3600), 10, 0.1); });
