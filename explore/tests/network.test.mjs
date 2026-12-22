import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import S from '../js/stations/network.js';
import { Q, PER_MWH, readDay, recordedPlan, evenPlan, coolFirstPlan, evaluate, solve, tightestHours, mostIn, lowerBound, slope, lowestLoad } from '../js/models/network.js';

const day = F.day, p = readDay(day), W = day.peak_window;
const eq = (a, b) => assert.equal(Q(a).cmp(Q(b)), 0, `${a} is not ${b}`);

test('fractions are exact', () => { eq(Q(1, 3).add(Q(1, 6)), '1/2'); eq(Q('6/-4'), '-3/2'); assert.equal(String(Q('1810/7')), '1810/7'); });
test('the recorded plan fits, uses the recorded cold and costs the recorded energy', () => {
  const r = evaluate(p, recordedPlan(day));
  assert.ok(r.ok); eq(r.cost, day.variable_MWh); eq(r.cost, '1810/7');
  day.sites.forEach((s, i) => { eq(Q(r.draw[i], PER_MWH), s.draw_MWh_th); s.allocation_MWh.forEach((x, t) => eq(Q(r.load[i][t], PER_MWH), x)); });
  eq(r.cost.add(day.fixed_utility_MWh), day.utility_MWh);
});
test('the solver here finds the same energy, and the recorded prices prove nothing is lower', () => {
  eq(solve(p).cost, day.variable_MWh); assert.ok(evaluate(p, solve(p).cool).ok);
  eq(lowerBound(p, day.demand_prices, day.sites.map((s) => s.store_toll)), day.variable_MWh);
});
test('without a lowest load the energy falls to the recorded lower figure', () => {
  const free = { ...p, sites: p.sites.map((s) => ({ ...s, low: 0 })) }; eq(solve(free).cost, day.variable_MWh_without_floors_infeasible_under_contract);
});
test('with the same cost at both sites the split does not matter', () => {
  const same = { ...p, sites: p.sites.map((s) => ({ ...s, slope: p.sites[0].slope })) };
  eq(solve(same).cost, day.variable_MWh_uniform_COP); eq(solve(same, -1).cost, day.variable_MWh_uniform_COP);
});
test('the two plans people try first both fail', () => {
  const even = evaluate(p, evenPlan(p)); assert.equal(even.ok, false); assert.deepEqual(even.dry, [16, null]); assert.deepEqual(even.low[1], [0, 1, 2, 3, 4, 5]);
  const first = evaluate(p, coolFirstPlan(p)); assert.equal(first.ok, false); assert.equal(first.dry[0], 11); assert.deepEqual(first.low, [[], []]);
});
test('18 MWh at 2 pm fits and 19 does not, short by the recorded amount in the recorded hours', () => {
  const at = (x) => readDay(day, { 14: x - 16 });
  assert.ok(solve(at(17))); assert.ok(solve(at(18))); assert.equal(solve(at(19)), null);
  const w = tightestHours(at(19));
  assert.deepEqual(w.hours, W.hours_zero_based); eq(Q(w.limit, PER_MWH), W.limit_MWh); eq(Q(w.short, PER_MWH), W.deficit_at_19_19_19_MWh);
  assert.equal(tightestHours(at(18)).short, 0); eq(Q(mostIn(p, W.hours_zero_based), PER_MWH), W.limit_MWh);
  const plan = recordedPlan(day), rec = W.allocation_at_18_19_19_MWh[0]; [14, 15, 16].forEach((t, i) => { plan[t] = Number(rec[i].split('/')[0]) / Number(rec[i].split('/')[1] ?? 1) * PER_MWH; });
  assert.ok(evaluate(at(18), plan).ok);
  for (const d of at(19).demand) assert.ok(d <= p.sites[0].high + p.sites[1].high && Math.max(0, d - 17 * PER_MWH) <= p.sites[0].budget + p.sites[1].budget, 'every hour fits on its own');
});
test('the cost law and the lowest loads match the study', () => {
  const fixed = Q(day.fixed_heat_MW).value;
  for (const s of day.sites) { eq(slope(Number(s.recooling_C)), s.slope); assert.ok(Math.abs(lowestLoad(+s.recooling_C, { fixed }) - Q(s.self_cooling_MW).value) < 1e-9); }
  for (const s of F.campus.network_first_look.sites) { const x = lowestLoad(s.recooling_C, { fixed }); if (s.load_floor_MW === null) assert.ok(x === null || x > 10); else assert.ok(Math.abs(x - s.load_floor_MW) < 0.002, `${s.recooling_C} ${x} ${s.load_floor_MW}`); }
});
test('the figures typed into the panel text are the ones the sums give', () => {
  const text = JSON.stringify([S.value, S.site, S.sure]), hood = JSON.stringify(S.hood), kw = (x) => Number(x.toFixed(3)), fixed = Q(day.fixed_heat_MW).value;
  assert.equal(S.value[0].big, `${Q(W.limit_MWh)} MWh`); assert.equal(S.value[1].big, `${p.demand.reduce((a, b) => a + b, 0) / PER_MWH} MWh`);
  assert.ok(text.includes(`${Q(day.variable_MWh).value.toFixed(1)} MWh and the worst one that fits uses ${solve(p, -1).cost.value.toFixed(1)}`));
  assert.ok(text.includes(`${((p.sites[1].slope.div(p.sites[0].slope).value - 1) * 100).toFixed(1)}% more`));
  assert.ok(text.includes([14, 15].map((t) => p.demand[t] / PER_MWH).join(', ') + ` and ${p.demand[16] / PER_MWH} MWh from 2 pm`));
  assert.ok(hood.includes(`${(0.85 * 0.62 * 10).toFixed(2)} MW of cooling for the ${(0.15 * 10 + fixed).toFixed(2)} MW`)); // the campus at full load
  for (const x of [kw(fixed), ...day.sites.map((s) => kw(lowestLoad(+s.recooling_C, { fixed })))]) assert.ok(hood.includes(`${x} MW`), String(x));
});
