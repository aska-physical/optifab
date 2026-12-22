// The improvement loop, worked out again in the browser from the recorded designs.
import { designStep, genome, objective, margins, replay, selfCoolingFloor } from './gate.js';

const HARD = ['pcm_kwh', 'capture_ppm', 'wall_u_mw'], SOFT = ['floor_kw', 'shed_ppm'];
export const kindOf = (a, b) => { const h = HARD.some((k) => a[k] !== b[k]), s = SOFT.some((k) => a[k] !== b[k]); return h && s ? 'both' : h ? 'hardware' : s ? 'software' : 'none'; };

/** Every step of a recorded run: what was asked, what the gate said, and the design held afterwards. */
export function steps(model, run) {
  return replay(model, run).map((r, i) => ({ i, verdict: r.verdict, asked: genome(run.entries[i].design), held: r.state.held, eta: objective(model.plant, model.scenario, r.state.held), askedEta: r.eta, budget: r.state.budget,
    room: Math.min(...margins(model.plant, model.scenario, r.state.held).map((m) => model.limit - m)), kind: kindOf(r.before.held, genome(run.entries[i].design)), why: run.entries[i].why ?? null, match: r.match, distance: r.distance, radius: r.radius }));
}

/** The same search with nobody at the gate: it lowers the server load floor 50 kW at a time because the score likes it. */
export function ungated(model, start, stop = 300, by = 50) {
  const out = []; let held = start;
  while (held.floor_kw > stop) {
    const asked = { ...held, floor_kw: Math.max(stop, held.floor_kw - by) }, r = designStep(model.plant, model.scenario, model.limit, { held, budget: model.budget }, asked);
    out.push({ i: out.length, verdict: 'ungated', gateSays: r.verdict, asked, held: asked, eta: r.eta, askedEta: r.eta, budget: model.budget, room: Math.min(...r.cand.map((m) => model.limit - m)), kind: 'software', why: null, match: true, distance: r.distance, radius: r.radius, needs: selfCoolingFloor(model.plant, asked) });
    held = asked;
  }
  return out;
}
/** Computing done in the scenario year when no work is paused, in MWh. */
export const computing = (m) => { const { hours_per_year: y, low_demand_hours: low, low_demand_fraction_ppm: f } = m.scenario; return (m.plant.p_it_w / 1e6) * (y - low + (low * f) / 1e6); };
/** Electricity saved in a year for that computing, in MWh, when the score goes from `a` to `b`. */
export const saved = (m, a, b) => computing(m) * 1e6 * (1 / a - 1 / b);
export const tally = (list) => list.reduce((m, s) => ((m[s.verdict] = (m[s.verdict] ?? 0) + 1), m), {});
