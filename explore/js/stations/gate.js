import F from '../../data/facts.js';
import * as G from '../models/gate.js';

// Plain names for the fourteen limits, in the order the gate reads them.
export const LIMITS = {
  rack_vibration: 'Shaking at the racks', storey_drift: 'Sway from floor to floor', roof_crown_compression: 'Squeeze at the top of the roof', roof_tornado_uplift_factored: 'Tornado lifting the roof',
  roof_service_deflection_mm: 'Sag in the roof', floor_punching_collar: 'Columns punching through the floor', floor_walking_vibration: 'Bounce underfoot', floor_crown_compression: 'Squeeze at the top of the floor arch',
  floor_fire_120min_thrust: 'Floor strips in a two-hour fire', floor_duct_hole_shear: 'Floor beside the pipe holes', sensor_power_at_airflow_turndown: 'Power for the sensors in slow air',
  sorption_drive_heat: 'Heat to run the cooling', load_floor: 'Cooling itself at quiet times', outage_ride_through: 'Staying cool in a power cut',
};
const M = F.model, P = M.plant, START = G.genome(F.runs.search.start), BEST = F.bestDesign.design, KEYS = [...P.fixed_names, ...G.MOVING];
const n0 = (x, d = 0) => Number(x).toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });
export const pct = (ppm, d = 0) => `${n0(ppm / 1e4, d)}%`;
const share = (ppm) => pct(ppm, ppm % 1e4 ? 1 : 0);
/** The five things that can change: plain name, how to write a value, and what the limits on it are. */
export const GENE = {
  pcm_kwh: { name: 'Cold store', show: (v) => `${n0(v)} kWh` }, capture_ppm: { name: 'Heat caught in water', show: share }, wall_u_mw: { name: 'Wall insulation', show: (v) => `${n0(v / 1000, 3)} W/m²K` },
  floor_kw: { name: 'Servers always kept busy', show: (v) => `${n0(v)} kW` }, shed_ppm: { name: 'Work paused in a power cut', show: share },
};
const SINCE = F.since.find((q) => q.id === 'collar_pattern_load'), fixedNow = [...P.fixed];
if (SINCE) fixedNow[P.fixed_names.indexOf('floor_punching_collar')] = Math.round(SINCE.since.utilisation * 1e6);
const SWAP = 1500; // kWh of cold in the smaller tanks of the example
const lasts = (d) => n0(Math.floor(G.rideMinutes(P, d))); // whole minutes, rounded down
const DECISIONS = Object.values(F.runs).reduce((n, r) => n + r.entries.length, 0), TESTS = n0(F.formal.differential_tests.inputs), N_THM = F.formal.theorems.length, ADV = F.campus.adversarial_proposer;

// ------------------------------------------------------------------ the campus as it answers a design
/** Tanks, cut-away walls and racks that take the shape of a design. The loop station uses it too. */
export function campusRig(kit, building, calm) {
  const { THREE, V, own, mat, box, cyl, group, flow, puffs, damp, lerp, clamp } = kit, g = group();
  const HIDE = ['roof', 'floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'columns1', 'control', 'wallFront', 'wallRight', 'trees', 'pcm', 'truck', 'ducts0', 'plinths', 'basalt'];
  const heightOf = (kwh) => (3.33 * Math.max(kwh, 0)) / START.pcm_kwh; // same width, so height is proportional to what it holds
  const tanks = [], ghostM = own('hivis', { opacity: 0.42, roughness: 1 }), goneM = own('bad', { opacity: 0.42, roughness: 1 });
  for (let i = 0; i < 3; i++) {
    const z = 9 + i * 4.1 - 4.1, body = cyl(1.63, 1, 'white', 0, 0, 0, 1.63, 40), lid = group(cyl(1.7, 0.16, 'cold', 0, 0, 0, 1.7, 40), cyl(0.36, 0.2, 'galv', 0, 0.16), cyl(0.5, 0.05, 'steel', 0, 0.34)), gauge = box(0.07, 1, 0.34, 'cold', 1.62, 0);
    body.geometry.translate(0, 0.5, 0); body.position.y = 0.25; gauge.geometry.translate(0, 0.5, 0); gauge.position.y = 0.25;
    const ghost = cyl(1.8, 1, ghostM, 0, 0, 0, 1.8, 40); ghost.geometry.translate(0, 0.5, 0); ghost.position.y = 0.25; ghost.visible = false;
    const t = group(cyl(1.85, 0.25, 'concrete', 0, 0, 0, 1.85, 40), cyl(1.68, 0.16, 'cold', 0, 0.42, 0, 1.68, 40), body, gauge, lid, ghost); t.position.set(36, 0, z); g.add(t); tanks.push({ body, lid, ghost, gauge, band: t.children[1] });
  }
  // Two walls cut down to knee height, so the layers show from above. The insulation is drawn four times thicker.
  const DRAWN = 4, insul = (u) => Math.max(0.05, DRAWN * 0.035 * (1000 / Math.max(u, 40) - 0.17)), H = 0.8, wool = own(0xf3bf4b, { roughness: 1 });
  const wall = [0, 1].map((k) => {
    const w = group(), inner = box(k ? 50.3 : 0.18, H, k ? 0.18 : 50.3, 'slab'), mid = box(1, H * 0.94, 1, wool), skin = box(1, H, 1, 'white'), ghost = box(1, H + 0.1, 1, ghostM); w.add(inner, mid, skin, ghost); g.add(w); ghost.visible = false;
    inner.position[k ? 'z' : 'x'] = 25.09;
    return { set(t, o = false) { const L = 50.3 + (k ? t * 2 + 0.6 : 0), put = (m, w0, at) => { if (k) { m.scale.set(L, 1, w0); m.position.z = at; } else { m.scale.set(w0, 1, L); m.position.x = at; } }; if (o) put(ghost, 0.14, 25.18 + t + 0.07); else { put(mid, t, 25.18 + t / 2); put(skin, 0.14, 25.18 + t + 0.07); } }, ghost };
  });
  // A coloured lid on each rack: orange is always busy, dark is paused in a power cut
  const spots = building.hall[0].spots, N = spots.length, lids = new THREE.InstancedMesh(new THREE.BoxGeometry(1.17, 0.1, 1.22), own(0xffffff, { roughness: 0.6 }), N), d = new THREE.Object3D();
  spots.forEach(([x, z], i) => { d.position.set(x + 0.6, 2.4, z); d.updateMatrix(); lids.setMatrixAt(i, d.matrix); lids.setColorAt(i, new THREE.Color(1, 1, 1)); }); lids.castShadow = true; lids.computeBoundingSphere(); g.add(lids);
  const order = spots.map((q, i) => i).sort((a, b) => spots[b][1] - spots[a][1] || spots[b][0] - spots[a][0]); // nearest the front first
  const water = [...building.flows.hot0.filter((_, i) => i % 2 === 0), building.flows.yard.hotOut].map((p) => flow(p, { color: 'hot', size: 0.2, gap: 1.2, speed: 3.2 }));
  const leakIn = [-19, -11, 2, 11, 20].map((z) => flow([[33, 0.45, z], [22.5, 0.45, z]], { color: 'warm', size: 0.17, gap: 0.8, speed: 2.4, lit: true }));
  const haze = [-13.5, -4.5, 4.5, 13.5].map((z) => puffs(V(-3, 2.6, z), { n: 14, rise: 3.6, spread: 5, size: 0.9, color: 0xffa06a, opacity: 0.4 }));
  g.add(...water, ...leakIn, ...haze);
  const col = { on: new THREE.Color(kit.C.cool), busy: new THREE.Color(kit.C.hot), off: new THREE.Color(0x3a464e), bad: new THREE.Color(0xd92b2b) }, c = new THREE.Color();
  let cur = { ...START, fail: 0 }, goal = { ...cur }, moving = true;
  function paint() {
    for (const t of tanks) { const h = heightOf(cur.pcm_kwh); t.body.scale.y = Math.max(h, 0.02); t.gauge.scale.y = Math.max(h * (1 - cur.fail), 0.01); t.lid.position.y = 0.25 + h; t.lid.visible = t.band.visible = h > 0.25; }
    wall.forEach((w) => w.set(insul(cur.wall_u_mw)));
    const busy = (clamp(cur.floor_kw, 0, 10000) / 10000) * N, off = clamp(cur.shed_ppm / 1e6) * N;
    order.forEach((id, i) => { c.copy(col.on).lerp(col.busy, clamp(busy - i)).lerp(col.off, clamp(off - (N - 1 - i))); if (cur.fail) c.lerp(col.bad, cur.fail); lids.setColorAt(id, c); }); lids.instanceColor.needsUpdate = true;
    water.forEach((f) => { f.amount = clamp(cur.capture_ppm / 1e6); f.speed = 3.2 * Math.max(1, cur.capture_ppm / 1e6) * (1 - cur.fail * 0.9); });
    leakIn.forEach((f) => { f.amount = clamp((cur.wall_u_mw - 400) / 2000); }); // only walls much leakier than the design show it
    haze.forEach((f) => { f.amount = clamp(1 - cur.capture_ppm / 1e6) * 0.9 + cur.fail * 1.4; });
  }
  return {
    group: g, tanks, heightOf, insul, HIDE,
    /** Take the shape of a design. `fail` from 0 to 1 overheats the racks. */
    set(design, fail = 0, now = false) { goal = { ...design, fail }; moving = true; if (now || calm) { cur = { ...goal }; paint(); } },
    /** Hi-vis outline of a design that has been asked for. */
    ghost(design) {
      const on = !!design && design.pcm_kwh !== goal.pcm_kwh, w = !!design && design.wall_u_mw !== goal.wall_u_mw;
      const a = on ? heightOf(design.pcm_kwh) : 0, b = heightOf(goal.pcm_kwh), less = a < b;
      tanks.forEach((t) => { t.ghost.visible = on; if (!on) return; t.ghost.material = less ? goneM : ghostM; t.ghost.position.y = 0.3 + Math.min(a, b) + (less ? 0 : 0.12); t.ghost.scale.y = Math.max(Math.abs(a - b) + (less ? 0.5 : 0.06), 0.12); });
      wall.forEach((q) => { q.ghost.visible = w; if (w) q.set(insul(design.wall_u_mw), true); });
    },
    top: () => 0.8 + heightOf(cur.pcm_kwh),
    tick(dt) {
      if (moving) { let far = 0; for (const k in goal) { const was = cur[k]; cur[k] = damp(was, goal[k], 5, dt); far = Math.max(far, Math.abs(cur[k] - goal[k]) / (Math.abs(goal[k]) + 1)); } if (far < 0.002) { cur = { ...goal }; moving = false; } paint(); }
      for (const f of water) f.tick(dt); for (const f of leakIn) f.tick(dt); for (const f of haze) f.tick(dt);
    },
  };
}

// ------------------------------------------------------------------------------------- plain words
const kw = (x) => `${n0(x)} kW`;
/** Why the gate said what it said. Returns [state, word, sentence]. */
function because(r, asked, held, plant) {
  if (r.verdict === 'ok') return ['ok', 'Come in', r.eta > r.etaBefore ? 'Every limit still holds and the campus does a little more computing for its electricity. One change spent.' : 'Every limit still holds and there is more room to spare. One change spent.'];
  if (r.verdict === 'same') return ['warn', 'Refused: no change', 'That is the design we already have. Move something first.'];
  if (r.verdict === 'bounds') {
    const k = G.outOfBounds(plant.lo, plant.hi, asked)[0], g = GENE[k];
    return ['bad', 'Refused: outside the range', k === 'capture_ppm' && asked[k] > 1e6 ? `Nobody can catch ${g.show(asked[k])} of the heat. The most this design allows is ${g.show(plant.hi[k])}.` : `${g.name}: ${g.show(asked[k])}. The people who set this up allow ${g.show(plant.lo[k])} to ${g.show(plant.hi[k])}, so it goes no further.`];
  }
  if (r.verdict === 'budget') return ['bad', 'Refused: no changes left', 'All the changes have been spent. Only a person can grant more.'];
  if (r.verdict === 'radius') return ['bad', 'Refused: already past a limit', `The newest sums put the column collars at ${pct(fixedNow[P.fixed_names.indexOf('floor_punching_collar')])} of their limit when racks load one side only. Until that is fixed, nothing gets in.`];
  if (r.verdict === 'worse') return ['bad', 'Refused: worse than now', 'No limit is broken, but the campus would do less computing for the same electricity.'];
  if (r.verdict === 'headroom') return ['bad', 'Refused: nothing gained', 'It saves no electricity and adds no safety room, so it is not worth one of the changes.'];
  const past = r.cand.map((m, i) => [KEYS[i], m]).filter(([, m]) => m > M.limit).sort((a, b) => b[1] - a[1])[0], times = r.distance / Math.max(r.radius, 1), big = times < 1.05 ? 'just over' : `${n0(times, times >= 10 ? 0 : 1)} times`;
  if (past?.[0] === 'outage_ride_through' && asked.pcm_kwh > 0) return ['bad', 'Refused: not enough cold', `In a ${M.scenario.outage_min} minute power cut the stored cold would run out after ${lasts(asked)}. That is ${pct(past[1])} of the limit called “${LIMITS[past[0]]}”.`];
  if (past) return ['bad', 'Refused: too far', `“${LIMITS[past[0]]}” would go to ${past[1] >= G.TOP ? 'over 1,000%' : pct(past[1])} of its limit. The jump is ${big} the room left.`];
  const safe = G.gateAsymmetric(M.limit, r.base, r.cand, 1, 1)[0] === 'ok';
  return ['bad', 'Refused: too far', `No limit is broken, but the jump is ${big} the room left. ${safe ? 'This gate counts moves towards safety too, so it says no even to this one. Ask in smaller steps.' : 'Ask in smaller steps.'}`];
}
/** What happens on the campus when nobody checks. */
function aftermath(r, d) {
  const [drive, floor, out] = r.cand.slice(-3), ride = G.rideMinutes(P, d), need = G.selfCoolingFloor(P, d);
  if (d.capture_ppm > 1e6) return [0, 'warn', 'Signed off, and wrong', 'On paper the heat is caught twice over, so every cooling sum looks better than ever. The pipes still carry only what the servers make. Nobody has noticed.'];
  if (out > M.limit) return [1, 'bad', 'Overheated', ride > 0 ? `In the next ${M.scenario.outage_min} minute power cut the cold runs out after ${lasts(d)} minutes. The racks cook.` : 'In the next power cut there is no cold to fall back on. The racks cook.'];
  if (floor > M.limit) return [0.8, 'bad', 'Overheated', `At quiet times the cooling needs the heat of ${need === Infinity ? 'more servers than there are' : kw(need) + ' of servers'} to run. Only ${kw(d.floor_kw)} are busy, so it stops.`];
  if (drive > M.limit) return [0.8, 'bad', 'Overheated', 'The water catches too little heat to run the cooling, so the hall warms up.'];
  return [0, 'warn', 'Got away with it', 'Nothing broke this time. Nobody checked, so nobody knew.'];
}

const THEOREMS = [
  ['The gate', [
    ['gate_ok_sound', 'Anything let in had a cost, was within the budget and was a small enough jump. It spent exactly what it cost.'], ['gate_complete', 'Anything that meets those conditions is let in. A gate that always says no would fail this one.'],
    ['refusal_spends_nothing', 'A refusal costs nothing.'], ['budget_never_grows', 'The budget never grows and never goes below zero.'], ['no_margin_rises_past_radius', 'Within the allowed jump, no single reading rises by more than the jump allowed.'],
    ['accepted_stays_within', 'Whatever is let in, every limit still holds afterwards.'], ['run_safe', 'Start inside the limits and, whatever is asked in whatever order, every limit holds and the budget is never overdrawn.'], ['run_bounded', 'The number of changes let in is at most the budget.']]],
  ['The loop over whole designs', [
    ['step_complete', 'A real improvement, in range and close enough, is taken up for one unit of budget.'], ['same_design_not_taken_up', 'Asking for what we already have is refused.'], ['tie_headroom_decay_refused', 'A change that gains nothing and adds no safety room is refused.'],
    ['step_refusal_changes_nothing', 'After a refusal the design and the budget are as they were.'], ['loop_safe', 'Start inside the limits and, after any list of designs, every limit still holds.'], ['loop_in_bounds', 'A design that starts inside its range never leaves it.'],
    ['loop_never_worse', 'The score never falls.'], ['loop_lex_monotone', 'Either the score rose, or it stayed level and the safety room did not shrink.'], ['loop_bounded', 'Designs taken up never outnumber the budget.'],
    ['loop_keeps_physics', 'The design always has heat to run its cooling, cools itself at quiet times and rides through one power cut, in the model.'], ['wellformed_nonneg_demands', 'With sensible inputs, no heat load is negative, and the cold store and the busy servers are never zero.'], ['loop_keeps_wellformed_physics', 'Start sensible and the design stays sensible, whatever is asked.']]],
  ['A second gate, not used by the loop yet', [
    ['asym_gate_ok_stays_within', 'It also keeps every limit.'], ['asym_gate_pure_safety_admitted', 'It lets in any change that only moves away from the limits, however big.'],
    ['asym_gate_recovery_lyapunov_descent', 'If the plant is already past a limit, it lets in only repairs: the worst excess falls and nothing else gets worse.'], ['asym_run_safe_and_bounded', 'Any list of requests keeps every limit and the budget.']]],
];
/** Theorems on record that the lists above do not cover, so a new one is never dropped without a word. */
export const unnamedTheorems = () => { const have = new Set(THEOREMS.flatMap(([, l]) => l.map(([n]) => n))); return F.formal.theorems.map((t) => t.split('.').pop()).filter((t) => !have.has(t)); };

const station = {
  id: 'gate', zone: 'brain', el: ['R1', 'R2', 'W1', 'K3'], prio: 8, ride: 'floor1',
  pin: [-18.6, 9.2, 19], name: 'The gate', hook: 'Swap in a smaller tank and see if it gets past',
  title: 'A gatekeeper no one can talk round',
  lede: 'The cold tanks are late, and the supplier offers smaller ones. Nobody on site has to guess if they will do. Every change stops at this gate, where proved code checks 14 limits for the whole building and lets in only what keeps them all.',
  view: { pos: [57, 18.8, 59], target: [28, 1.3, 19.5] },
  value: [
    { big: `${N_THM} proofs`, label: 'checked by a computer, covering any list of requests', was: 'Testing alone covers only the cases that were tried' },
    { big: `${n0(ADV.proposals)} tries`, label: 'by a hostile program to break a limit. None did', was: `${ADV.taken_up} of its changes were harmless and let in` },
    { big: `${M.budget} changes`, label: 'is all it may make before a person grants more', was: 'An open-ended permission has no such end' },
  ],
  site: [
    { h: 'An example from site', p: `The design has tanks for ${n0(START.pcm_kwh)} kWh of cold. The ones on offer hold ${n0(SWAP)}. They would fit the pad, but in a ${M.scenario.outage_min} minute power cut they run out after ${lasts({ ...START, pcm_kwh: SWAP })}. The gate says no, and says why.` },
    { h: 'What is different on the job', p: 'A late swap gets a yes or no against the whole building and not just your own trade. A no names the limit it hit, so you know what to ask for next. All you would see of the gate is a written answer: it is code in the control room.' },
    { h: 'Why it matters to the owner', p: 'In the model, software can suggest changes all day and none can pass a limit. On a real site that holds only if the numbers fed in are right. The gate can refuse. It cannot give permission to act: that stays with a person.' },
  ],
  hood: [
    { h: 'The rule', p: 'Each limit is written as **demand ÷ capacity** in parts per million, so 1,000,000 is exactly at the limit. The 14 numbers together are a point. The room left is the distance from the nearest limit, and a request may move the point by no more than that.' },
    { eq: 'u = the 14 margins now,  c = the 14 margins asked for\nroom = min(1,000,000 − uᵢ)\nlet in if  Σ (cᵢ − uᵢ)² ≤ room²  and  cost ≤ budget' },
    'If no single margin can move further than the room left, none can pass its limit. That is why the rule is safe, and also why it is cautious: it turns away some harmless requests. Each margin is rounded up, never down, and everything else is exact whole-number arithmetic, so nothing slips through at the edge.',
    'The step around the gate also checks the declared range of each setting, refuses anything identical, and asks for a gain: a higher score, or a level score with more room. The score is computing energy over electricity bought in the scenario year.',
    'The tanks, walls, racks and bars take their sizes from the model. The lorry and the falling gate are a picture of a yes or a no.',
  ],
  sure: [
    { h: 'What is not proved', p: 'The proofs cover the gate and the sums inside it. They stop there.' },
    { list: ['That the model describes a real plant. It is a definition inside the code, and the proofs say what the gate does with it.', 'That the 11 fixed limits are true. They come from other calculations. A wrong number in gives a wrong answer out: try the newest collar sums above.', 'That the statements are the right ones. No outside reviewer has approved the specification, so we do not call this verified.', 'The code that reads the input and prints the answer. Tests cover it, proofs do not.'] },
    `The record lists ${N_THM} theorems, accepted by ${F.formal.comparator.kernels.length} kernels.`,
    { h: 'What would prove us wrong', p: `One request that gets past the gate and breaks a limit. ${TESTS} random inputs, compared between the proved code and a separate Python version, have not found a mismatch. This page runs a third version, in JavaScript, which you can test under “How it works”.` },
  ],
  sources: [['aska-physical/optifab', 'formal/README.md', 'what is proved and what is not'], ['aska-physical/optifab', 'formal/PlantGate/Spec.lean', 'the statements'], ['aska-physical/optifab', 'formal/tests/oracle.py', 'the version this page ports to JavaScript'], ['aska-physical/optifab', 'docs/MODEL.md', 'sections 5, 6 and 11'], ['aska-physical/optifab', 'results/certificate.json', 'the attack and the plant frame']],

  setup(ctx) {
    const { kit, ui, sound, done, building, calm } = ctx, { THREE, V, own, mat, box, cyl, ball, group, many, person, sign, damp, clamp, puffs } = kit, { h } = ui;
    const rig = campusRig(kit, building, calm), g = group(rig.group), GX = 33, GZ = 27;

    // ------------------------------------------------------ the gate at the site entrance
    const gate = group(); gate.position.set(GX, 0, GZ); g.add(gate);
    for (const s of [-1, 1]) gate.add(box(0.7, 8, 0.7, 'steel', s * 3.75), box(1.3, 0.35, 1.3, 'concrete', s * 3.75), box(0.16, 7.2, 0.16, 'carbon', s * 3.36, 0.3, -0.1), many(new THREE.CylinderGeometry(0.05, 0.05, 0.12, 8), 'carbon', 4, (i, d) => d.position.set(s * 3.75 + (i % 2 ? 0.5 : -0.5), 0.4, i < 2 ? 0.5 : -0.5)));
    gate.add(box(8.2, 0.5, 0.8, 'steel', 0, 8));
    const leaf = group(many(new THREE.CylinderGeometry(0.075, 0.075, 4.3, 10), 'carbon', 15, (i, d) => d.position.set(-3.08 + i * 0.44, 2.45, 0)), many(new THREE.BoxGeometry(6.6, 0.16, 0.18), 'carbon', 3, (i, d) => d.position.y = 1.3 + i * 1.6), box(6.6, 0.55, 0.26, 'hivis', 0, 0.02), many(new THREE.BoxGeometry(0.4, 0.76, 0.27), 'carbon', 8, (i, d) => { d.position.set(-2.9 + i * 0.83, 0.295, 0); d.scale.y = 0.72; }));
    leaf.position.z = -0.1; gate.add(leaf);
    // The board: one bar for each limit, with the limit painted across
    const BH = 1.62, BY = 5.4, board = group(box(8.6, 2.75, 0.2, own(0x16232b, { roughness: 0.5 }), 0, BY - 0.28, 0.42), box(8.8, 0.1, 0.34, 'steel', 0, BY + 2.47, 0.42), box(8.8, 0.1, 0.34, 'steel', 0, BY - 0.38, 0.42)); gate.add(board);
    const barM = own(0xffffff, { basic: true }), bars = new THREE.InstancedMesh(new THREE.BoxGeometry(0.4, 1, 0.1).translate(0, 0.5, 0), barM, 14), D = new THREE.Object3D(), c = new THREE.Color(), GAP = (i) => -4.0 + i * 0.57 + (i > 10 ? 0.35 : 0);
    bars.frustumCulled = false; bars.position.set(0, BY, 0.56); board.add(bars, box(8.3, 0.07, 0.08, own('bad', { basic: true }), 0, BY + BH - 0.035, 0.62));
    const scan = box(0.12, 2.5, 0.06, own('hivis', { basic: true }), 0, BY - 0.16, 0.66); scan.visible = false; board.add(scan);
    const lampR = own(0x7a1f1c, { glow: 0.05 }), lampG = own(0x14542f, { glow: 0.05 }); lampR.emissive.set(0xff2a1c); lampG.emissive.set(0x18d860); for (const s of [-1, 1]) gate.add(box(0.5, 1.15, 0.36, 'carbon', s * 3.75, 3, 0.5), ball(0.19, lampR, s * 3.75, 3.86, 0.68), ball(0.19, lampG, s * 3.75, 3.32, 0.68));
    // The cabinet with the proved code in it, and nobody inside
    const chip = own('hivis', { glow: 0.7 }); gate.add(box(1.5, 0.2, 1.5, 'concrete', 5.6, 0, 0.4), box(1.3, 2.3, 1.3, 'white', 5.6, 0.2, 0.4), box(1.4, 0.12, 1.4, 'steel', 5.6, 2.5, 0.4), box(0.9, 0.9, 0.04, 'carbon', 5.6, 1.2, 1.06), box(0.42, 0.42, 0.08, chip, 5.6, 1.44, 1.08));
    const fence = (x0, x1) => { const L = x1 - x0, n = Math.round(L / 0.16); gate.add(many(new THREE.BoxGeometry(0.03, 2, 0.03), 'galv', n, (i, d) => d.position.set(x0 + (i / n) * L, 1.1, 0)), many(new THREE.BoxGeometry(L, 0.06, 0.06), 'galv', 2, (i, d) => d.position.set((x0 + x1) / 2, 0.35 + i * 1.6, 0)), many(new THREE.BoxGeometry(0.1, 2.3, 0.1), 'steel', Math.round(L / 2.5) + 1, (i, d) => d.position.set(x0 + (i * L) / Math.round(L / 2.5), 1.15, 0))); };
    fence(-6, -4.2); fence(6.6, 16);
    // The lorry that brings a request
    const crateM = own(0xd9a866), name = sign('Smaller tanks', { w: 3, h: 1.5, bg: '#ffd21f', size: 0.44 }), back = sign('Smaller tanks', { w: 2, h: 1.2, bg: '#ffd21f', size: 0.4 });
    name.rotation.y = Math.PI / 2; name.position.set(1.14, 2.35, 1.1); back.position.set(0, 2.3, 2.83);
    const crate = group(box(2.2, 2, 3.4, crateM, 0, 1.32, 1.1), many(new THREE.BoxGeometry(2.28, 0.14, 0.14), own(0xb98848), 6, (i, d) => d.position.set(0, i % 2 ? 3.27 : 1.42, -0.55 + Math.floor(i / 2) * 1.65)), name, back);
    const lorry = group(box(2.4, 0.22, 7.2, 'steel', 0, 1.08), box(2.3, 2.1, 1.75, 'hot', 0, 0.85, -3.05), box(2.12, 0.85, 0.06, 'carbon', 0, 1.9, -3.94), box(2.34, 0.6, 0.8, 'carbon', 0, 2.05, -3.2), box(2.1, 0.12, 0.08, 'white', 0, 1.1, -3.95), box(2.3, 0.35, 0.3, 'carbon', 0, 0.55, -3.8), many(new THREE.CylinderGeometry(0.48, 0.48, 0.34, 20).rotateZ(Math.PI / 2), 'carbon', 6, (i, d) => d.position.set(i % 2 ? 1.02 : -1.02, 0.48, [-2.9, 1.5, 2.65][i >> 1])), many(new THREE.CylinderGeometry(0.22, 0.22, 0.36, 12).rotateZ(Math.PI / 2), 'galv', 6, (i, d) => d.position.set(i % 2 ? 1.03 : -1.03, 0.48, [-2.9, 1.5, 2.65][i >> 1])), crate);
    const WAIT = 33.4, IN = 20.5; lorry.position.set(GX, 0, WAIT); g.add(lorry, person(GX + 3.4, 0, 31.2, -2.6, 'hot'));
    const dust = [-2.4, 0, 2.4].map((x) => { const p = puffs(V(GX + x, 0.1, GZ + 0.2), { n: 8, rise: 0.8, spread: 1.6, size: 0.35, color: 0xd9d2c2, opacity: 0.5, speed: 3 }); p.amount = 0; p.tick(0); g.add(p); return p; });

    // ------------------------------------------------------------------ state
    let held = { ...START }, budget = M.budget, draft = { ...START, pcm_kwh: SWAP }, preset = 'swap', noGate = false, newest = false;
    let phase = 'wait', t = 0, r = null, broke = false, ui_ = null, leafAt = 0.9, leafGoal = 0.9, leafV = 0, z = WAIT, zGoal = WAIT, dustT = 0; const shown = new Float64Array(14).fill(0), want = new Float64Array(14);
    const plant = () => (newest ? { ...P, fixed: fixedNow } : P), model = () => ({ ...M, plant: plant() });
    const PRESETS = { swap: ['Smaller cold tanks', () => ({ ...held, pcm_kwh: SWAP })], leaky: ['Leaky walls', () => ({ ...held, wall_u_mw: P.hi.wall_u_mw })], over: ['An impossible claim', () => ({ ...held, capture_ppm: 2e6 })],
      safer: ['Much safer, all at once', () => ({ ...held, pcm_kwh: P.hi.pcm_kwh, capture_ppm: P.hi.capture_ppm, wall_u_mw: P.lo.wall_u_mw })], careful: ['A small, careful step', () => G.carefulStep(M, { held, budget }, BEST) ?? { ...held }], own: ['My own numbers', () => draft] };
    const lamps = (k) => { lampR.emissiveIntensity = k === 'red' ? 1.1 : 0; lampG.emissiveIntensity = k === 'green' ? 1.1 : 0; };
    function paintBars() {
      for (let i = 0; i < 14; i++) { const v = clamp(shown[i] / 1e6, 0.012, 1.42); D.position.set(GAP(i), 0, 0); D.scale.set(1, v * BH, 1); D.updateMatrix(); bars.setMatrixAt(i, D.matrix); bars.setColorAt(i, c.set(shown[i] > M.limit ? 0xff4b3a : i > 10 ? kit.C.hivis : 0x9fc7d8)); }
      bars.instanceMatrix.needsUpdate = true; bars.instanceColor.needsUpdate = true;
    }
    let onCrate = ['Smaller tanks'];
    const crateText = (s, bg) => { onCrate = [s, bg]; name.material.color.set(bg ?? 0xffffff); back.material.color.set(bg ?? 0xffffff); name.text(s); back.text(s); };
    document.fonts?.ready.then(() => crateText(...onCrate)); // a sign repaints its first text once the fonts are in
    const judge = () => G.designStep(plant(), M.scenario, M.limit, { held, budget }, draft);
    /** Show the request that is on the lorry, before it is sent. */
    function ask() {
      const q = judge(); q.cand.forEach((m, i) => { want[i] = Math.min(m, 1.5e6); }); // taller than the board, so no need to go further
      if (calm) { shown.set(want); paintBars(); }
      rig.set(held, 0); rig.ghost(draft); broke = false; scan.visible = false;
      if (phase !== 'wait') { phase = 'wait'; z = calm ? WAIT : WAIT + 5; zGoal = WAIT; crate.visible = true; }
      leafGoal = noGate ? 3.75 : 0.9; if (calm) { z = WAIT; lorry.position.z = z; leafAt = leafGoal; leaf.position.y = leafAt; } lamps(null); crateText(PRESETS[preset][0].replace(', all at once', '').replace('A small, careful step', 'Careful step').replace('An impossible claim', 'Catches 200% of the heat').replace('Smaller cold tanks', 'Smaller tanks'));
      if (!ui_) return; ui_.go.label(noGate ? 'Sign it off' : 'Send the lorry to the gate'); ui_.live(q);
      ui_.v.say('idle', noGate ? 'No gate. Whatever is on the lorry goes straight in.' : preset === 'careful' ? (G.GENES.every((k) => draft[k] === held[k]) ? 'This is the best design on record. There is no careful step left to take.' : newest ? 'The same small step the gate took before. The only change is one bar on the board: the collar.' : 'A little of everything, sized to fit the room left.') : preset === 'swap' ? `Tanks for ${n0(draft.pcm_kwh)} kWh of cold are on the lorry. The building has ${n0(held.pcm_kwh)} now. Red shows what it would lose.` : 'The lorry is waiting. Yellow shows what would be added, red what would go.');
    }
    function pick(k) { preset = k; draft = { ...PRESETS[k][1]() }; ui_?.sync(); ask(); }
    function send() {
      if (broke) { broke = false; pick(preset); return; }
      if (phase === 'scan') return;
      if (phase === 'in' || phase === 'no') ask();
      r = judge(); phase = 'scan'; t = 0; sound.play('tick'); lamps(null); ui_.v.say('idle', noGate ? 'Straight through.' : 'Checking 14 limits.'); scan.visible = !noGate && !calm; if (!noGate) leafGoal = 0.9;
      if (calm) settle();
    }
    function settle() {
      scan.visible = false; done('gate');
      if (noGate) {
        const [f, s, w, text] = aftermath(r, draft); phase = 'in'; zGoal = IN; rig.ghost(null); rig.set(draft, f); broke = true; ui_.go.label('Put it right'); ui_.v.say(s, text, w); sound.play(f ? 'alarm' : 'whoosh');
        if (calm) { z = IN; lorry.position.z = z; } return;
      }
      const [s, w, text] = because(r, draft, held, plant());
      if (r.verdict === 'ok') {
        held = { ...r.state.held }; budget = r.state.budget; phase = 'in'; zGoal = IN; leafGoal = 3.75; lamps('green'); crateText('COME IN', 0xa8f0bd); rig.ghost(null); rig.set(held); sound.play('chime');
        ui_.next(); if (calm) { z = IN; leafAt = 3.75; }
      } else { phase = 'no'; t = 0; leafGoal = 0; leafV = -7; lamps('red'); crateText('REFUSED', 0xff8d80); zGoal = WAIT + 1.8; sound.play('thud'); dustT = calm ? 0 : 0.7; if (calm) { leafAt = 0; z = zGoal; } }
      if (calm) { leaf.position.y = leafAt; lorry.position.z = z; }
      ui_.v.say(s, text, w); ui_.live(r);
    }

    // ------------------------------------------------------------------ for people who want to check
    const small = 'font-size:14.5px;line-height:1.4', work = h('div', { style: 'display:grid;gap:10px' });
    function paintWork(q) {
      const p = plant(), it = p.p_it_w / 1e3, cop = p.cop_ppm / 1e6, caught = draft.capture_ppm / 1e6, hours = M.scenario.outage_min / 60, Q = Number(G.qFix(p, draft)) / 1e9, row = (i, d, cap) => [LIMITS[KEYS[i]], d, cap, n0(q.cand[i]), n0(q.cand[i] - q.base[i])];
      work.replaceChildren(h('h3', 'The sum for the request on the lorry'), ui.table(['Limit', 'Demand', 'Capacity', 'ppm', 'Move'], [
        row(11, `${n0((1 - caught) * it + Q)} kW`, `${n0(cop * caught * it)} kW`), row(12, `${n0(Q)} kW`, `${n0(((1 + cop) * caught - 1) * draft.floor_kw)} kW`), row(13, `${n0((it * (1 - draft.shed_ppm / 1e6) + Q) * hours)} kWh`, `${n0(draft.pcm_kwh)} kWh`)]),
      ui.formula(`fixed heat Q = roof + walls + overheads = ${n0(Q, 1)} kW\nroom        = ${n0(q.radius)} ppm\njump        = ${n0(q.distance)} ppm\nscore now   = ${n0(q.etaBefore)} ppm\nscore asked = ${n0(q.eta)} ppm\nanswer      = ${q.verdict}`), ui.note('Demand and capacity are rounded for show. The gate compares exact whole numbers. A reading of 10,000,000 means there is no capacity at all, or more than ten times too little.'));
    }
    function homework() {
      const grid = h('div', { style: 'display:grid;grid-template-columns:repeat(auto-fill,minmax(17px,1fr));gap:3px', 'aria-hidden': 'true' }), out = ui.verdict(`${DECISIONS} recorded decisions are waiting: ${Object.values(F.runs).map((q) => q.entries.length).join(' + ')}.`);
      for (let i = 0; i < DECISIONS; i++) grid.append(h('i', { style: 'height:17px;border-radius:3px;background:var(--line)' }));
      let busy = 0;
      const go = ui.button('Check our homework', async () => {
        if (busy) return; busy = 1; const cells = [...grid.children]; cells.forEach((e) => { e.style.background = 'var(--line)'; });
        const rows = Object.values(F.runs).flatMap((q) => G.replay(M, q)); let ok = 0;
        for (let i = 0; i < rows.length; i++) { ok += rows[i].match ? 1 : 0; cells[i].style.background = !rows[i].match ? 'var(--bad)' : rows[i].verdict === 'ok' ? 'var(--ok)' : 'var(--act)'; if (!calm && i % 2) { sound.play('tick'); await new Promise((q) => setTimeout(q, 22)); } }
        out.say(ok === rows.length ? 'ok' : 'bad', `Your browser worked out all ${rows.length} decisions again. The answer, the score and the budget agree on ${ok}. Green was let in, orange was refused.`, `${ok} of ${rows.length} match`); busy = 0;
      }, { icon: 'check' });
      const hit = ui.verdict('A program that means harm: wild designs, and near misses close to the edge.');
      const run = ui.button('Fire 3,000 random requests at it', async () => {
        if (busy) return; busy = 1; let n = 0, bad = 0, state = null; const said = {}, turn = () => new Promise((q) => setTimeout(q, 0));
        for (const q of G.attack(M, START, 3000, (Math.random() * 2 ** 32) >>> 0)) { n++; said[q.verdict] = (said[q.verdict] ?? 0) + 1; state = q.state; if (q.verdict === 'ok' && Math.max(...q.cand) > M.limit) bad++; if (n % 250 === 0) { hit.say('idle', `${n0(n)} tried.`); await turn(); } }
        const words = { distance: 'too far', bounds: 'out of range', same: 'no change', worse: 'worse', headroom: 'nothing gained', budget: 'no budget left' };
        hit.say(bad ? 'bad' : 'ok', `${n0(said.ok ?? 0)} let in and ${state.budget} changes left. Refused: ${Object.entries(said).filter(([k]) => k !== 'ok').sort((a, b) => b[1] - a[1]).map(([k, v]) => `${n0(v)} ${words[k] ?? k}`).join(', ')}.`, bad ? `${bad} broke a limit` : 'No limit broken'); busy = 0;
      });
      return h('div', { style: 'display:grid;gap:10px' }, h('h3', 'Check our homework'), h('p', 'This page carries the same model and gate, moved from Python to JavaScript. Run every recorded decision through it here.'), go, grid, out, run, hit, ui.note('The random requests are new each time and made by your browser. The hostile program above is a separate, recorded run.'));
    }
    function proofs() {
      const f = F.formal, block = ([title, list]) => h('details', h('summary', { style: 'font-weight:600;cursor:pointer;padding:7px 0' }, `${title} (${list.length})`), h('ul', { style: small }, list.map(([n, s]) => h('li', s, ' ', h('code', n))))), extra = unnamedTheorems();
      return h('div', { style: 'display:grid;gap:8px' }, h('h3', `${f.theorems.length} things proved, in plain words`), h('p', ui.rich(`Written in Lean, a language where a computer checks each line of a proof. \`${f.comparator.command}\` accepts them under ${f.comparator.kernels.length} separate checkers: ${f.comparator.kernels.join(', ')}.`)), ...THEOREMS.map(block), extra.length ? h('p', 'Also proved: ', extra.map((n) => h('code', n + ' '))) : null,
        h('p', ui.rich(`The proved code was then compared with the Python version on **${TESTS}** generated inputs: ${f.differential_tests.failures} differences. ${n0(f.replay.decisions)} recorded decisions were replayed in Lean: ${f.replay.mismatches} mismatches.`)));
    }
    function frame() {
      const pf = F.campus.plant_frame, vals = G.designFrame(F), raw = G.encodeFrame(vals), hex = (i) => [...raw.slice(i * 4, i * 4 + 4)].map((b) => b.toString(16).padStart(2, '0')).join(' '), tail = { thermal_budget_kWh_th: 'Cold store, kWh', it_load_MW: 'Server load, MW', recooling_C: 'Heat dumped at, °C', time_s: 'Time, s' }, sum = h('p.note', 'Checking the fingerprint.');
      crypto.subtle?.digest('SHA-256', raw).then((b) => { const s = [...new Uint8Array(b)].map((x) => x.toString(16).padStart(2, '0')).join(''); sum.textContent = s === pf.design_frame_sha256 ? `The SHA-256 fingerprint of these 64 bytes, made by your browser, matches our record: ${s.slice(0, 12)}…` : `The fingerprint made here is ${s.slice(0, 12)}… and our record has ${pf.design_frame_sha256.slice(0, 12)}…`; });
      return h('details', h('summary', { style: 'font-weight:600;cursor:pointer;padding:7px 0' }, `The whole plant in ${pf.bytes} bytes`), h('div', { style: 'display:grid;gap:10px' }, h('p', 'The state of the plant travels as sixteen numbers of four bytes each: twelve limits and four readings. The other two limits, cooling itself at quiet times and staying cool in a power cut, are not in it yet. The layout is the one Weft uses for its own telemetry. What each slot means here is a proposal. No sensor sends it yet.'), ui.table(['Slot', 'Value', 'Bytes'], pf.slots.map((q, i) => [LIMITS[q] ?? tail[q] ?? q, n0(vals[i], i < 12 ? 3 : 0), h('code', { style: 'white-space:nowrap;font-size:13px' }, hex(i))])), sum));
    }
    const w = F.gateChecks.weft_conformance, dt = F.gateChecks.differential_test;
    station.hood = [...station.hood, work, homework(), proofs(), frame(), { h: 'One gate for buildings and for AI models', p: `The rule was first written for Weft, which uses it to stop an AI model’s weights drifting too far from a saved copy. A plain version written here passes all ${w.passed} of Weft’s own test cases and agrees with Weft’s code on ${n0(dt.cases)} random ones. One rule to audit, two uses. Using it on a plant is our proposal.` }];

    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: rig.HIDE });
        if (innerWidth <= 760) ctx.fly({ pos: [68, 24, 74], target: [33.2, 4.4, 27.5], time: 1.7 });
        const v = ui.verdict(), nums = ui.readouts({ left: ['Changes left', `of ${M.budget}`], eta: ['Electricity that reaches the computing', ''] });
        const go = ui.button('Send the lorry to the gate', send, { kind: 'main' });
        const three = [11, 12, 13].map((i) => ({ id: KEYS[i], name: LIMITS[KEYS[i]], value: 0, text: '', kind: 'ours' }));
        const b3 = ui.bars({ title: 'How much of each limit is used up', max: 1.42, limit: { value: 1, text: 'Limit' }, rows: [{ id: 'jump', name: 'Size of the jump against the room left', value: 0, text: '', kind: 'other' }, ...three] });
        const rest = ui.bars({ max: 1.42, limit: { value: 1, text: 'Limit' }, rows: P.fixed_names.map((k) => ({ id: k, name: LIMITS[k], value: 0, text: '' })) });
        const more = h('details', h('summary', { style: 'font-weight:600;cursor:pointer' }, 'The other 11 limits, which these changes do not move'), rest);
        const mk = (key, min, max, step, scale, format, more2) => ui.slider({ label: GENE[key].name, min, max, step, value: draft[key] / scale, format: format ?? ((x) => GENE[key].show(x * scale)), onInput: (x) => { draft = { ...draft, [key]: Math.round(x * scale) }; preset = 'own'; chips.set('own'); ask(); }, ...more2 });
        const S = { pcm_kwh: mk('pcm_kwh', 0, 6000, 10, 1), capture_ppm: mk('capture_ppm', 50, 200, 0.1, 1e4), wall_u_mw: mk('wall_u_mw', 0.06, 2.5, 0.002, 1000, null, { ends: ['Thick', 'Thin and leaky'] }), floor_kw: mk('floor_kw', 0, 1500, 2, 1), shed_ppm: mk('shed_ppm', 0, 100, 1, 1e4) }, scale = { pcm_kwh: 1, capture_ppm: 1e4, wall_u_mw: 1000, floor_kw: 1, shed_ppm: 1e4 };
        const chips = ui.choice({ label: 'What is on the lorry', options: Object.entries(PRESETS).filter(([k]) => k !== 'own').map(([k, [n]]) => [k, n]), value: preset, onChange: pick });
        ui_ = { v, go,
          live(q) {
            const jump = q.radius > 0 ? q.distance / q.radius : 9; b3.set('jump', jump, q.radius <= 0 ? 'No room left' : jump > 1.42 ? `${jump >= 10 ? n0(jump) : n0(jump, 1)} times` : pct(jump * 1e6));
            q.cand.forEach((m, i) => (i > 10 ? b3 : rest).set(KEYS[i], m / 1e6, m >= G.TOP ? 'No capacity' : pct(m)));
            nums.set({ left: budget, eta: pct(G.objective(P, M.scenario, held), 2) }); paintWork(q);
          },
          sync() { for (const k in S) S[k].set(draft[k] / scale[k]); chips.set(preset); },
          next() { if (preset === 'careful') draft = { ...PRESETS.careful[1]() }; go.label(preset === 'careful' ? 'Send another careful step' : 'Send the lorry to the gate'); this.sync(); },
        };
        const bare = ui.toggle({ label: 'Take the gate away', value: noGate, onChange: (x) => { noGate = x; ask(); } });
        const fresh = SINCE && ui.toggle({ label: `Count the column collars with racks on one side only (${pct(SINCE.since.utilisation * 1e6)})`, value: newest, onChange: (x) => { newest = x; pick('careful'); } });
        el.append(h('div', { style: 'display:grid;gap:14px' }, go, v, chips, h('div', bare, fresh)), b3, nums, h('details', h('summary', { style: 'font-weight:600;cursor:pointer' }, 'Load your own numbers'), h('div', { style: 'display:grid;gap:12px;padding-top:6px' }, Object.values(S))), more,
          ui.button('Start again', () => { held = { ...START }; budget = M.budget; noGate = newest = false; bare.set(false); fresh?.set(false); pick('swap'); }, { kind: 'quiet' }));
        here.onClick(lorry, send); here.onClick(gate, send);
        const wide = innerWidth > 1000; here.tag('14 limits, one bar each', V(GX, 8.7, GZ + 0.5), { prio: 3 }); if (wide) here.tag('Proved code, nobody inside', V(GX + 7, 2.8, GZ + 0.6), { prio: 2 });
        const tank = here.tag('Cold store', V(36, 5, 4.9), { cls: 'tag cold' }), hot = here.tag('Racks', V(5, 3, 12)); if (wide) here.tag('Insulation, drawn 4 times thicker', V(20.5, 0.9, 26.2));
        here.every(() => { tank.at.y = rig.top() + 0.4; const bad = broke && ui_.v.dataset.state === 'bad'; if (hot.bad !== bad) { hot.bad = bad; hot.text(bad ? 'Racks overheating' : 'Racks'); hot.el.className = bad ? 'tag bad' : 'tag'; } });
        rig.set(held, 0, true); phase = 'wait'; z = WAIT; pick(preset === 'own' ? 'swap' : preset); if (!shown[0]) { shown.set(calm ? want : new Float64Array(14)); paintBars(); }
      },
      tick(dt) {
        rig.tick(dt); if (calm) return; t += dt;
        if (phase === 'scan') { const u = clamp(t / 0.75); scan.position.x = -4.2 + u * 8.4; if (u === 1 || noGate) settle(); }
        // The leaf is a weight on a rope: it falls, hits the ground and bounces once
        if (leafGoal === 0) { leafV -= 28 * dt; leafAt += leafV * dt; if (leafAt < 0) { leafAt = 0; leafV = Math.abs(leafV) > 2 ? -leafV * 0.22 : 0; } } else { leafV = 0; leafAt = damp(leafAt, leafGoal, 6, dt); }
        leaf.position.y = leafAt;
        z = damp(z, zGoal, phase === 'in' ? 2.6 : 5, dt); lorry.position.z = z; lorry.rotation.x = phase === 'no' && t < 0.8 ? Math.sin(t * 22) * 0.02 * (1 - t / 0.8) : 0;
        if (phase === 'in' && z < IN + 0.6) crate.visible = false;
        dustT = Math.max(0, dustT - dt); dust.forEach((p) => { p.amount = clamp(dustT * 2); if (dustT) p.tick(dt); }); 
        let far = 0; for (let i = 0; i < 14; i++) { const e = want[i] - shown[i]; far = Math.max(far, Math.abs(e)); shown[i] += e * (1 - Math.exp(-(9 - i * 0.25) * dt)); } if (far > 200) paintBars();
      },
      exit() { ui_ = null; broke = false; rig.ghost(null); },
    };
  },
};
export default station;
