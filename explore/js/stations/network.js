import { PER_MWH, Q, readDay, recordedPlan, evenPlan, coolFirstPlan, evaluate, solve, tightestHours, lowerBound } from '../models/network.js';

const HOURS = 24, PEAK = 14, AT = [14.4, 0, 30.4];
const clock = (t) => { t = ((t % 24) + 24) % 24; return t === 0 ? 'midnight' : t === 12 ? 'noon' : `${t % 12 || 12} ${t < 12 ? 'am' : 'pm'}`; };
let live = null; // the page's own plan, for the notes under "How it works"

export default {
  id: 'network', zone: 'brain', el: ['R3', 'W2'], prio: 5,
  pin: [AT[0], 2.6, 31], name: 'Two campuses', hook: 'Get a busy afternoon through two sites without cooking either',
  title: 'Two sites can share the load, up to a point',
  lede: 'Say you run this building in two towns, and a customer books a busy afternoon. Each site has tanks of stored cold to get through it. When a tank is empty, that hall overheats. The job is to pick, hour by hour, which town does the work.',
  // On a phone the panel covers the lower half, so the camera stands further back to keep both sites in view.
  get view() { const small = innerWidth <= 760, k = small ? 1.75 : 1, y = small ? 3.6 : 2.35; return { pos: [AT[0] + 0.1 + 1.6 * k, y + 6.85 * k, AT[2] - 0.6 + 18.2 * k], target: [AT[0] + 0.1, y, AT[2] - 0.6] }; },
  isolate: { hide: ['trees', 'truck', 'people'] },
  value: [
    { big: '56 MWh', label: 'is the most both sites can serve from 2 pm to 5 pm', was: 'Any one of those hours could take 19 on its own' },
    { big: '247 MWh', label: 'of work served in the day, inside every limit', was: 'An even split breaks two limits on the same day' },
  ],
  site: [
    { h: 'An example from site', p: 'The customer wants 16, 19 and 19 MWh from 2 pm to 5 pm. Split it evenly and one hall runs out of cold at 4 pm. Share it better and it fits. Then they ask for 19 at 2 pm as well. Any one of those hours fits, but all three together do not, and the sums say so before anyone promises it.' },
    { h: 'What you would build', p: 'The same campus twice, with nothing extra in the ground. Each has its own chiller, its own three cold tanks and its own pipes to the ground. A data line joins them.' },
    { h: 'What the ground decides', p: 'The chiller runs on heat from the computers. In this example the site on cooler ground can idle at 0.75 MW and still run its own chiller. The warmer one needs 3 MW. So the wells and piles you put in decide how quiet the computers may get.' },
  ],
  get hood() { return [
    { h: 'The rules of the day', p: 'For site i in hour t, x is the computing work and h is heat that goes into the cold store, both in MWh. D is the work asked for, L the lowest load, U the ceiling, F the cooling left after the building’s own heat, B the store and c the electricity per MWh of work.' },
    { eq: 'make Σ c·x as small as possible, with\n  x₁ + x₂ = D     each hour\n  L ≤ x ≤ U       each site and hour\n  h ≥ 0, h ≥ x − F\n  Σ h ≤ B         each site, all day' },
    { table: [['', 'Cool site', 'Warm site'], [['Heat sinks at', '30 °C', '38 °C'], ['Lowest load L', '0.75 MW', '3 MW'], ['Ceiling U', '10 MW', '10 MW'], ['Steady cooling F', '8 MW', '9 MW'], ['Cold store B', '2.5 MWh', '2.5 MWh'], ['Electricity c', '29/28', '89/84']]] },
    'The 8 and 9 MW are made up, to give the stores something to do. They are not what the building is designed for: at its full 10 MW, the campus sums give 5.27 MW of cooling for the 1.71 MW that needs it, with the store untouched. And a site on warmer ground would really have less steady cooling, not more.',
    { h: 'Why there is a lowest load', p: 'The chiller runs on heat from the racks. Too little work means too little heat, and the site can no longer cool itself. Warmer sinks make the chiller weaker, so it needs more. Below, q is the heat that is always there (0.213 MW), α the share of rack heat the liquid catches (0.85) and T the heat sink temperature in °C. COP is the cooling the chiller gives for each unit of heat that drives it.' },
    { eq: 'lowest load = q / (α·(1 + COP) − 1)\nCOP = 0.62 × (58 − T)·12 / ((T − 18)·28)' },
    'That gives 0.564 MW at 30 °C and 2.804 MW at 38 °C. The study rounds them up to 0.75 and 3.',
    { h: 'Proof that no plan is better', p: 'The solver gives every hour a price p and every store a toll m. Any plan that keeps the rules must use at least this much electricity:' },
    { eq: 'Σ p·D − Σ m·B + Σ min over z of\n  [ (c − p)·z + m·max(0, z − F) ]' },
    'Here z is L, U or F, taken for each site and hour. The sum comes to exactly 1810/7 MWh. The plan uses exactly 1810/7 MWh, so nothing can beat it. This page works out both sides with exact fractions.',
    ...(live ? [live()] : []),
    { h: 'Why one more MWh does not fit', p: 'From 2 pm to 5 pm the two sites can cool 3 × (8 + 9) = 51 MWh of work, plus 2.5 + 2.5 from the stores. That makes 56. Ask for 19 in each hour and you need 57. Spare room at midnight cannot help, because the work has to run when it is asked for.' },
    'The racks, tanks and bars show worked-out values. The beads, the tubes and the moving sun are drawn to help you follow it.',
  ]; },
  sure: [
    { h: 'What we are assuming', p: 'Several of these are choices we made to have something to test.' }, { list: ['The electricity law is **hypothetical**. We made the warmer site cost 2.3% more per MWh of work so that there was something to choose between. No datasheet supports it.', 'No plant was run, measured or controlled, and no energy has been saved.', 'The stores do not refill during the day. Real ones might, at night.', 'Moving work between sites is free and instant here. Both sites stay on all day.', 'The day’s demand is invented, as are the steady cooling rates of 8 and 9 MW. The building itself is meant to cool 10 MW without its store.'] },
    { h: 'What the choice is worth', p: 'Very little energy. The best plan that fits uses 258.6 MWh and the worst one that fits uses 259.9. The value is in staying inside the limits, and in knowing ahead of time when a day cannot be served.' },
    { h: 'What is proved', p: 'The best plan and the refusal at 19 MWh are both checked in Lean, a program that checks proofs, for this one day. That covers the sums. The physics is still a set of assumptions, and no outside engineer has reviewed it.' },
    { h: 'What would prove us wrong', p: 'A chiller that weakens faster on warm ground than we assume would raise the lowest loads. A store that cannot give up its cold fast enough in a busy hour would bring the 56 MWh down.' },
  ],
  sources: [['aska-physical/optifab', 'studies/campus-dispatch/README.md', 'the day, the rules and the proof'], ['aska-physical/optifab', 'studies/campus-dispatch/day.json', 'the recorded plan'], ['aska-physical/optifab', 'optifab/dispatch.py', 'the solver and its checker'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 13, why the lowest load depends on the site']],

  setup({ kit, ui, sound, facts, done, calm }) {
    const { THREE, V, C, mat, own, box, cyl, ball, group, clamp, damp, pipe, path, slabShape, many, flow, puffs } = kit, { h, fmt } = ui;
    const day = facts.day, base = readDay(day), best = Q(day.variable_MWh), mwh = (q) => q / PER_MWH;
    const COLD = new THREE.Color(C.cold), HOT = new THREE.Color(C.hot), WARM = new THREE.Color(C.warm), OFF = new THREE.Color(0x3a464e), ON = new THREE.Color(0x4fe0b0), BAD = new THREE.Color(C.bad), tint = new THREE.Color();

    // ================================================================ the model
    const g = group(); g.position.set(...AT);
    g.add(box(10.1, 0.16, 5.5, 'concreteDark', 0, 0, -0.65), box(9.9, 0.16, 5.3, 'white', 0, 0.16, -0.65));
    const TOP = 1.35, sites = [-2.42, 2.42].map((x, i) => campus(x, i));
    function campus(x, i) {
      const s = base.sites[i], c = group(); c.position.set(x, 0.32, -1.75);
      // A block of cut ground, in layers, with the piles showing in the cut face
      const W = 4.5, D = 2.7; let y = 0;
      [['aquifer', 0.24], ['soil3', 0.28], ['soil2', 0.28], ['soil1', 0.2]].forEach(([m, t]) => { c.add(box(W, t, D, m, 0, y)); y += t; });
      c.add(box(W + 0.04, 0.05, D + 0.04, i ? own(0xe3c48d) : own(0x9fc08a), 0, y)); y += 0.05;
      c.add(many(new THREE.CylinderGeometry(0.045, 0.045, 0.8, 10), 'concrete', 9, (k, d) => d.position.set(-1.75 + k * 0.32, y - 0.45, D / 2)));
      const b = group(); b.position.set(-0.55, y, -0.1); c.add(b);
      // The building, cut open at the front: two floors of five racks, one rack for each MW
      const BW = 2.9, BD = 1.5, FH = 0.56;
      b.add(box(BW + 0.12, 0.06, BD + 0.12, 'concreteDark'), box(BW, 0.05, BD, 'slab', 0, 0.06), box(BW, 0.05, BD, 'slab', 0, FH + 0.06), box(BW, FH * 2 + 0.05, 0.05, 'white', 0, 0.06, -BD / 2 + 0.02));
      for (const e of [-1, 1]) b.add(box(0.05, FH * 2 + 0.05, BD, 'white', e * (BW / 2 - 0.02), 0.06), box(0.06, 0.06, BD + 0.02, 'hot', e * (BW / 2 - 0.02), 0.06));
      b.add(many(new THREE.BoxGeometry(0.04, FH * 2, 0.04), 'concrete', 4, (k, d) => d.position.set(-1.38 + k * 0.92, 0.06 + FH, BD / 2 - 0.05)));
      b.add(many(new THREE.BoxGeometry(0.025, 0.035, BD - 0.1), 'concreteDark', 14, (k, d) => d.position.set(-1.3 + k * 0.2, FH + 0.04, 0)), box(BW - 0.1, 0.014, 0.03, 'memory', 0, FH + 0.012, BD / 2 - 0.08));
      for (const e of [0, 1]) {
        const L = BW / 2, arc = (u) => 0.2 * (1 - (2 * u - 1) ** 2), pts = [];
        for (let k = 0; k <= 20; k++) pts.push([(k / 20) * L, arc(k / 20) + 0.04]); for (let k = 20; k >= 0; k--) pts.push([(k / 20) * L, arc(k / 20)]);
        const v = slabShape(pts, BD + 0.08, 'white'); v.position.set(-BW / 2 + e * L, 0.06 + FH * 2 + 0.04, -BD / 2 - 0.04); b.add(v);
        const tie = pipe([[-BW / 2 + e * L + 0.03, FH * 2 + 0.13, BD / 2], [-BW / 2 + (e + 1) * L - 0.03, FH * 2 + 0.13, BD / 2]], 0.012, 'carbon', 6); b.add(tie);
        b.add(many(new THREE.BoxGeometry(L / 6 - 0.03, 0.012, 0.3), 'cool', 24, (k, d) => { const u = ((k % 6) + 0.5) / 6; d.position.set(-BW / 2 + e * L + u * L, 0.06 + FH * 2 + 0.09 + arc(u), -0.54 + Math.floor(k / 6) * 0.36); d.rotation.z = Math.atan((-4 * 0.2 * (2 * u - 1)) / L); }));
      }
      const spot = (k) => [-1.14 + (k % 5) * 0.57, 0.11 + Math.floor(k / 5) * FH, 0.12];
      b.add(many(new THREE.BoxGeometry(0.42, 0.4, 0.8), 'rack', 10, (k, d) => { const [a, e, f] = spot(k); d.position.set(a, e + 0.2, f); }));
      const lights = many(new THREE.BoxGeometry(0.34, 0.045, 0.02), own(0xffffff, { basic: true }), 50, (k, d) => { const [a, e, f] = spot(Math.floor(k / 5)); d.position.set(a, e + 0.06 + (k % 5) * 0.07, f + 0.405); });
      lights.castShadow = false; b.add(lights);
      // Its cold store, drawn large so the level can be read
      const t = group(); t.position.set(1.72, y, 0.35); c.add(t);
      const TH = 1.25, level = cyl(0.31, 1, own(C.cold, { roughness: 0.35 }), 0, 0, 0, 0.31, 36);
      t.add(cyl(0.44, 0.07, 'concrete', 0, 0, 0, 0.44, 36), cyl(0.36, TH, own(0xbfe6f2, { opacity: 0.24, roughness: 0.1 }), 0, 0.07, 0, 0.36, 36), cyl(0.39, 0.06, 'cold', 0, 0.07 + TH, 0, 0.39, 36), cyl(0.06, 0.1, 'steel', 0, 0.13 + TH), level);
      t.add(many(new THREE.TorusGeometry(0.365, 0.009, 6, 40).rotateX(Math.PI / 2), 'carbon', 4, (k, d) => d.position.set(0, 0.07 + (TH * (k + 1)) / 5, 0)));
      c.add(pipe([[1.72, y + 0.2, 0.1], [1.72, y + 0.2, -0.55], [0.86, y + 0.2, -0.55]], 0.045, 'cold'), box(0.62, 0.3, 0.36, 'white', 1.65, y, -0.85), box(0.62, 0.08, 0.37, i ? 'warm' : 'cool', 1.65, y + 0.1, -0.85));
      // Planting that suits the place
      const plants = i ? [[-2.05, 1.1], [2, -1.15], [0.6, 1.15]] : [[-2.05, 1.05], [-1.7, 1.18], [2.05, -1.2], [0.75, 1.15]];
      for (const [px, pz] of plants) c.add(i ? group(cyl(0.05, 0.3, 'leaf', px, y, pz, 0.05, 10), cyl(0.032, 0.14, 'leaf', px + 0.1, y + 0.12, pz, 0.032, 8), box(0.1, 0.035, 0.035, 'leaf', px + 0.05, y + 0.12, pz)) : group(cyl(0.025, 0.12, 'trunk', px, y, pz), cyl(0.14, 0.24, 'leaf', px, y + 0.08, pz, 0.02, 12), cyl(0.1, 0.2, 'leaf', px, y + 0.22, pz, 0.01, 12)));
      const steam = puffs(V(-0.55, y + 1.3, 0), { n: 16, rise: 1.7, spread: 0.9, size: 0.3, color: 0xff8a5c, opacity: 0.4 }); steam.amount = 0; c.add(steam);
      g.add(c);
      return { c, s, lights, level, TH, steam, shown: 0, cold: 1, tank: V(AT[0] + x + 1.72, 0.32 + y + TH + 0.3, AT[2] - 1.4), roof: V(x - 0.55, 0.32 + y + 1.34, -1.85), head: V(AT[0] + x - 0.75, 0.32 + y + 1.62, AT[2] - 1.6) };
    }
    // Work arrives in a hopper and runs down a glass tube to each site
    const hop = V(0, 3.95, -2.1);
    g.add(cyl(0.07, 3.2, 'steel', 0, 0.32, -2.45), cyl(0.16, 0.42, 'hivis', 0, hop.y, hop.z, 0.42, 28), cyl(0.43, 0.05, 'carbon', 0, hop.y + 0.42, hop.z, 0.43, 28), box(0.1, 0.1, 0.4, 'steel', 0, hop.y - 0.05, hop.z - 0.2));
    const beads = sites.map((s, i) => {
      const k = i ? 1 : -1, c = path([[k * 0.06, hop.y, hop.z], [k * 0.34, hop.y - 0.42, hop.z], [k * 1.15, 3.3, hop.z + 0.05], [s.roof.x - k * 0.1, 3.35, s.roof.z], [s.roof.x, s.roof.y - 0.05, s.roof.z]], false);
      const f = flow(c, { color: 'hivis', size: 0.075, gap: 0.22, speed: 0.9, stretch: 1, lit: true });
      g.add(pipe(c, 0.11, own(0xbfe6f2, { opacity: 0.28, roughness: 0.1 }), 14), cyl(0.15, 0.06, 'carbon', s.roof.x, s.roof.y - 0.08, s.roof.z), f); return f;
    });
    // Work that nobody can serve spills out of the hopper
    const spill = many(new THREE.SphereGeometry(0.075, 12, 10), 'hivis', 26, () => {}), sd = new THREE.Object3D(); spill.visible = false; spill.frustumCulled = false; g.add(spill);
    let spillT = 0;
    function pour(dt) {
      spillT += dt;
      for (let i = 0; i < 26; i++) {
        const a = i * 2.4, r = 0.5 + ((i * 7) % 11) / 9, u = calm ? 1 : clamp((spillT - i * 0.07) / 0.75), end = V(Math.cos(a) * r * 1.2, 1.48, -1.55 + Math.sin(a) * r * 0.75);
        if (Math.abs(end.x) < 0.2) end.y = 0.4;
        const hopUp = u < 1 ? 0.5 * Math.sin(Math.PI * Math.min(1, u * 1.6)) : 0; sd.position.set(end.x * u, hop.y + 0.45 + hopUp - (hop.y + 0.45 - end.y) * u * u, hop.z + (end.z - hop.z) * u); sd.scale.setScalar(u > 0 ? 1 : 0.001); sd.updateMatrix(); spill.setMatrixAt(i, sd.matrix);
      }
      spill.instanceMatrix.needsUpdate = true;
    }
    // The day overhead: a sun that crosses from midnight on the left to midnight on the right
    const R = 4.55, arcAt = (t) => { const a = Math.PI * (1 - t / 24); return V(Math.cos(a) * R, 0.9 + Math.sin(a) * R, -2.75); };
    const arcPts = Array.from({ length: 41 }, (_, i) => arcAt((i / 40) * 24)), sunMat = own(C.hivis, { glow: 0.7 }), sun = ball(0.24, sunMat); sun.castShadow = false;
    g.add(pipe(new THREE.CatmullRomCurve3(arcPts), 0.028, 'steel', 8), many(new THREE.SphereGeometry(0.055, 10, 8), 'steel', 25, (i, d) => { d.position.copy(arcAt(i)); if (i % 6 === 0) d.scale.setScalar(1.7); }), sun);

    // The day in front: one bar for each hour, blue for the cool site and orange for the warm one
    const STEP = 0.385, HM = 0.07, Z = 0.95, bx = (t) => (t - 11.5) * STEP;
    g.add(box(HOURS * STEP + 0.3, 0.12, 0.62, 'carbon', 0, 0.32, Z), many(new THREE.BoxGeometry(0.02, 0.022, 0.5), 'steel', 25, (i, d) => d.position.set((i - 12) * STEP, 0.445, Z)));
    const coldM = mat('cold', { roughness: 0.45 }), warmM = mat('hot', { roughness: 0.45 }), badM = own(C.bad, { glow: 0.35 }), knobM = mat('white', { roughness: 0.4 });
    const unit = new THREE.BoxGeometry(0.29, 1, 0.42).translate(0, 0.5, 0), knobG = new THREE.CylinderGeometry(0.055, 0.055, 0.46, 14).rotateX(Math.PI / 2);
    const bar3 = Array.from({ length: HOURS }, (_, t) => {
      const mk = (m) => { const o = new THREE.Mesh(unit, m); o.castShadow = o.receiveShadow = true; return o; };
      const a = mk(coldM), b = mk(warmM), u = mk(badM), k = group(new THREE.Mesh(knobG, knobM), box(0.31, 0.03, 0.44, knobM, 0, -0.015)), foot = box(0.31, 0.04, 0.14, mat('steel'), bx(t), 0.44, Z + 0.32), bar = group(a, b, u, k);
      bar.position.set(bx(t), 0.445, Z); g.add(bar, foot); u.visible = false; return { bar, a, b, u, k, foot };
    });
    const mark = group(box(0.35, 0.03, 0.58, 'hivis', 0, 0.44, 0)); g.add(mark);
    const okFoot = mat('steel'), nowFoot = mat('hivis'), badFoot = own(C.bad, { glow: 0.5 });

    // ================================================================ the state
    let p = base, cool = evenPlan(base), unserved = {}, extra = 0, goal = best, preset = 'even', T = 12, playing = false, seen = false, rep = null, U = null, wait = 0;
    const worst = solve(base, -1).cost;
    // Until the day has been run the visitor sees the plan and not how it ends
    const known = (t) => seen && (!playing || t <= hour());
    const hour = () => Math.min(HOURS - 1, Math.floor(T));
    const failAt = () => { const d = rep.dry.filter((x) => x !== null); return d.length ? Math.min(...d) : null; };
    const spans = (l) => { const out = []; for (const t of l) { const e = out.at(-1); if (e && e[1] === t) e[1] = t + 1; else out.push([t, t + 1]); } return out.map(([a, b]) => (b - a === 1 ? `at ${clock(a)}` : `from ${clock(a)} to ${clock(b)}`)).join(' and '); };

    function apply() {
      rep = evaluate(p, cool, unserved);
      const names = ['cool', 'warm'];
      bar3.forEach(({ a, b, u, k, foot }, t) => {
        const x = mwh(rep.load[0][t]) * HM, y = mwh(rep.load[1][t]) * HM, z = (unserved[t] ?? 0) / PER_MWH * HM;
        a.scale.y = Math.max(x, 0.001); b.scale.y = Math.max(y, 0.001); b.position.y = x; k.position.y = x; u.visible = z > 0; u.scale.y = z || 0.001; u.position.y = x + y + 0.02;
        const broken = rep.low.some((l) => l.includes(t)) || rep.high.some((l) => l.includes(t)) || rep.dry.some((d) => d !== null && t >= d && rep.load.some((r, i) => rep.dry[i] !== null && t >= rep.dry[i] && r[t] > p.sites[i].free)) || z > 0, told = broken && known(t);
        foot.material = told ? badFoot : t === hour() ? nowFoot : okFoot;
      });
      if (!U) return;
      U.plot.draw();
      const end = (i) => fmt(Math.max(0, mwh(rep.left[i].at(-1))), 2).replace(/0$/, '');
      const total = Object.values(unserved).reduce((n, x) => n + x, 0);
      const over = seen && !playing, gap = rep.cost.sub(goal).value, dash = '–', spare = rep.left.some((l) => l.at(-1) > 0);
      U.nums.set(over ? { cool: end(0), warm: end(1), gap: rep.ok && !total ? fmt(gap, 2) : dash } : { cool: dash, warm: dash, gap: dash });
      U.go.label(playing ? 'Stop the clock' : seen && !rep.ok && !total ? 'Let the solver share it' : 'Run the day');
      const bits = [];
      rep.dry.forEach((d, i) => { if (d !== null) bits.push(`The ${names[i]} site runs out of stored cold at ${clock(d)}.`); });
      rep.low.forEach((l, i) => { if (l.length) bits.push(`The ${names[i]} site has too little work ${spans(l)} to run its own chiller.`); });
      if (!seen) U.v.say('idle', 'Each site takes half the work, every hour. Run the day and see if the stored cold lasts.', 'Half each');
      else if (playing) U.v.say('idle', 'Watch the two cold stores.', 'The day is running');
      else if (total) { const w = tightestHours(readDay(day, { [PEAK]: extra })); U.v.say('bad', `${fmt(mwh(w.want))} MWh is wanted from ${clock(w.hours[0])} to ${clock(w.hours.at(-1) + 1)}, and ${fmt(mwh(w.limit))} is the most that fits. Each hour fits on its own. Together they do not.`, 'Cannot be served'); }
      else if (bits.length) U.v.say('bad', bits.join(' '), 'Does not work');
      else if (gap > 0) U.v.say('ok', `Every limit is kept. It uses ${fmt(gap, 2)} MWh more than the best plan.${extra ? '' : ` The worst that fits uses ${fmt(worst.sub(best).value, 1)} more.`}`, 'Fits');
      else if (extra) U.v.say(spare ? 'ok' : 'warn', `There is room for ${fmt(mwh(p.demand[PEAK]))} MWh at 2 pm.${spare ? '' : ' Both stores end the day empty.'}`, spare ? 'Fits' : 'Only just');
      else U.v.say('ok', `Every limit is kept, and no plan can use less. It takes ${fmt(best.value, 1)} MWh of electricity, not counting the fixed loads.`, 'Best possible');
      if (spill.visible !== total > 0) { spill.visible = total > 0; spillT = 0; pour(0); }
      U.over.visible = total > 0;
      U.add.label(total ? 'Take that MWh back' : 'Add one more MWh at 2 pm');
    }
    /** Move the racks, stores and beads towards the hour on the clock. */
    function scene(dt) {
      const t = hour(), f = T >= HOURS ? 1 : T - t, k = calm || dt === 0 ? 1 : 1 - Math.exp(-9 * dt);
      sites.forEach((s, i) => {
        const load = mwh(rep.load[i][t]), free = mwh(s.s.free), low = load < mwh(s.s.low), before = t ? rep.left[i][t - 1] : s.s.budget, left = before + (rep.left[i][t] - before) * (playing ? f : 1), dry = rep.dry[i] !== null && left <= 0 && t >= rep.dry[i];
        s.shown += (load - s.shown) * k; s.cold += (clamp(left / s.s.budget) - s.cold) * k;
        for (let r = 0; r < 10; r++) for (let j = 0; j < 5; j++) {
          const on = clamp((s.shown - r) * 5 - j);
          tint.copy(OFF).lerp(dry ? BAD : low ? WARM : r >= free ? HOT : ON, on); s.lights.setColorAt(r * 5 + j, tint);
        }
        s.lights.instanceColor.needsUpdate = true;
        s.level.scale.y = Math.max(s.cold * s.TH, 0.001); s.level.position.y = 0.07 + (s.cold * s.TH) / 2;
        s.dry = dry; s.low = low; s.steam.amount = dry ? 1 : 0;
        beads[i].amount = 0.12 + 0.088 * s.shown; beads[i].speed = 0.5 + 0.12 * s.shown;
      });
      const a = arcAt(Math.min(T + (playing ? 0 : 0.5), 24)); sun.position.copy(a);
      const sunny = t >= 6 && t < 19; sunMat.color.set(sunny ? C.hivis : 0xc9d8ea); sunMat.emissive.copy(sunMat.color);
      mark.position.set(bx(t), 0, Z); mark.children[0].visible = true;
      if (!U) return;
      U.at.at.copy(a).add(g.position); U.at.at.y += 0.3;
      const say = (q, s, cls) => { if (q.now !== s) { q.now = s; q.text(s); } if (q.cls !== cls) { q.cls = cls; q.el.className = `tag${cls}`; q.w = 0; } };
      say(U.at, `${clock(t)[0].toUpperCase()}${clock(t).slice(1)}: ${fmt(mwh(p.demand[t]), p.demand[t] % 4 ? 1 : 0)} MWh of work`, '');
      sites.forEach((s, i) => {
        say(U.tank[i], s.dry ? 'Out of cold' : s.cold < 0.01 ? 'Store empty' : `${fmt(s.cold * mwh(s.s.budget), 1)} MWh of cold`, s.dry ? ' bad' : ' cold');
        say(U.name[i], s.dry ? 'Overheating' : s.low ? 'Too little work' : `${i ? 'Warm' : 'Cool'} site: ${fmt(mwh(rep.load[i][t]), 1)} MW`, s.dry || s.low ? ' bad' : '');
      });
    }
    function setExtra(n) {
      extra = n; unserved = {}; goal = best; p = readDay(day, n ? { [PEAK]: n } : {});
      if (!n) { cool = recordedPlan(day); return; }
      const s = solve(p); if (s) { cool = s.cool; goal = s.cost; return; }
      const over = tightestHours(p).short; cool = solve(readDay(day, { [PEAK]: n - over / PER_MWH })).cool; unserved = { [PEAK]: over };
    }
    function choose(k) { preset = k; playing = false; seen = true; if (extra) setExtra(0); cool = k === 'even' ? evenPlan(base) : k === 'cool' ? coolFirstPlan(base) : recordedPlan(day); U.pick.set(k); rep = evaluate(p, cool); T = failAt() ?? 16; apply(); scene(0); }
    function split(t, x) { // x in quarters, at the cool site
      x = clamp(Math.round(x / 2) * 2, Math.max(0, p.demand[t] - (unserved[t] ?? 0) - p.sites[1].high), Math.min(p.sites[0].high, p.demand[t] - (unserved[t] ?? 0)));
      const same = T === t && cool[t] === x; T = t; playing = false; seen = true; if (same) return;
      if (cool[t] !== x) { cool = cool.slice(); cool[t] = x; preset = null; U.pick.set('hand'); sound.play('tick'); }
      apply(); scene(0); if (rep.ok && preset === null) done('network');
    }

    // ================================================================ the day in the panel
    function planner() {
      const NS = 'http://www.w3.org/2000/svg', s = (n, a = {}, t) => { const e = document.createElementNS(NS, n); for (const [k, v] of Object.entries(a)) e.setAttribute(k, v); if (t) e.textContent = t; return e; };
      const W = 360, H = 206, L = 4, B = 128, S = 6, w = (W - L * 2) / 24, y = (q) => (mwh(q) * S), X = (t) => L + t * w;
      const svg = s('svg', { viewBox: `0 0 ${W} ${H}`, tabindex: 0, role: 'slider', 'aria-label': 'Work at the cool site, hour by hour. Left and right pick the hour, up and down move work.', 'aria-valuemin': 0, 'aria-valuemax': 10, style: 'display:block;width:100%;touch-action:none;cursor:ns-resize;user-select:none' });
      const txt = (x, yy, t, a = {}) => s('text', { x, y: yy, style: 'font:600 13px Barlow,sans-serif;fill:var(--ink-2)', ...a }, t);
      function draw() {
        svg.replaceChildren();
        const t0 = hour(); svg.append(s('rect', { x: X(t0), y: 0, width: w, height: 184, rx: 3, style: 'fill:var(--line)' }));
        for (let t = 0; t < 24; t++) {
          const a = y(rep.load[0][t]), b = y(rep.load[1][t]), z = y(unserved[t] ?? 0), bad = known(t) && rep.low.some((l) => l.includes(t));
          svg.append(s('rect', { x: X(t) + 1.2, y: B - a, width: w - 2.4, height: a, style: 'fill:var(--cold)' }), s('rect', { x: X(t) + 1.2, y: B - a - b - 1.5, width: w - 2.4, height: b, style: `fill:${bad ? 'var(--bad)' : 'var(--hot)'}` }));
          if (z) svg.append(s('rect', { x: X(t) + 1.2, y: B - a - b - z - 4, width: w - 2.4, height: z, style: 'fill:var(--bad)' }));
          svg.append(s('rect', { x: X(t) + 0.4, y: B - a - 2, width: w - 0.8, height: 3.6, rx: 1.8, style: 'fill:var(--ink)' }));
        }
        // What is left in each store, hour by hour
        const y0 = 182, k = 34 / base.sites[0].budget; svg.append(s('line', { x1: L, x2: W - L, y1: y0, y2: y0, style: 'stroke:var(--ink-2);stroke-width:1' }));
        rep.left.forEach((l, i) => {
          const pts = [[L, y0 - 34 + i * 1.5]]; l.forEach((q, t) => known(t) && pts.push([X(t + 1), y0 - Math.max(0, q) * k + (q === l[0] ? i * 1.5 : 0)]));
          svg.append(s('polyline', { points: pts.map((q) => q.join(',')).join(' '), style: `fill:none;stroke:var(${i ? '--hot' : '--cold'});stroke-width:2.6;stroke-linejoin:round` }));
          if (rep.dry[i] !== null && known(rep.dry[i])) svg.append(s('circle', { cx: X(rep.dry[i] + 1) - w / 2, cy: y0, r: 5, style: 'fill:var(--bad);stroke:var(--paper-2);stroke-width:2' }));
        });
        svg.append(txt(L, 12, `${clock(t0)[0].toUpperCase()}${clock(t0).slice(1)}: ${fmt(mwh(rep.load[0][t0]), 1)} cool, ${fmt(mwh(rep.load[1][t0]), 1)} warm`, { style: 'font:600 13px Barlow,sans-serif;fill:var(--ink)' }));
        svg.append(txt(L + 2, 145, 'Cold left in each store', { 'paint-order': 'stroke', style: 'font:600 13px Barlow,sans-serif;fill:var(--ink-2);stroke:var(--paper-2);stroke-width:3px' }));
        [[0, 'Midnight', 'start'], [6, '6 am', 'middle'], [12, 'Noon', 'middle'], [18, '6 pm', 'middle'], [24, 'Midnight', 'end']].forEach(([t, n, a]) => svg.append(txt(X(t), 200, n, { 'text-anchor': a })));
        svg.setAttribute('aria-valuenow', mwh(rep.load[0][t0])); svg.setAttribute('aria-valuetext', `${clock(t0)}: ${fmt(mwh(rep.load[0][t0]), 1)} MWh at the cool site, ${fmt(mwh(rep.load[1][t0]), 1)} at the warm site`);
      }
      let down = false; const put = (e) => { const r = svg.getBoundingClientRect(), px = ((e.clientX - r.left) / r.width) * W, py = ((e.clientY - r.top) / r.height) * H; split(clamp(Math.floor((px - L) / w), 0, 23), ((B - py) / S) * PER_MWH); };
      svg.addEventListener('pointerdown', (e) => { down = true; svg.setPointerCapture(e.pointerId); put(e); }); svg.addEventListener('pointermove', (e) => down && put(e));
      for (const n of ['pointerup', 'pointercancel']) svg.addEventListener(n, () => { down = false; });
      svg.addEventListener('keydown', (e) => { const t = hour(), k = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 2], ArrowDown: [0, -2] }[e.key]; if (!k) return; e.preventDefault(); if (k[0]) { T = clamp(t + k[0], 0, 23); playing = false; seen = true; apply(); scene(0); } else split(t, cool[t] + k[1]); });
      const key = (c, t) => h('span', { style: 'display:inline-flex;align-items:center;gap:6px' }, h('i', { style: `width:12px;height:12px;border-radius:3px;background:var(${c})` }), t);
      return { draw, el: h('figure', h('figcaption', { style: 'display:flex;flex-wrap:wrap;gap:2px 14px' }, h('span', { style: 'margin-right:auto' }, 'Drag to share the work'), key('--cold', 'Cool site'), key('--hot', 'Warm site')), svg) };
    }
    live = () => {
      const lo = lowerBound(base, day.demand_prices, day.sites.map((s) => s.store_toll)), t = facts.campus.network_first_look.sites.filter((s) => s.load_floor_MW !== null);
      return h('div', { style: 'display:grid;gap:14px' },
        ui.table(['For this day', 'MWh'], [['Lowest any plan could use', `${lo} = ${fmt(lo.value, 3)}`], ['The recorded plan', `${best} = ${fmt(best.value, 3)}`], ['The plan on your screen', rep?.ok && !Object.keys(unserved).length && !extra ? `${rep.cost} = ${fmt(rep.cost.value, 3)}` : 'breaks a limit, or serves a different day'], ['Best plan with lights, pumps and fixed loads added', `${day.utility_MWh} = ${fmt(Q(day.utility_MWh).value, 2)}`]]),
        ui.chart({ title: 'Lowest load against heat sink temperature', x: { min: 30, max: 40, label: 'Sink temperature, °C', unit: '°C', ticks: [30, 32, 34, 36, 38, 40] }, y: { min: 0, max: 7, unit: 'MW', ticks: [0, 2, 4, 6] }, series: [{ name: 'Lowest load, MW', kind: 'hot', label: true, labelAt: 0.75, pts: t.map((s) => [s.recooling_C, s.load_floor_MW]) }] }));
    };

    // ================================================================ on and off
    return {
      group: g,
      enter(here, el) {
        const plot = planner(), v = ui.verdict(), nums = ui.readouts({ cool: ['Cool store at midnight', 'MWh'], warm: ['Warm store at midnight', 'MWh'], gap: ['Above the best plan', 'MWh'] });
        const go = ui.button('Run the day', () => {
          if (playing) { playing = false; apply(); return; }
          if (seen && !rep.ok && !Object.keys(unserved).length) choose('best');
          seen = true; if (calm) { finish(); return; }
          T = 0; wait = 0.3; playing = true; sites.forEach((s) => { s.cold = 1; }); apply(); scene(0);
        }, { kind: 'main' });
        const pick = ui.choice({ label: 'Or let a rule share it', options: [['even', 'Evenly'], ['cool', 'Cool site first'], ['best', 'Use the solver']], value: preset, onChange: (k) => { sound.play('clunk'); choose(k); if (k === 'best') done('network'); } });
        const add = ui.button('Add one more MWh at 2 pm', () => {
          playing = false; seen = true; const undo = Object.keys(unserved).length; preset = 'best'; pick.set('best'); setExtra(undo ? 0 : extra + 1); T = PEAK; apply(); scene(0);
          if (Object.keys(unserved).length) { sound.play('alarm'); done('network'); } else sound.play('clunk');
        });
        U = { v, nums, go, pick, add, plot, at: here.tag('', V(), { prio: 2 }), over: here.tag('1 MWh with nowhere to go', hop.clone().add(g.position).add(V(0, 0.5, 0)), { cls: 'tag bad', prio: 6 }), tank: sites.map((s) => here.tag('', s.tank, { cls: 'tag cold', prio: 3 })), name: sites.map((s) => here.tag('', s.head, { prio: 4 })) };
        el.append(go, v, plot.el, pick, add, nums, ui.note('Each lit rack is 1 MW. Orange racks are living off the store, which does not refill that day. The day, the prices and the steady cooling are made up to test the sums. The building itself is meant to cool its full 10 MW without the store.'));
        bar3.forEach((b, t) => { let from = 0; here.onDrag(b.bar, V(0, 1, 0), (m, s) => { if (s === 'start') { from = cool[t]; T = t; playing = false; seen = true; apply(); scene(0); } else split(t, from + (m / HM) * PER_MWH); }); });
        choose('even'); seen = false; T = 12; apply(); scene(0);
      },
      tick(dt) {
        beads.forEach((b) => b.tick(dt)); if (spill.visible && spillT < 3) pour(dt); sites.forEach((s) => s.steam.tick(dt));
        if (playing) {
          if (wait > 0) wait -= dt; else {
            const was = hour(), f = failAt(); T += dt * 3.4;
            if (T >= (Object.keys(unserved).length ? PEAK + 1 : f !== null ? f + 0.98 : HOURS)) finish();
            else if (hour() !== was) { sound.play('tick'); apply(); }
          }
        }
        scene(dt);
      },
      exit() { playing = false; U = null; },
    };
    function finish() { playing = false; const over = Object.keys(unserved).length, bad = failAt() !== null || over; T = over ? PEAK : failAt() ?? (calm ? 16 : HOURS - 1); apply(); scene(0); sound.play(bad ? 'alarm' : 'chime'); done('network'); }
  },
};
