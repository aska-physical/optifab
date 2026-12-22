import * as M from '../models/sinks.js';
import { COP } from '../models/cooling.js';

const T_MIN = 20, T_MAX = 45;

export default {
  id: 'sinks', zone: 'cool', el: ['G2', 'N4'], prio: 5,
  pin: [56, 2.6, 26], name: 'Heat to the ground', hook: 'Warm the ground up and find where the cooling gives out',
  title: 'The heat ends up in the ground and the sky',
  lede: 'All the heat the servers make has to leave the site. Water carries most of it down a well into wet sand. The foundation piles pass some to the soil, like radiators buried under the building. The roof gives off a little to the cold sky.',
  view: { pos: [160, 9, 74], target: [22, -7.5, -4.5] },
  isolate: { hide: ['trees', 'people', 'truck', 'site', 'soil'], soil: 0.15 },
  value: [
    { big: '9.62 MW', label: 'of heat goes into the wet sand at full load', was: 'About 230 litres a second at a 10 °C rise: several wells and a permit' },
    { big: '200', label: 'piles that hold up the building and cool it too', was: 'Ordinary piles only hold it up' },
    { big: '41.46 °C', label: 'is the warmest the ground may be. Above it, no machine could do what ours claims', was: 'Our first design did not state a limit' },
  ],
  site: [
    { h: 'What you would install', p: 'Drilled wells into the wet sand, some to take cool water out and some to put warm water back. One pair is drawn, but it would take several. How many is not worked out. Loops of plastic pipe tied to the steel cages of 200 piles before the concrete goes in. Panels on the roof that give off heat to the sky.' },
    { h: 'What is different on the job', p: 'The pile loops go in with the cages, so the pipe crew works alongside the piling crew. Each loop needs a pressure test before and after the pour, because nobody can get back to a crushed pipe. The wells need a permit, and some places limit how warm the returned water may be.' },
    { h: 'Why it matters to the owner', p: 'There are no cooling towers, so no water is lost to the air. The whole cooling plant depends on the ground staying cool enough, though. The site survey has to answer that before anyone pays for a machine.' },
  ],
  hood: [
    { h: 'Why warm ground is trouble', p: 'Heat only flows from hot to cool. A heat-driven chiller earns its cold from the drop between the 58 °C water and the place where the heat ends up. A warmer sink means a smaller drop. The first and second laws of thermodynamics set the most that any machine can make:' },
    { eq: 'COP ≤ T_c/(T_a − T_c) · (T_h − T_a)/T_h\nT_h = 58 °C   hot water that drives it\nT_c = 18 °C   warmest chilled water\nT_a           where the heat goes\n(all in kelvin: add 273.15)' },
    'COP is the cold made for each unit of drive heat. Our design claims 0.62. Put that in and turn the formula round, and the sink can be no warmer than 41.46 °C. For chilled water at 15 °C the limit is 40.11 °C.',
    { h: 'It gives out before the limit', p: 'Real machines reach only part of that limit. At 30 °C the claimed 0.62 is 30% of it. **Assumption A-4** says the machine keeps that same share at any temperature. Then the smallest load that still cools itself climbs like this:' },
    { eq: 'P_min(T_a) = 0.2127 MW / ((1 + COP(T_a))·0.85 − 1)' },
    'Below 30 °C the picture holds the COP at 0.62. The formula would give more, but nothing upstream supports a better machine.',
    { h: 'How the heat is shared out', p: '200 piles × 25 m × 50 W per metre is 0.25 MW. The roof is 2,500 m² × 93 W per square metre, which is 0.232 MW at its best moment. The balance counts 55% of that. The wells take the rest: 10 − 0.25 − 0.128 = 9.62 MW.' },
    { eq: 'flow = heat / (4.18 × rise)\n     = 9,620 kW / (4.18 × 10 °C) = 230 litres a second' },
    { h: 'What is drawn and what is computed', p: 'The numbers, the lit racks and the verdict are computed. The warm patch, the two wells and their depth are drawn to show the idea. How far it would really spread has not been worked out.' },
  ],
  sure: [
    { h: 'We found this hole in our own design', p: 'The first version of the design claimed a COP of 0.62 and never said how warm the heat sink could be. When we checked it against the laws of physics, the claim turned out to have a limit at 41.46 °C. The next version states it, and names 30 °C as its design value.' },
    { h: 'What we are assuming', p: '' }, { list: ['30 °C is a proposal. It has no source yet and the owner has not confirmed it.', 'A-4, the constant share of the limit, is our assumption. Test data from a real machine should replace it.', 'The 10 °C rise is our example. At 5 °C the wells would have to carry twice as much water. The number of wells, the pumps to suit and the permit are not worked out.', 'The 50 W per metre of pile and the sky cooling of the roof are model inputs. Neither has been measured here.', 'The roof figure counts the whole roof as bare. Plant up there would shade part of it, and the wells would have to take a little more.'] },
    { h: 'Still open: the yearly balance', p: 'At full load all year, 84 GWh of heat goes down in one direction and none is shown coming back. The sand would keep getting warmer. How long it stays below the limit has not been computed. This is the largest open question about the cooling, and nothing in the plan measures the ground temperature yet.' },
    { h: 'What would prove us wrong', p: 'A test well on the real site. If the sand is already warm, or warms too fast, the plant needs another place to put its heat.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'heat flows, temperatures, the 41.46 °C limit'], ['aska-physical/optifab', 'docs/MODEL.md', 'sections 1, 2 and 13'], ['aska-physical/optifab', 'verify.py', 'the balance that gives 9.62 MW']],

  setup({ kit, ui, sound, facts, done, building, world, calm }) {
    const { view } = this;
    const { THREE, V, own, mat, box, cyl, group, pipe, many, flow, heat, clamp, damp, lerp, C } = kit;
    const d = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, wells = facts.campus.plant.pue_reproduction.Q_ates_MW, year = facts.campus.plant.pue_reproduction.annual_heat_to_aquifer_GWh_th;
    const g = group(), PI = Math.PI, D = building.DIM.soil;

    // ---------------------------------------------- a glass block of ground, cut to the site
    const layers = [[0.4, 5, C.soil1, 0.13], [5, 13, C.soil2, 0.15], [13, 21, C.soil3, 0.17], [30, D.depth, C.rock, 0.5]];
    for (const [a, b, c, o] of layers) { const m = box(D.x * 2 - 0.4, b - a - 0.05, D.z * 2 - 0.4, own(c, { opacity: o, roughness: 1, side: THREE.BackSide }), 0, -b); m.renderOrder = -1; g.add(m); }
    g.add(new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(D.x * 2, D.depth - 0.4, D.z * 2)), new THREE.LineBasicMaterial({ color: 0x8b6a4e, transparent: true, opacity: 0.55 }))); g.children.at(-1).position.y = -(D.depth + 0.4) / 2;
    // A thin apron, so the building and the yard stand on something
    g.add(box(D.x * 2, 0.12, D.z * 2, own(C.apron, { opacity: 0.35, roughness: 1 }), 0, -0.55));
    // The wet sand: a slab of water with grains in it. Grains near the warm well take its colour.
    g.add(box(D.x * 2 - 0.4, 8.6, D.z * 2 - 0.4, own(C.aquifer, { opacity: 0.2, roughness: 0.3, side: THREE.BackSide }), 0, -29.8));
    const HOT = V(56, -26, -30), COLD = V(56, -26, 26), NG = 2600, grains = many(new THREE.IcosahedronGeometry(0.34, 0), own(0xffffff, { roughness: 0.7 }), NG, (i, q) => {
      const h = (k) => { const s = Math.sin(i * 12.9898 + k * 78.233) * 43758.5453; return s - Math.floor(s); };
      q.position.set(lerp(-D.x + 1, D.x - 1, h(1)), lerp(-29.2, -21.8, h(2)), lerp(-D.z + 1, D.z - 1, h(3))); q.rotation.set(h(4) * 6, h(5) * 6, 0); q.scale.setScalar(0.55 + h(6) * 0.75);
    });
    grains.castShadow = false; g.add(grains);
    const far = new Float32Array(NG), near = new Float32Array(NG), hm = new THREE.Matrix4(), hp = V();
    for (let i = 0; i < NG; i++) { grains.getMatrixAt(i, hm); hp.setFromMatrixPosition(hm); far[i] = Math.hypot((hp.x - HOT.x) * 0.72, (hp.y - HOT.y) * 0.6, hp.z - HOT.z) + Math.sin(i) * 1.6; near[i] = Math.hypot((hp.x - COLD.x) * 0.8, hp.z - COLD.z) + Math.cos(i) * 1.6; }

    // ---------------------------------------------------------------- piles as radiators
    const pileMat = own(0xe6d8c6, { roughness: 0.7 }), PX = (i) => -23.75 + (i % 20) * 2.5, PZ = (i) => -22.5 + Math.floor(i / 20) * 5;
    const piles = many(new THREE.CylinderGeometry(0.3, 0.3, 24.4, 10), pileMat, 200, (i, q) => q.position.set(PX(i), -12.9, PZ(i))); g.add(piles);
    // One pile at the near corner with its pipe loop shown
    const loops = group(); g.add(loops);
    const loopFlows = [];
    for (const [i, z] of [[199, 22.5], [197, 22.5], [195, 22.5], [193, 22.5], [191, 22.5]]) { const x = PX(i), p = [[x - 0.42, -0.6, z + 0.42], [x - 0.42, -24.6, z + 0.42], [x + 0.42, -24.6, z + 0.42], [x + 0.42, -0.6, z + 0.42]]; loops.add(pipe(p, 0.07, mat('hot', { opacity: 0.45 }))); const f = flow(p, { size: 0.2, gap: 1.5, speed: 3 }); f.color((u) => heat(0.86 - 0.5 * u, new THREE.Color())); loops.add(f); loopFlows.push(f); }

    // ---------------------------------------------------- racks that must stay busy, lit
    const spots = [0, 1].flatMap((k) => building.hall[k].spots.map(([x, z]) => [x + 0.6, building.parts[`racks${k}`].home.y + 1.175, z])), NR = spots.length;
    const order = spots.map((_, i) => i).sort((a, b) => spots[a][1] - spots[b][1] || spots[b][2] - spots[a][2] || spots[b][0] - spots[a][0]), rackMat = own(0xffffff, { roughness: 0.5 });
    rackMat.onBeforeCompile = (s) => { s.fragmentShader = s.fragmentShader.replace('#include <emissivemap_fragment>', '#include <emissivemap_fragment>\ntotalEmissiveRadiance += vColor.rgb * max(vColor.r - 0.3, 0.0) * 0.8;'); };
    const racks = many(new THREE.BoxGeometry(1.2, 2.35, 1.25), rackMat, NR, (i, q) => q.position.set(...spots[order[i]])); g.add(racks);
    const paintRacks = (n, bad) => { const on = new THREE.Color(bad ? 0xe5201a : C.hot), off = new THREE.Color(0x2c3942); for (let i = 0; i < NR; i++) racks.setColorAt(i, i < n ? on : off); racks.instanceColor.needsUpdate = true; };

    // ------------------------------------------------------------------ the heat, moving
    const glass = (c) => mat(c, { opacity: 0.32, roughness: 0.15 }), F = [];
    const run = (pts, r, c, o) => { g.add(pipe(pts, r, glass(c))); const f = flow(pts, { color: c, size: r * 0.9, gap: 1.5, speed: 7, ...o }); g.add(f); F.push(f); return f; };
    const down = run([[27.2, 1.6, -6.8], [32, 1.6, -6.8], [43, 1.6, -6.8], [43, 0.6, -10], [43, 0.6, -30], [56, 0.6, -30], [56, -26, -30]], 0.42, 'hot');
    const up = run([[56, -26, 26], [56, 1.9, 26], [44.4, 1.9, 26], [44.4, 1.9, -4], [38, 1.6, -4], [27.2, 1.1, -4]], 0.42, 'cool');
    const sky = [-18, -7, 7, 18].flatMap((x) => [-12, 12].map((z) => flow([[x, 13, z], [x, 26, z]], { color: 'warm', size: 0.26, gap: 2.4, speed: 3.4, stretch: 2.6 }))); g.add(...sky);
    for (const s of [HOT, COLD]) { const c = s === HOT ? 'hot' : 'cold'; for (let k = 0; k < 6; k++) { const r = new THREE.Mesh(new THREE.TorusGeometry(0.5, 0.06, 6, 20).rotateX(PI / 2), mat('steel')); r.position.set(s.x, -22.4 - k * 1.2, s.z); g.add(r); } g.add(cyl(0.55, 7, glass(c), s.x, -29.2, s.z)); }

    // ----------------------------------------------------- a thermometer you can pull
    const TX = 34, TZ = 39, H0 = 2.4, H1 = 15.4, yOf = (t) => lerp(H0, H1, (t - T_MIN) / (T_MAX - T_MIN));
    const merc = own('cold', { glow: 0.35, roughness: 0.3 }), column = cyl(0.55, 1, merc, TX, 1, TZ), bulb = kit.ball(1.35, merc, TX, 1.0, TZ);
    const grip = group(cyl(1.35, 0.55, 'hivis', 0, -0.275, 0), new THREE.Mesh(new THREE.TorusGeometry(1.35, 0.13, 10, 30).rotateX(PI / 2), mat('carbon'))); grip.position.set(TX, H0, TZ);
    const limitY = yOf(M.warmestSink()), ring = new THREE.Mesh(new THREE.TorusGeometry(1.05, 0.14, 10, 30).rotateX(PI / 2), mat('bad')); ring.position.set(TX, limitY, TZ);
    g.add(column, bulb, cyl(0.85, H1 + 0.2, mat(0xd8eef6, { opacity: 0.3, roughness: 0.05 }), TX, 1, TZ), kit.ball(0.85, mat(0xd8eef6, { opacity: 0.3, roughness: 0.05 }), TX, H1 + 1.2, TZ), grip, ring, cyl(1.9, 0.5, 'steel', TX, -0.5, TZ),
      many(new THREE.BoxGeometry(0.75, 0.07, 0.07), 'carbon', 26, (i, q) => { q.position.set(TX + 0.95, yOf(T_MIN + i), TZ + 0.2); q.scale.x = i % 5 ? 0.55 : 1; }));

    // ------------------------------------------------------------------------- state
    let T = M.DESIGN, goal = T, spread = 0, going = false, U = null, tags = null, lastState = '', painted = -1, dragFrom = T;
    const cop = (t) => (t <= M.DESIGN ? COP : M.realCop(t)), floor = (t) => (t <= M.DESIGN ? M.floorAt(M.DESIGN) : M.floorAt(t));
    const warm = (t) => clamp((t - T_MIN) / (M.warmestSink() - T_MIN)) ** 1.6;
    function paintGround() {
      const c = new THREE.Color(), base = 0.16 + 0.34 * warm(T), R = 9 + 40 * spread; // drawn radius, in metres
      for (let i = 0; i < NG; i++) { const w = clamp((R - far[i]) / 9 + 0.5) * (going ? 1 : 0.0), k = clamp((16 - near[i]) / 10) * (1 - w); heat(clamp(base + (0.86 - base) * w - 0.1 * k), c); grains.setColorAt(i, c); }
      grains.instanceColor.needsUpdate = true;
    }
    function refresh() {
      const f = floor(T), rev = M.reversible(T), limit = M.warmestSink(), share = f / M.PLATE;
      const st = T >= limit ? 'law' : f > M.PLATE ? 'none' : f > 1.5 ? 'warn' : 'ok';
      column.scale.y = yOf(T) - 1; column.position.y = 1 + (yOf(T) - 1) / 2; grip.position.y = yOf(T); merc.color.copy(heat(0.12 + 0.72 * warm(T))); merc.emissive.copy(merc.color);
      paintRacks(st === 'law' || st === 'none' ? NR : Math.max(1, Math.round(share * NR)), st === 'law' || st === 'none');
      const v = st === 'law' ? 0.12 : st === 'none' ? 0.3 : 1; F.forEach((q) => (q.speed = 7 * v)); up.color(heat(0.3 + 0.5 * warm(T)).getHex());
      if (st !== lastState) { if (lastState && (st === 'law' || st === 'none')) sound.play('alarm'); else if (lastState && st === 'ok') sound.play('chime'); lastState = st; }
      if (!U) return;
      if (st === 'ok') U.v.say('ok', `The campus cools itself with ${ui.fmt(f, 2)} MW of servers running or more. That is ${ui.fmt(share * 100, 1)}% of full load.`, 'Plenty of room');
      else if (st === 'warn') U.v.say('warn', `${ui.fmt(share * 100, 0)}% of the servers must stay busy just to make enough heat to cool the building. The lit racks show how many.`, 'Losing its margin');
      else if (st === 'none') U.v.say('bad', 'Even with every rack flat out, the building can no longer cool itself. It needs another chiller or a cooler place for the heat.', 'No load is enough');
      else U.v.say('bad', `At ${ui.fmt(T, 1)} °C the best machine that physics allows makes ${ui.fmt(rev, 2)} units of cold for each unit of heat. Ours claims 0.62. The claim cannot be true here. We found this limit when we checked our own first design.`, 'Against the laws of physics');
      U.nums.set({ rev: rev > 9.99 ? 'over 10' : ui.fmt(rev, 2), cop: ui.fmt(cop(T), 2), floor: f > M.PLATE ? 'none' : `${ui.fmt(f, 2)} MW` }); U.sl.set(Math.round(T * 2) / 2);
      tags.t.el.textContent = `${ui.fmt(T, 1)} °C`; tags.t.w = 0; tags.t.at.y = yOf(T) + 0.9; tags.t.el.className = `tag ${st === 'ok' ? '' : st === 'warn' ? 'hot' : 'bad'}`;
      tags.c.el.textContent = `Water comes up at ${ui.fmt(T, 1)} °C`; tags.c.el.className = `tag ${st === 'ok' ? 'cold' : st === 'warn' ? 'hot' : 'bad'}`; tags.c.w = 0;
      tags.r.el.textContent = st === 'law' || st === 'none' ? 'Cannot cool itself' : 'Racks that must stay busy'; tags.r.w = 0; tags.r.el.className = `tag ${st === 'law' || st === 'none' ? 'bad' : 'hot'}`;
    }
    const pts = (f) => Array.from({ length: 101 }, (_, i) => 30 + i * 0.12).map((t) => [t, f(t)]).filter((p) => p[1] <= 10.4);
    const chart = ui.chart({ title: 'Smallest load that cools itself. Dashed: the limit of physics', x: { min: 30, max: 42, label: 'Temperature of the place the heat goes', unit: '°C', ticks: [30, 34, 38, 42] }, y: { min: 0, max: 10, unit: 'MW', ticks: [0, 5, 10] }, series: [{ name: 'MW of servers', kind: 'hot', label: true, labelAt: 0.86, pts: pts(M.floorAt) }], limit: { x: M.warmestSink(), text: '' }, alt: 'The smallest load climbs slowly from 0.56 megawatts at 30 degrees and then steeply past 38. It leaves the chart before 41 degrees.' });
    const sites = facts.campus.network_first_look.sites.map((s) => [`${s.recooling_C} °C`, ui.fmt(s.sorption_cop, 3), s.load_floor_MW === null ? 'none is enough' : `${ui.fmt(s.load_floor_MW, 3)} MW`]);
    this.hood.splice(this.hood.findIndex((x) => x.eq?.startsWith('P_min(')) + 1, 0, { table: [['Heat goes to', 'COP', 'Smallest load'], sites] }, chart);
    refresh(); paintGround();

    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: ['trees', 'people', 'truck', 'site', 'soil', 'piles', 'racks0', 'racks1', 'yardpipes', 'wallFront', 'wallRight', 'ducts0', 'ducts1', 'power0', 'power1', 'control', 'fab', 'substation'], ghost: ['pcm', 'plinths', 'basalt'] });
        const v = ui.verdict(), nums = ui.readouts({ floor: ['Smallest load that works'], rev: ['Most cold physics allows'], cop: ['What our machine makes'] });
        const go = ui.button('Send the heat down', () => { going = true; spread = calm ? 0.55 : 0; sound.play('whoosh'); done('sinks'); go.label('Start the warm patch again'); paintGround(); }, { kind: 'main' });
        const sl = ui.slider({ label: 'How warm is the place the heat goes?', min: T_MIN, max: T_MAX, step: 0.5, value: T, unit: '°C', onInput: (x) => { goal = T = x; refresh(); paintGround(); chart.at(T >= 30 && T <= 41 ? T : null); if (!going) go.click(); }, hint: 'Or drag the yellow ring on the thermometer. The design value is 30 °C.' });
        U = { v, nums, sl }; if (going) go.label('Start the warm patch again');
        el.append(go, sl, v, nums, ui.note(`Cold is counted for each unit of heat that drives the machine. The picture shows one pair of wells. At full load all year, ${ui.fmt(year, 0)} GWh of heat goes down and none comes back. What that does to the sand is not worked out yet.`));
        tags = { t: here.tag(`${T} °C`, V(TX, yOf(T) + 0.9, TZ), { cls: 'tag', prio: 6 }), r: here.tag('Racks that must stay busy', V(5, 9.4, 12), { cls: 'tag hot', prio: 5 }), w: here.tag(`Wells: ${ui.fmt(wells, 2)} MW`, V(56, -20.5, -30), { cls: 'tag hot', prio: 4 }), p: here.tag(`200 piles: ${ui.fmt(d.Q_energy_piles_MW, 2)} MW`, V(12, -13, 23), { cls: 'tag hot', prio: 4 }), s: here.tag(`Roof: ${ui.fmt(d.Q_sky_roof_peak_MW, 3)} MW${innerWidth <= 760 ? '' : ' at its peak'}`, V(18, 14.5, -4), { cls: 'tag hot', prio: 3 }), c: here.tag('Water comes up', V(56, -20.5, 26), { cls: 'tag cold', prio: 3 }) };
        here.onDrag(grip, V(0, 1, 0), (m, phase) => { if (phase === 'start') dragFrom = T; const x = clamp(dragFrom + (m / (H1 - H0)) * (T_MAX - T_MIN), T_MIN, T_MAX); if (Math.abs(x - T) < 0.05 && phase !== 'end') return; sl.input.value = x; sl.input.dispatchEvent(new Event('input')); });
        if (innerWidth <= 760) { const { pos, target } = view; const at = [target[0] + 2, target[1] + 4, target[2]]; world.flyTo({ pos: pos.map((v, i) => at[i] + (v - target[i]) * 1.75), target: at, fov: 38, time: 1.7 }); } // a phone shows less width
        refresh(); paintGround();
      },
      tick(dt) {
        const n = going ? 1 : 0; [...F, ...sky, ...loopFlows].forEach((q) => { q.visible = !!n; if (n) q.tick(dt); });
        if (going && !calm && spread < 1) { spread = Math.min(1, spread + dt / 26); if (Math.abs(spread - painted) > 0.004) { painted = spread; paintGround(); } }
      },
      exit() { U = null; tags = null; },
    };
  },
};
