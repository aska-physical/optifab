import { widen } from './venturi.js';
import { fmt } from '../ui.js';
import { IT, RACKS, RACK_MW, GRID, FREED, PUE, mostRacks, fits, draw, overhead, water, coolingOrdinary, coolingOurs } from '../models/racks.js';

const KEEP = ['roof', 'wallLeft', 'wallFront', 'wallRight', 'trees', 'people', 'truck', 'control', 'ducts0', 'ducts1', 'racks0', 'racks1', 'columns1'];
const PLANT = ['chiller', 'pcm', 'basalt', 'wells', 'yardpipes', 'plinths'];
const LOW = mostRacks('ours'), HIGH = mostRacks('ours', 'loop'), TOP = 165, ordinaryRacks = (cop) => mostRacks('ordinary', 'all', cop), GOOD = ordinaryRacks(6);

export default {
  id: 'racks', zone: 'point', el: ['H2', 'M1', 'M3'], prio: 9,
  pin: [7, 3.2, 15.5], name: 'More computing', hook: 'Turn saved cooling power into more racks',
  title: 'Cool with less, compute with more',
  lede: 'A site gets one connection to the electricity grid, and it is a fixed size. Think of it as one main fuse for the whole building. Whatever the cooling does not use can run computers. Everything else in this building helps to shrink the cooling share.',
  view: { pos: [35, 51, 125], target: [4, 2.6, 3], fov: 28 },
  open: 0.55, isolate: { hide: KEEP },
  value: [
    { big: `${LOW - RACKS} to ${HIGH - RACKS}`, label: 'more racks on the same grid connection than with a basic chiller (COP 3)', was: `Against a good one (COP 6): ${LOW - GOOD} to ${HIGH - GOOD}` },
    { big: '0 litres', label: 'of drinking water evaporated, by design', was: `Cooling towers: ${fmt(water(IT))} million litres a year, about ${Math.round(water(IT) / 2.5)} Olympic pools. Chillers cooled by air: none` },
  ],
  site: [
    { h: 'What you would install', p: 'The same racks, the same substation and the same incoming cable. What changes is around them: water pipes to each rack, a chiller that runs on the servers’ own heat, and ground loops in place of cooling towers.' },
    { h: 'What is different on the job', p: 'There are no cooling towers on the roof or in the yard, so no tower steelwork, no make-up water main and no drain for them. There is more pipework indoors, and it has to be in before the racks arrive.' },
    { h: 'Why it matters to the owner', p: 'A bigger grid connection can take years to get. Racks that fit on the connection you already have do not need to wait for it.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'power shares, freed power, water'], ['aska-physical/funi-frame', 'verify.py', 'how both power shares are worked out'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 1, the extra server load, and section 8, the Google result'], ['aska-physical/optifab', 'results/certificate.json', 'the same figures, rebuilt']],

  setup({ kit, ui, sound, facts, done, building, calm, world }) {
    const { THREE, V, C, own, mat, box, cyl, group, many, pipe, path, flow, puffs, sign, clamp, damp, smooth, lerp } = kit;
    const plant = facts.campus.plant, ts = facts.frame.domain_5_6_three_tier_tes_and_closed_loop_cooling, led = facts.campus.ledger_context, f = ui.fmt;
    const g = group();
    // ------------------------------------------------------------------ racks: 120 as in the building, 45 more spaces
    const spots = [...building.hall[0].spots.map(([x, z]) => [x + 0.6, z, 0]), ...building.hall[1].spots.map(([x, z]) => [x + 0.6, z, 1])];
    for (const z of [15.25, 11.75, 6.25, 2.75, -2.75, -6.25, -11.75, -15.25]) for (let i = 0; i < 6; i++) if (spots.length < TOP) spots.push([-10.1 - i * 1.32, z, 1]);
    const rackGeo = new THREE.BoxGeometry(1.15, 2.35, 1.2), { side, face } = building.rackMats, white = own('hivis', { roughness: 0.5 }), dark = own(0x323b42, { roughness: 0.7 });
    const mk = (mats, n) => { const o = new THREE.InstancedMesh(rackGeo, mats, n); o.castShadow = o.receiveShadow = true; o.frustumCulled = false; g.add(o); return o; };
    const lit = mk([side, side, side, side, face, face], TOP), fresh = mk([white, white, white, white, face, face], TOP - RACKS), off = mk([dark, dark, dark, dark, dark, dark], TOP);
    const caps = new THREE.InstancedMesh(new THREE.BoxGeometry(0.98, 0.09, 1.02), own(0xffffff, { basic: true }), TOP); caps.frustumCulled = false; g.add(caps);
    const pads = many(new THREE.BoxGeometry(1.2, 0.02, 1.25), own('hivis', { opacity: 0.45 }), TOP - RACKS, (i, d) => d.position.set(spots[RACKS + i][0], 0.03, spots[RACKS + i][1])); g.add(pads);
    // ------------------------------------------------------- the power bar: one plate is 0.1 MW, the frame is the grid limit
    const W = 3, B = { x: -GRID * W / 2, y: 1.1, z: 31 }, N = 195, plates = new THREE.InstancedMesh(new THREE.BoxGeometry(0.24, 2.6, 2.6), own(0xffffff, { roughness: 0.55 }), N); plates.castShadow = plates.receiveShadow = true; plates.frustumCulled = false; g.add(plates);
    const goldMat = own('hivis', { roughness: 0.55, glow: 0.1 }), gold = new THREE.InstancedMesh(plates.geometry, goldMat, N); gold.castShadow = gold.receiveShadow = true; gold.frustumCulled = false; world.onNight((k) => { goldMat.emissiveIntensity = 0.1 + k * 0.6; });
    const end = B.x + GRID * W, bar = group(plates, gold); g.add(bar);
    g.add(box(GRID * W + 0.9, 0.35, 3.2, 'concreteDark', 0, 0, B.z), box(GRID * W + 0.5, 0.3, 0.3, 'steel', 0, 0.8, B.z - 1), box(GRID * W + 0.5, 0.3, 0.3, 'steel', 0, 0.8, B.z + 1), many(new THREE.BoxGeometry(0.3, 0.5, 2.6), 'steel', 9, (i, d) => d.position.set(B.x + (i * GRID * W) / 8, 0.58, B.z)));
    for (const x of [B.x - 0.2, end + 0.2]) g.add(box(0.26, 3.6, 0.26, 'carbon', x, 0.35, B.z - 1.45), box(0.26, 3.6, 0.26, 'carbon', x, 0.35, B.z + 1.45), box(0.26, 0.26, 3.16, 'carbon', x, 3.95, B.z));
    const board = sign(`Grid limit ${f(GRID, 1)} MW`, { w: 7.4, h: 1.5, bg: '#ffd21f', ink: '#10222b', size: 0.62 }); board.position.set(end - 3.4, 5.5, B.z + 1.4); g.add(board, box(7.6, 1.7, 0.12, 'carbon', end - 3.4, 4.65, B.z + 1.3), box(0.2, 1.0, 0.2, 'carbon', end + 0.2, 3.95, B.z + 1.4), box(0.2, 1.0, 0.2, 'carbon', end - 6.9, 3.72, B.z + 1.3));
    // Cable from the substation to the bar
    const run = path([[-37, 1.2, -28], [-37, 1.2, -24.5], [-29.5, 1.2, -24.5], [-29.5, 1.2, B.z], [B.x - 0.3, 1.9, B.z]]);
    const current = flow(run, { color: 'hivis', size: 0.42, gap: 2.6, speed: 9, stretch: 2.2 }); g.add(pipe(run, 0.3, 'steel', 12), current);
    const feeds = [-15, -3, 6].map((x) => { const p = path([[x, 1.2, B.z - 1.2], [x, 0.5, B.z - 2.2], [x, 0.5, 20.5]]), o = flow(p, { color: 'hivis', size: 0.26, gap: 1.5, speed: 6, stretch: 2 }); g.add(pipe(p, 0.18, 'steel'), o); return o; });
    // --------------------------------------------------------------- ordinary cooling: four towers that boil off water
    const towers = group(), fans = [], steam = []; g.add(towers);
    [[29.6, -17], [36.8, -17], [29.6, -7], [36.8, -7]].forEach(([x, z]) => {
      towers.add(box(6.6, 0.5, 7.6, 'concrete', x, 0, z), box(5.8, 4.2, 6.8, 'galv', x, 1.6, z), box(6.1, 0.25, 7.1, 'steel', x, 5.8, z), many(new THREE.BoxGeometry(6, 0.1, 0.5), 'steel', 10, (i, d) => { d.position.set(x, 2 + (i % 5) * 0.42, z + (i < 5 ? 3.55 : -3.55)); d.rotation.x = i < 5 ? 0.6 : -0.6; }), box(5.7, 1.1, 6.7, 'cool', x, 0.5, z));
      const c = new THREE.Mesh(new THREE.CylinderGeometry(2.05, 2.3, 1.5, 36, 1, true), mat('white', { side: THREE.DoubleSide })); c.position.set(x, 6.8, z); c.castShadow = true; towers.add(c);
      const fan = group(cyl(0.35, 0.3, 'steel'), many(new THREE.BoxGeometry(1.75, 0.07, 0.6), 'steel', 5, (i, d) => { const a = (i / 5) * Math.PI * 2; d.position.set(Math.cos(a) * 1.05, 0.15, Math.sin(a) * 1.05); d.rotation.set(0, -a, 0); d.rotateX(0.4); })); fan.position.set(x, 7.0, z); towers.add(fan); fans.push(fan);
      const s = puffs(V(x, 7.6, z), { n: 16, rise: 11, spread: 2.6, size: 1.5, opacity: 0.4, speed: 1.1 }); towers.add(s); steam.push(s);
    });

    let kind = 'ordinary', cop = 3, base = RACKS, n = RACKS, shown = RACKS, T = 0, u = null, out = false, move = 0, last = '', drawn = '', narrow = false;
    const d = new THREE.Object3D(), k = new THREE.Color(), cs = new THREE.Color(0x7f8b92), cb = new THREE.Color(C.bad), cd = new THREE.Color(0x59636a), glow = new THREE.Color(0xffe36b), gone = new THREE.Color(0x232a30);
    let part = [IT, overhead(IT, 'ordinary')], lift = [0, 0];
    const now = () => { const it = n * RACK_MW; return { it, over: overhead(it, kind, 'all', cop), all: draw(it, kind, 'all', cop), fit: fits(it, kind, cop) }; };
    function pose(dt = 0) {
      const a = calm ? 99 : 5;
      part = [damp(part[0], n * RACK_MW, a, dt || 1), damp(part[1], overhead(n * RACK_MW, kind, 'all', cop), a, dt || 1)];
      shown = calm || !dt ? n : n > shown ? Math.min(n, shown + dt * 22) : n; // extra racks light up one after another
      const goal = kind === 'ordinary' ? 1 : 0; move = calm || !dt ? goal : damp(move, goal, 7, dt); towers.visible = move > 0.05; towers.scale.y = Math.max(0.02, move);
      steam.forEach((s) => (s.amount = (out ? 0 : 1) * move * (n / RACKS)));
      const up = building.parts.racks1.g.position.y, key = [part[0].toFixed(2), part[1].toFixed(2), shown, n, kind, base, out, up.toFixed(3)].join(); if (key === drawn) return; drawn = key; // nothing has moved
      const c1 = Math.round(part[0] * 10), c2 = Math.min(N, Math.round((part[0] + part[1]) * 10)), lim = Math.round(GRID * 10);
      for (let i = 0; i < N; i++) { d.position.set(B.x + (i + 0.5) * W / 10, B.y + 1.3, B.z); d.rotation.set(0, 0, 0); const y = i < c1 && i < lim && !out; d.scale.setScalar(y ? 1 : 0.0001); d.updateMatrix(); gold.setMatrixAt(i, d.matrix); d.scale.setScalar(i < c2 && !y ? 1 : 0.0001); d.updateMatrix(); plates.setMatrixAt(i, d.matrix); plates.setColorAt(i, i >= lim ? cb : out ? cd : cs); }
      gold.instanceMatrix.needsUpdate = plates.instanceMatrix.needsUpdate = plates.instanceColor.needsUpdate = true;
      for (let i = 0; i < TOP; i++) {
        const [x, z, fl] = spots[i], extra = i >= RACKS, on = !out && i < shown, e = extra ? smooth(clamp((shown - i) / 5)) : 1, there = !extra || i < shown;
        d.position.set(x, 1.175 + (fl ? up : 0) + (extra ? (1 - e) * 2.5 : 0), z); d.rotation.set(0, 0, 0);
        const put = (o, j, v) => { d.scale.setScalar(v ? 1 : 0.0001); d.updateMatrix(); o.setMatrixAt(j, d.matrix); };
        const more = i >= base; if (extra) put(fresh, i - RACKS, there && on && more); put(lit, i, there && on && !more); put(off, i, there && !on);
        d.position.y += 1.23; d.scale.setScalar(there ? 1 : 0.0001); d.updateMatrix(); caps.setMatrixAt(i, d.matrix); caps.setColorAt(i, on ? k.copy(glow) : gone);
      }
      for (const o of [lit, fresh, off, caps]) o.instanceMatrix.needsUpdate = true; caps.instanceColor.needsUpdate = true;
      pads.visible = kind === 'ours'; pads.position.y = up;
      const power = out ? 0 : 1; current.amount = power; feeds.forEach((o) => (o.amount = power));
    }
    function say() {
      const q = now(), was = out; out = q.fit === 'no';
      if (out && !was && u) sound.play('alarm');
      if (!u) return;
      const extra = n - base, r = (x, p = 1) => f(x, p);
      u.nums.set({ it: r(q.it), over: r(q.over), w: kind === 'ordinary' ? f(water(q.it)) : '0' });
      if (out) u.v.say('bad', `${n} racks and their cooling want ${r(q.all)} MW. The connection gives ${r(GRID)} MW, so the main breaker trips. Take some racks off to bring it back.`, 'Lights out');
      else if (q.fit === 'maybe') u.v.say('warn', `${extra} more racks fit only if pumps and lights use no more than before. If they grow with the load, this trips.`, 'On the edge');
      else if (n >= base && kind === 'ordinary') u.v.say('idle', `${n} racks and a ${cop === 3 ? 'basic' : cop === 6 ? 'good' : 'better'} chiller fill the connection. ${r(q.over)} MW of it goes on cooling and the building. ${cop < 6 ? 'Try one more rack, or a better chiller.' : 'Now switch to this building.'}`);
      else if (extra > 0) u.v.say('ok', `They run on the connection that carries ${base} with an ordinary chiller of COP ${cop}. Their own cooling is counted.`, `${extra} more racks`);
      else u.v.say('idle', `${n} racks draw ${r(q.all)} MW in all. ${r(GRID - q.all)} MW of the connection is spare.`);
      u.go.label(kind === 'ordinary' ? 'Switch to this building' : 'Back to ordinary cooling'); u.load.set(n);
      u.a.at.x = B.x + (Math.min(q.it, GRID) * W) / (narrow ? 2.6 : 2); u.b.at.x = B.x + (Math.min(q.it + q.over / 2, 16) * W);
      u.a.text(`Computers ${r(q.it)} MW`); u.b.text(`${narrow ? 'The rest' : 'Cooling and building'} ${r(q.over)} MW`); u.c.visible = extra > 0 && !out; u.c.text(`${extra} more racks`);
      u.w.visible = kind === 'ordinary'; u.t.visible = out;
    }
    function hide() { building.isolate({ hide: kind === 'ordinary' ? [...KEEP, ...PLANT] : KEEP }); }
    function flip(to) { if (to === kind) return; kind = to; n = kind === 'ours' ? LOW : base; hide(); sound.play(kind === 'ours' ? 'whoosh' : 'clunk'); if (kind === 'ours') done('racks'); say(); if (calm) pose(); }

    this.hood = [
      { h: 'Follow the power', p: `With a basic chiller a site draws ${f(PUE.ordinary, 2)} units of power for every unit that reaches a server. By calculation this building draws ${f(PUE.ours, 3)}. Engineers call that number PUE. Neither figure counts losses in the power supply. Ten megawatts of servers with the basic chiller need a ${f(GRID, 1)} MW connection, and this page holds that connection fixed.` },
      { eq: `ordinary cooling\n  10 ÷ 3 + 0.27 = ${f(coolingOrdinary, 2)} MW\nthis building\n  9.62 ÷ 28 + 0.195 = ${f(coolingOurs, 2)} MW\nfreed\n  ${f(FREED, 2)} MW` },
      'The 3 and the 28 are how many units of heat each system moves for one unit of electricity. Engineers call that the COP. The 0.27 and 0.195 MW run the cooling plant’s own extras, such as pumps. The 9.62 MW is the server heat left after the piles and the roof have taken their share. Lights and the rest take another 0.20 MW in both cases.',
      { h: 'Why 3.06 MW does not buy 3.06 MW of servers', p: 'New racks make heat too, so some of the freed power has to cool them. How much depends on what grows with the load.' },
      { table: [['What grows', 'Rule', 'More servers'], [['Everything', '3.065 ÷ 1.074', `${f(plant.substation.extra_it_if_all_overhead_scales_MW, 2)} MW, ${LOW - RACKS} racks`], ['The water loop only', '3.065 ÷ (1 + 1/28)', `${f(plant.substation.extra_it_if_auxiliaries_are_fixed_MW, 2)} MW, ${HIGH - RACKS} racks`]]] },
      'An early version of the frame design counted the whole 3.06 MW as computing. This repository found the slip, worked out the two cases above, and the frame design took the correction in. The slider uses the first, more careful row.',
      { h: 'Against a better chiller', p: 'The connection stays the same. The better the ordinary chiller, the more racks it can carry too, and the smaller our lead.' },
      { table: [['Ordinary chiller', 'Its racks', 'Our lead'], [3, 4, 5, 6].map((c) => [`COP ${c}`, `${ordinaryRacks(c)}`, `${LOW - ordinaryRacks(c)} racks`])] },
      { h: 'Water', p: `Ordinary cooling towers evaporate about 1.8 litres for each unit (kWh) the servers use. At 10 MW, all year, that is ${f(ts.potable_water_saved_million_L_yr)} million litres. This building has no towers. The source charges the ordinary site for this water and for a COP of 3 together. In practice a COP of about 3 goes with chillers cooled by air, which use none.` },
      { h: 'What the racks run', p: 'Two more projects aim to get more answers out of each rack. Weft adapts a model while it runs, and its code is tested. SiliQuant stores a model’s weights in a few bits each, and is still research. Neither has a measured energy figure, so neither is counted here.' },
      { h: 'What is drawn', p: '120 racks of 83 kW is a choice made for this model. No rack is designed yet. Each plate in the bar is 0.1 MW. The cooling towers, and where the new racks stand, are drawn to show the idea.' },
    ];
    this.sure = [
      { h: 'How far this sits from what has been built', p: 'The ledger of results that this project keeps has one from a working site. Software cut the energy used to cool a Google data centre by up to 40%. Our figure is more than twice that, and it is only a calculation.' },
      ui.bars({ title: 'Less electricity for cooling', max: 100, rows: [{ id: 'g', name: 'Google, 2016, in use', value: 40, text: 'up to 40%', kind: 'other' }, { id: 'o', name: 'This building, claimed', value: led.funi_frame_cooling_electricity_cut_pct, text: `${f(led.funi_frame_cooling_electricity_cut_pct)}%`, kind: 'ours' }] }),
      { h: 'What we are assuming', list: ['The basic chiller, 1.38 in all, is the comparison case in the frame design. Some sites in use today do better, and against those fewer racks are gained.', 'The same warm-water servers with plain dry coolers (big radiators with fans) would also need far less than 3.6 MW for cooling. Nobody here has worked that case out, and it is the comparison to ask for.', 'Losses in the power supply, such as transformers and batteries, are not counted in either building.', 'The ground loop moves 28 units of heat for one of electricity, all year. That is a design value.', 'Zero water is a design choice, written in as zero. It was not worked out.', 'Everything grows and shrinks with the load on the slider. Really the 0.4 MW of pumps and lights stays on, so with fewer racks the share is worse than shown.'] },
      { h: 'Money', p: `The frame design puts the extra computing at ${f(ts.unlocked_annual_revenue_low_M_usd)} to ${f(ts.unlocked_annual_revenue_high_M_usd)} million US dollars a year. That rests on a value of 25 to 50 million for each megawatt, which has no source and which nobody has confirmed. Treat it as a placeholder.` },
      { h: 'What would prove us wrong', p: `A year of meter readings from one hall: power in at the substation, power out at the racks. If the first is more than 1.38 times the second, there is nothing to spare. Against a COP 6 chiller the figure to beat is ${f(draw(IT, 'ordinary', 'all', 6) / IT, 2)}.` },
    ];

    return {
      group: g,
      enter(here, el) {
        kind = 'ordinary'; cop = 3; base = n = shown = RACKS; out = false; narrow = innerWidth <= 1000; hide();
        const v = ui.verdict(), nums = ui.readouts({ it: ['Computers', 'MW'], over: ['Cooling and building', 'MW'], w: ['Water a year, with towers', 'million L'] });
        const go = ui.button('Switch to this building', () => flip(kind === 'ours' ? 'ordinary' : 'ours'), { kind: 'main' });
        const load = ui.slider({ label: 'Server load', min: 40, max: TOP, step: 1, value: n, format: (x) => `${x} racks, ${f(x * RACK_MW, 1)} MW`, onInput: (x) => { n = x; say(); if (calm) pose(); }, hint: 'Push it until the breaker trips.' });
        const good = ui.slider({ label: 'How good is the ordinary chiller?', min: 3, max: 6, step: 1, value: cop, format: (x) => `COP ${x}`, onInput: (x) => { cop = x; base = ordinaryRacks(x); if (kind === 'ordinary') n = base; say(); if (calm) pose(); }, hint: 'COP is the heat moved for each unit of electricity. Chillers cooled by air reach about 3 and use no water. With cooling towers 5 or 6 is usual.' });
        const tag = (t, at, o) => here.tag(t, V(...at), o);
        u = { v, nums, go, load, a: tag('', [B.x + 15, -0.6, B.z + 3.4], { prio: 5 }), b: tag('', [15, -0.6, B.z + 3.4], { prio: 6 }), c: tag('', [-13.4, building.DIM.level1 + 7.6, 15.2], { cls: 'tag ok', prio: 4 }), w: tag(narrow ? 'Cooling towers' : 'Towers evaporate water', [narrow ? 27 : 31.5, 9.6, -7], { prio: 3 }), t: tag('Breaker tripped', [-37, 5.6, -30], { cls: 'tag bad', prio: 7 }) };
        el.append(go, v, nums, load, good, ui.note('The long bar is the grid connection. Yellow plates run computers and grey plates run the cooling. You can click the bar to switch.'));
        here.onClick(bar, () => flip(kind === 'ours' ? 'ordinary' : 'ours'));
        say(); pose(); widen(world, here, 33);
      },
      tick(dt) {
        T += dt; pose(dt);
        if (!calm) { current.tick(dt); feeds.forEach((o) => o.tick(dt)); fans.forEach((q) => { q.rotation.y += dt * (out ? 0.4 : 7); }); }
        if (towers.visible) steam.forEach((s) => s.tick(calm ? 0 : dt));
        const p = `${out}`; if (p !== last) { last = p; if (calm) { current.tick(0); feeds.forEach((o) => o.tick(0)); } }
      },
      exit() { u = null; },
    };
  },
};
