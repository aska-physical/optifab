import FACTS from '../../data/facts.js';
import { MOVING } from '../models/gate.js';
import { widen } from './venturi.js';
import { shift, impedance, rib, wetFor, DRY, PITCHES_KHZ } from '../models/leak.js';

const X = 9, Y = 5.45, Z = 18.35, HOLE = 0.72; // column line, floor level, front face of the rib we look at
const LIMITS = FACTS.model.plant.fixed_names.length + MOVING.length;   // how many the gate reads
const ALARM = 10;                              // per cent, chosen for this page

export default {
  id: 'leak', zone: 'sense', el: ['N2'], prio: 5,
  pin: [20.6, 0.9, 16], name: 'Leak feeling', hook: 'Spring a leak and watch the floor notice',
  title: 'A floor that could feel a leak',
  lede: 'Some bathroom scales send a tiny current through your feet to guess how much water your body holds. This floor would do the same to its own ribs. A rib that a leak is wetting gives a different reading, before water drips on something that matters. Nothing is connected to it yet.',
  view: { pos: [12.9, 5.75, 25.6], target: [10.12, 5.12, 18.35], fov: 18 },
  isolate: { hide: ['roof', 'floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'columns0', 'collars', 'columns1', 'control', 'wallFront', 'trees', 'people', 'truck', 'ducts0', 'pipes0', 'power0'] },
  value: [
    { big: '46%', label: 'change in the reading when the rib is soaked', was: 'Loading racks on it: 0.0000%' },
    { big: '7', label: 'pitches in each sweep, from 5 to 600 kHz', was: 'One pitch alone cannot tell the causes apart' },
  ],
  site: [
    { h: 'What you would install', p: 'Four small metal pads pressed on the side of a rib, wherever a coolant pipe passes through it. Pipes hung clear of the ribs, like the big mains, still need a drip tray or a leak cable. Thin leads run to a reader box on the column. There is nothing to drill into the concrete.' },
    { h: 'What is different on the job', p: 'The pads need clean, dry concrete, and somebody has to take a first reading before the racks go in. Keep it with the handover file. Every later reading is compared with that one.' },
    { h: 'Why it matters to the owner', p: 'Liquid cooling puts water pipes above live equipment. A drip tray tells you once there is water in the tray. The rib is meant to tell you while the concrete is still soaking it up.' },
  ],
  hood: [
    { h: 'What the reader measures', p: 'It sends a small alternating current through the outer pads and measures the voltage between the inner pads. It does this at seven pitches: 5, 12, 28, 50, 110, 250 and 600 kHz. The answer has two parts: how much the rib resists the current, and how much it holds back and returns, a bit like a sponge. The second part is called reactance.' },
    { eq: 'Z = R∞ + (R0 − R∞)\n         ÷ (1 + (j 2π f τ)^α)' },
    'Z is the impedance and f the pitch, and j marks the part held back. R0 is the resistance at very low pitch, R∞ at very high pitch. τ is how long the charge takes to settle and α how spread out that time is. This is the Cole model, the same one used to measure water in the human body.',
    { table: [['', 'Dry rib', 'Soaked rib'], [['R0 (ohm)', '640', '390'], ['R∞ (ohm)', '18', '17.8'], ['τ (millionths of a second)', '2.2', '5.4'], ['α', '0.76', '0.71'], ['Reactance at 50 kHz (ohm)', '−205.4', '−110.6']]] },
    { h: 'Why racks do not set it off', p: 'In this model, squeezing or stretching the rib adds the same small resistance, about 0.14 ohm, at every pitch. The difference R0 − R∞ and the settling time stay as they were, and those are what set the reactance. So the load drops out of the reading.' },
    { h: 'Why seven pitches', p: 'One pitch gives two numbers and there are four unknowns. Seven pitches pin all four down. They also show up a loose pad or a bad cable, which bends the curve in a way that water does not.' },
    { h: 'What is drawn', p: 'The dry and the soaked rib are the two published cases. The slider runs in a straight line between them. The speed of the soaking, the shape of the damp patch, the moment it starts to drip and the 10% alarm line are choices made for this page.' },
  ],
  sure: [
    { h: 'Nothing listens to it yet', p: `No part of the control system reads this signal today. The [gate](#gate) checks ${LIMITS} limits and a leak is not one of them. Connecting the two is work still to do.` },
    { h: 'What we are assuming', list: ['The two sets of rib values are inputs to the model. Nobody has measured a rib like this one, wet or dry.', 'The rib also holds carbon and steel strips, which carry current far better than damp concrete. They could short the current between the pads and hide the leak. Nobody has tested that.', 'Water soaks into the rib before it drips on the cables. That is our picture and nothing here computes it. A joint that bursts, or sprays clear of the rib, would wet the cables first.', 'Load adds the same small resistance at every pitch. That is written into the model, so the 0.0000% follows from it. It is not a test result.', 'Young concrete dries for months and moves with temperature. Both would shift the reading, and neither is in the model.'] },
    { h: 'What would prove us wrong', p: 'Two ribs on a bench, with the carbon and steel strips in them. Load one, wet the other, and sweep both. If the wet one hardly moves the reading, the strips are hiding the leak. If the loaded one moves it by more than a few per cent, the floor would raise false alarms.' },
  ],
  sources: [['aska-physical/funi-floors', 'results/certificate.json', 'the 46.16% shift and the 0% from racks'], ['aska-physical/funi-floors', 'verify.py', 'rib values, dry, loaded and soaked'], ['aska-physical/impedence-analyzers', 'verify.py', 'the seven pitches and the Cole model']],

  setup({ kit, ui, sound, facts, done, building, calm, world }) {
    const { THREE, V, C, own, mat, box, cyl, group, many, pipe, slabShape, flow, clamp, damp, sign } = kit;
    const cert = facts.floors.embodied_carbon_and_eis_leak_twin;
    const g = group();
    // The two columns that carry this slice. The rest are hidden with the floor they hold up.
    const colH = building.DIM.storey - building.DIM.floorDepth, two = (w, h, m, y) => many(new THREE.BoxGeometry(w, h, w), m, 2, (i, d) => d.position.set(X + i * 9, y, 18));
    g.add(two(0.5, colH, 'concrete', colH / 2), two(0.74, 0.16, 'memory', colH - 0.12), two(0.66, 0.34, 'carbon', colH - 0.42));
    // ------------------------------------------------- a slice of the arch floor, cut along the column line
    const low = (u) => -0.38 + 0.265 * (1 - (2 * u - 1) ** 2), under = (x) => (x < 0.25 ? -0.38 : low((x - 0.25) / 8.5));
    const oct = (cx, r) => Array.from({ length: 8 }, (_, i) => { const a = Math.PI / 8 + (i * Math.PI) / 4; return [cx + r * Math.cos(a), -0.2 + r * Math.sin(a)]; });
    const outline = [[0, -0.05], [0, -0.38]]; for (let i = 0; i <= 40; i++) outline.push([0.25 + (i / 40) * 8.5, low(i / 40)]); outline.push([9, -0.38], [9, -0.05]);
    const ribGeo = slabShape(outline, 0.075, 'concrete', [oct(HOLE, 0.085), oct(9 - HOLE, 0.085)]).geometry;
    g.add(many(ribGeo, 'concrete', 4, (i, d) => d.position.set(X, Y, Z - 0.075 - i)));
    const collarRing = many(slabShape(oct(0, 0.105).map(([x, y]) => [x, y + 0.2]), 0.02, 'steel', [oct(0, 0.085).map(([x, y]) => [x, y + 0.2])]).geometry, 'steel', 4, (i, d) => d.position.set(X + HOLE, Y - 0.2, Z - i - 0.012)); g.add(collarRing);
    g.add(box(9.2, 0.055, 3.75, 'slab', X + 4.4, Y - 0.055, Z - 1.875), box(9.2, 0.02, 3.75, own(0xc9d3d6, { roughness: 0.6 }), X + 4.4, Y, Z - 1.875));
    g.add(many(new THREE.BoxGeometry(9, 0.022, 0.05), 'carbon', 4, (i, d) => d.position.set(X + 4.5, Y - 0.391, Z - 0.0375 - i)), many(new THREE.BoxGeometry(9, 0.012, 0.09), 'memory', 4, (i, d) => d.position.set(X + 4.5, Y - 0.408, Z - 0.0375 - i)));
    // ------------------------------------------------------------ coolant pipe with the flange that fails
    const px = X + HOLE, py = Y - 0.2, fz = Z + 0.13;
    g.add(pipe([[px, py, Z - 3.6], [px, py, Z + 0.28], [px, py, Z + 0.5], [px, 0.12, Z + 0.5]], 0.052, 'cold', 18));
    for (const k of [-0.014, 0.014]) { const f = cyl(0.098, 0.022, 'galv', px, py, fz + k, 0.098, 28); f.rotation.x = Math.PI / 2; f.position.y = py; g.add(f); }
    g.add(many(new THREE.CylinderGeometry(0.009, 0.009, 0.085, 6).rotateX(Math.PI / 2), 'steel', 8, (i, d) => { const a = (i / 8) * Math.PI * 2 + 0.2; d.position.set(px + Math.cos(a) * 0.077, py + Math.sin(a) * 0.077, fz); }));
    const valve = group(cyl(0.012, 0.09, 'steel', 0, 0, 0, 0.012, 8), new THREE.Mesh(new THREE.TorusGeometry(0.06, 0.009, 8, 24).rotateX(Math.PI / 2), mat('hot'))); valve.children[1].position.y = 0.09; valve.rotation.x = Math.PI / 2; valve.position.set(px, py - 0.42, Z + 0.55); g.add(valve, cyl(0.07, 0.12, 'galv', px, py - 0.48, Z + 0.5, 0.07, 18));
    // ------------------------------------------------------------------- the power tray underneath
    const ty = Y - 0.98, tz = Z + 0.12, tl = 6.5;
    g.add(box(tl, 0.014, 0.34, 'galv', X + 0.42 + tl / 2, ty, tz), box(tl, 0.07, 0.012, 'galv', X + 0.42 + tl / 2, ty, tz + 0.17), box(tl, 0.07, 0.012, 'galv', X + 0.42 + tl / 2, ty, tz - 0.17), box(0.05, 0.04, 0.62, 'steel', X + 0.47, ty - 0.04, tz - 0.14), box(0.27, 0.12, 0.05, 'steel', X + 0.36, ty - 0.12, tz - 0.42), box(0.04, 0.32, 0.04, 'steel', X + 0.47, ty - 0.34, tz - 0.4));
    [['carbon', -0.11], ['hot', -0.05], ['carbon', 0.01], ['hivis', 0.07], ['carbon', 0.125]].forEach(([c, dz], i) => { const o = cyl(0.025, tl - 0.1, c, 0, 0, 0, 0.025, 10); o.rotation.z = Math.PI / 2; o.position.set(X + 0.47 + tl / 2, ty + 0.04 + (i % 2) * 0.006, tz + dz); g.add(o); });
    // --------------------------------------------- pads, leads and the reader; the current drawn as moving beads
    const pads = [0.36, 0.52, 0.94, 1.12], padY = Y - 0.215;
    pads.forEach((x, i) => g.add(box(0.045, 0.1, 0.012, 'memory', X + x, padY - 0.05, Z + 0.004), pipe(new THREE.CatmullRomCurve3([V(X + x, padY - 0.04, Z + 0.014), V(X + x - 0.02, padY - 0.13 - i * 0.012, Z + 0.03), V(X + 0.12, Y - 0.43 - i * 0.012, Z + 0.06), V(X + 0.06 - i * 0.02, Y - 0.55, Z + 0.07), V(X + 0.06 - i * 0.02, Y - 0.66, Z + 0.05)]), 0.006, i % 2 ? 'hot' : 'carbon', 6)));
    const screens = [['DRY', '#0d2a3a', '#8ff5c0'], ['LEAK', '#c2201f', '#ffffff']].map(([t, bg, ink]) => { const s = sign(t, { w: 0.36, h: 0.2, bg, ink, size: 0.62 }); s.material.emissive.set(0xffffff); s.material.emissiveMap = s.material.map; s.material.emissiveIntensity = 0.55; s.position.set(X, Y - 0.8, Z + 0.083); return s; });
    g.add(box(0.44, 0.3, 0.09, 'white', X, Y - 0.95, Z + 0.035), ...screens, box(0.5, 0.035, 0.11, 'steel', X, Y - 0.985, Z + 0.035));
    const purple = 0x7a5be0, arcs = [0.045, -0.13].map((h, k) => flow(new THREE.CatmullRomCurve3([V(X + pads[0], padY, Z + 0.012), V(X + 0.58, padY + h, Z + 0.012), V(X + 0.86, padY + h, Z + 0.012), V(X + pads[3], padY, Z + 0.012)]), { color: purple, size: 0.0095, gap: 0.048, speed: 0.16, stretch: 1.5 })); g.add(...arcs);
    // ----------------------------------------------------------------------------------- the damp patch
    const PW = 3.2, PH = 0.36, cw = 640, ch = 72, cv = document.createElement('canvas'); cv.width = cw; cv.height = ch;
    const cx = cv.getContext('2d'), img = cx.createImageData(cw, ch), far = new Float32Array(cw * ch);
    for (let j = 0; j < ch; j++) for (let i = 0; i < cw; i++) {
      const x = (i / cw) * PW, y = -0.04 - (j / ch) * PH, dx = x - HOLE, dy = y + 0.2;
      const n = 0.05 * Math.sin(x * 17) * Math.sin(y * 31 + 1) + 0.035 * Math.sin(x * 41 + y * 23) + 0.02 * Math.sin(x * 87 - y * 61);
      const dry = y > -0.052 || y < under(x) + 0.004 || Math.hypot(dx, dy) < 0.088;
      far[j * cw + i] = dry ? 99 : Math.max(0, Math.hypot(dx * 0.62, dy * (dy > 0 ? 1.7 : 0.8)) - 0.07) + n;
    }
    const tex = new THREE.CanvasTexture(cv); tex.colorSpace = THREE.SRGBColorSpace;
    const damp_ = new THREE.Mesh(new THREE.PlaneGeometry(PW, PH), new THREE.MeshStandardMaterial({ map: tex, transparent: true, roughness: 0.28, depthWrite: false })); damp_.position.set(X + PW / 2, Y - 0.04 - PH / 2, Z + 0.003); damp_.receiveShadow = true; g.add(damp_);
    let painted = -1;
    function soak(w) {
      if (Math.abs(w - painted) < 0.004) return; painted = w;
      const r = w * 0.72, p = img.data;
      for (let k = 0; k < far.length; k++) { const a = w < 0.004 ? 0 : clamp((r - far[k]) / 0.07), edge = clamp(1 - Math.abs(r - far[k] - 0.03) / 0.035); p[k * 4] = 50 - edge * 16; p[k * 4 + 1] = 74 - edge * 18; p[k * 4 + 2] = 92 - edge * 16; p[k * 4 + 3] = a * (165 + edge * 45); }
      cx.putImageData(img, 0, 0); tex.needsUpdate = true;
    }
    // ----------------------------------------------------------------------------------- drops and sparks
    const ND = 46, water = own(0x3aa3ea, { roughness: 0.1, opacity: 0.9 }), drops = new THREE.InstancedMesh(new THREE.SphereGeometry(0.015, 8, 6), water, ND), d = new THREE.Object3D(); drops.frustumCulled = false; g.add(drops);
    const D = Array.from({ length: ND }, (_, i) => { const spray = i < 26, a = i * 2.4; return { p: (i * 0.618) % 1, spray, x: spray ? px : X + [0.44, 0.6, 0.74, 0.88, 1.05][i % 5], y: spray ? py - 0.03 : Y + under([0.44, 0.6, 0.74, 0.88, 1.05][i % 5]) - 0.04, z: spray ? fz : Z - 0.03, vx: spray ? Math.cos(a) * 0.5 : 0, vy: spray ? 0.25 + 0.35 * Math.sin(a) : 0, vz: spray ? 0.06 * Math.sin(a * 1.7) : 0 }; });
    const spot = box(0.34, 0.34, 0.3, own(0xffffff, { opacity: 0 }), px, py - 0.17, fz); g.add(spot); // easier to hit than the pipe joint
    const pool = cyl(1, 0.006, own(0x4fb4f0, { roughness: 0.05, opacity: 0.75 }), px + 0.42, ty + 0.072, tz, 1, 36); g.add(pool);
    const spark = many(new THREE.BoxGeometry(0.01, 0.3, 0.01), own('hivis', { basic: true }), 9, (i, q) => { q.position.set(px + 0.05, ty + 0.09, tz + 0.02); q.rotation.set(i * 1.1, 0, i * 0.7); }); spark.castShadow = false; g.add(spark);
    // -------------------------------------------------------------------------------- racks to put on top
    const racks = [0.95, 2.18].map((x) => { const r = group(new THREE.Mesh(new THREE.BoxGeometry(1.15, 2.2, 1.1), [building.rackMats.side, building.rackMats.side, building.rackMats.side, building.rackMats.side, building.rackMats.face, building.rackMats.side])); r.children[0].position.y = 1.2; r.children[0].castShadow = r.children[0].receiveShadow = true;
      r.add(box(1.19, 0.05, 1.14, 'steel', 0, 0.075), many(new THREE.CylinderGeometry(0.035, 0.045, 0.08, 12), 'galv', 4, (i, q) => q.position.set((i % 2 ? 1 : -1) * 0.48, 0.04, (i < 2 ? 1 : -1) * 0.45)), box(0.025, 0.7, 0.03, 'galv', 0.5, 0.75, 0.57)); r.position.set(X + x, Y + 0.02, Z - 0.65); g.add(r); return r; });

    let wet = 0, goal = 0, auto = false, on = false, h = [3, 3], T = 0, u = null, state = '', shown = -1;
    const lines = (w) => { const f = (o) => Array.from({ length: 49 }, (_, i) => { const x = Math.log10(5) + (i / 48) * Math.log10(120); return [x, -impedance(10 ** x, o).im]; }); const dry = { name: 'Dry', kind: 'other', pts: f(DRY), labelAt: 0.7 }; return w < 0.01 ? [{ ...dry, label: true }] : [dry, { name: 'Now', kind: 'cold', pts: f(rib(w, on)), labelAt: 0.3 }]; };
    const chart = ui.chart({ title: 'What the reader hears at each pitch, in ohm', height: 180, x: { min: Math.log10(5), max: Math.log10(600), ticks: PITCHES_KHZ.filter((f) => f !== 12 && f !== 28 && f !== 250).map(Math.log10), label: 'Pitch of the current (kHz)', unit: 'kHz', fmt: (v) => ui.fmt(10 ** v) }, y: { min: 0, max: 220, ticks: [0, 100, 200], unit: 'ohm', fmt: (v) => ui.fmt(v) }, alt: 'Reactance of the rib at each pitch, dry and now' });
    function say(force) {
      const s = shift(wet, on), felt = Math.abs(s) >= ALARM, drip = wet > 0.72;
      const k = felt ? (drip ? 'drip' : 'felt') : wet > 0.01 ? 'little' : on ? 'load' : 'dry';
      if (k !== state) { if (felt && u && goal > 0) { sound.play(k === 'felt' ? 'alarm' : 'no'); done('leak'); } state = k; screens.forEach((s, i) => (s.visible = felt === !!i)); force = true; }
      if (!u) return;
      const pct = `${s < -0.05 ? '−' : ''}${ui.fmt(Math.abs(s), 1)}`;
      u.nums.set({ s: pct, l: on ? ui.fmt(Math.abs(shift(0, true)), 4) : '–' });
      if (Math.abs(wet - shown) > 0.012 || force) { shown = wet; chart.data(lines(wet)).at(Math.log10(50)); u.slider.set(Math.round(wet * 100)); }
      if (k === 'dry') u.v.say('idle', 'The rib is dry and the reading is steady.');
      if (k === 'load') u.v.say('ok', 'Two racks are standing on it and the reading has not moved. No false alarm.', 'Still dry');
      if (k === 'little') u.v.say('warn', `The rib is getting damp. The reading has moved ${ui.fmt(Math.abs(s), 1)}%, which is under our 10% alarm line, so the floor says nothing yet.`, 'Too early to say');
      if (k === 'felt') u.v.say('ok', `The reading has dropped ${ui.fmt(Math.abs(s), 0)}%. In the model that is enough to raise an alarm, and nothing below is wet yet. No alarm is connected today.`, 'The reading shows it');
      if (k === 'drip') u.v.say('ok', `In the model the reading passed our alarm line at ${ui.fmt(wetFor(ALARM) * 100, 0)}% wet, before this water reached the power cables. No alarm is connected today.`, 'The reading showed it');
      u.floor.text(felt ? 'Rib: leak here' : wet > 0.01 ? 'Rib: a little damp' : on ? 'Rib: loaded and dry' : 'Rib: dry'); u.floor.el.className = `tag ${felt ? 'cold' : 'ok'}`;
      u.tray.text(drip ? 'Dripping on the power cables' : wet > 0.01 ? 'Down here, nobody knows' : 'Power cables'); u.tray.el.className = `tag ${drip ? 'bad' : ''}`;
      u.go.label(goal > 0 ? 'Mend the leak' : 'Spring a leak'); u.put.label(on ? 'Take the racks off' : 'Put racks on top');
    }
    function leak() { goal = goal > 0 ? 0 : 1; auto = true; sound.play(goal ? 'crack' : 'clunk'); if (calm) { wet = goal; soak(wet); } say(true); }
    function load() { on = !on; sound.play(on ? 'whoosh' : 'clunk'); if (calm) h = on ? [0, 0] : [3, 3]; say(true); }
    function pose() {
      const flowing = goal > 0 || wet > 0.35 ? 1 : 0;
      D.forEach((q, i) => {
        const t = calm ? q.p * 0.44 : ((T * 1.1 + q.p) % 1) * 0.46, live = q.spray ? goal > 0 || (!auto && wet > 0.02) : wet > 0.55 && i / ND < 0.4 + wet * 0.65;
        const y = q.y + q.vy * t - 4.9 * t * t, hit = y < ty + 0.07; d.position.set(q.x + q.vx * t, y, q.z + q.vz * t); d.scale.setScalar(live && flowing && !hit && !(q.spray && wet < 0.72 && y < py - 0.27) ? 1 : 0.0001); d.scale.y *= 1.5; d.updateMatrix(); drops.setMatrixAt(i, d.matrix);
      });
      drops.instanceMatrix.needsUpdate = true;
      const pw = clamp((wet - 0.68) / 0.32); pool.visible = pw > 0.01; pool.scale.set(0.1 + pw * 0.58, 1, 0.05 + pw * 0.11);
      spark.visible = pw > 0.35 && (calm || Math.sin(T * 23) + Math.sin(T * 37) > 0.9);
      racks.forEach((r, i) => { r.visible = h[i] < 2.95; r.position.y = Y + 0.02 + h[i]; });
    }
    return {
      group: g,
      enter(here, el) {
        wet = goal = 0; auto = on = false; h = [3, 3]; state = ''; shown = -1; painted = -1; soak(0);
        const go = ui.button('Spring a leak', leak, { kind: 'main' }), put = ui.button('Put racks on top', load), v = ui.verdict();
        const nums = ui.readouts({ s: ['Change at 50 kHz', '%'], l: ['Of that, from racks', '%'] });
        const slider = ui.slider({ label: 'How wet the rib is', min: 0, max: 100, value: 0, unit: '%', ends: ['Dry', 'Soaked'], onInput: (x) => { auto = false; goal = x > 0 ? 1 : 0; wet = x / 100; soak(wet); pose(); say(); } });
        u = { go, put, v, nums, slider, floor: here.tag('', V(X + 1.5, Y - 0.02, Z + 0.02), { prio: 3 }), tray: here.tag('', V(X + 1.55, ty + 0.1, tz + 0.17), { prio: 2 }) };
        here.tag('Pads and current', V(X + 0.28, Y - 0.12, Z + 0.02), { prio: 1 });
        el.append(ui.row(go, put), v, nums, slider, chart, ui.note('Click the pipe joint to break it, and again to mend it. The alarm sounds at a 10% change. When the drip starts is our guess. The water moves at about half speed, and the purple beads stand for the current.'));
        here.onClick(spot, leak); here.onClick(valve, leak);
        racks.forEach((r) => here.onClick(r, load));
        say(true); pose(); widen(world, here, 1.5);
      },
      tick(dt) {
        T += dt; arcs.forEach((a) => { a.speed = 0.16 + Math.abs(shift(wet, on)) * 0.004; a.tick(calm ? 0 : dt); });
        if (auto && wet !== goal) { wet = goal ? Math.min(1, wet + dt * 0.13) : Math.max(0, wet - dt * 0.6); soak(wet); say(wet === goal); if (wet === goal) auto = goal > 0; }
        h = h.map((y, i) => { if (calm) return on ? 0 : 3; const to = on ? 0 : 3, n = on ? Math.max(0, y - dt * (i ? 3 : 4.2)) : Math.min(to, y + dt * 5); if (on && y > 0 && n === 0) sound.play('thud'); return n; });
        pose();
      },
      exit() { u = null; },
    };
  },
};
