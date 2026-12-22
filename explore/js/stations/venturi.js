import { collar, wakeSpeed, CUT_IN, FLUTTER_HZ, NEWER, BETA } from '../models/venturi.js';

const AT = [-4.6, 1.4, 23.1], LV = 0.8; // centre of the duct, and the travel of the fan lever

/**
 * On a phone the panel covers half the screen, so step back until `half` metres show on each side of the subject.
 * Does nothing when the view is already wide enough.
 */
export function widen(world, here, half) {
  if (innerWidth > 760) return;
  here.later(() => {
    const { camera, controls } = world, off = camera.position.clone().sub(controls.target);
    const seen = off.length() * Math.tan((camera.fov * Math.PI) / 360) * (innerWidth / innerHeight), k = half / seen; let t = 0;
    if (k < 1.03) return;
    const step = (dt) => { if (t >= 1) return; t = world.calm ? 1 : Math.min(1, t + dt / 0.7); camera.position.copy(controls.target).addScaledVector(off, 1 + (k - 1) * t * t * (3 - 2 * t)); };
    if (world.calm) step(1); else here.every(step);
  }, world.calm ? 0 : 1.8);
}

export default {
  id: 'venturi', zone: 'sense', el: ['N1'], prio: 6,
  pin: [15, 9.4, 3.4], ride: 'floor1', name: 'Breathing sensor', hook: 'Start the fan and wake a sensor that has no battery',
  title: 'A sensor that runs on the breeze it measures',
  lede: 'Hold your thumb over part of a hose and the water speeds up. A narrow throat in the air duct does the same to a gentle breeze. Six thin carbon reeds flutter in it like grass, and that makes enough electricity for a small radio sensor. Nobody has to change a battery.',
  view: { pos: [-2.9, 3.6, 32.0], target: [-4.78, 1.32, 23.1], fov: 24 },
  isolate: { hide: ['wallFront', 'trees', 'people', 'truck'] },
  value: [
    { big: '1.8 m/s', label: 'of air in the duct is enough to run it', was: 'The same reeds in a plain duct stay still' },
    { big: '0', label: 'batteries and no wires back to a panel', was: 'Battery sensors need a visit when they run down' },
  ],
  site: [
    { h: 'What you would install', p: 'A short collar in a 200 mm branch duct. It goes in like any other duct fitting: two joints, sealed. The narrow throat, the reeds and the coils are already inside it.' },
    { h: 'What is different on the job', p: 'No cable to pull and no battery to fit. The collar has a right way round. The short, steep cone faces the fan and the long, gentle cone faces the room. Label it.' },
    { h: 'Why it matters to the owner', p: 'Sensors that nobody has to visit can go in places that are hard to reach. They tell the building how much air each part of the hall is getting.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['The size of the swing comes from one number in the model that no bench test has set. Power at low airflow depends on it most.', 'The air in the duct is smooth and steady. Real air behind a bend is not.', 'All six reeds do equal work, and dust does not slow them.'] },
    { h: 'What would prove us wrong', p: 'One collar, one fan and one power meter. If the reeds are still at 1.8 m/s, or make less than 0.080 mW there, the sensor goes to sleep just when the building is quiet.' },
  ],
  sources: [['aska-physical/venturi-collars', 'results/certificate.json', 'the airflow sweep'], ['aska-physical/venturi-collars', 'verify.py', 'throat, reed and coil formulas'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 5, sensor power at low airflow']],

  setup({ kit, ui, sound, facts, done, calm, world }) {
    const { THREE, V, C, own, mat, box, cyl, ball, group, many, pipe, clamp, lerp, damp, smooth } = kit;
    const S = facts.venturi, sweep = S.hybrid_cfrp_pcb_coil_sweep;
    const NEED = { small: sweep.find((r) => r.U_duct_m_s === 4).P_total_harvested_mW / S.telemetry_power_margin_at_4ms_x, large: facts.campus.margins.sensor_with_larger_node.larger_node_mW };
    const quiet = sweep[0].P_total_harvested_mW, newer = facts.since.find((q) => q.id === 'venturi_power').since;

    // The exhibit is drawn five times larger than the real 200 mm duct, lying along x with the air going left to right.
    const g = group(); g.position.set(...AT);
    const R = 0.5, Rt = R * Math.sqrt(BETA), X = [-0.78, -0.36, 0.36, 0.36 + (R - Rt) / Math.tan((S.duct_geometry.diffuser_half_angle_deg * Math.PI) / 180)];
    const wall = (x) => (x < X[0] || x > X[3] ? R : x < X[1] ? lerp(R, Rt, smooth((x - X[0]) / (X[1] - X[0]))) : x < X[2] ? Rt : lerp(Rt, R, (x - X[2]) / (X[3] - X[2])));
    const OPEN = [-1.12, 0.86]; // the cut-away window, as angles about the duct, 0 facing the visitor
    const from = OPEN[1], sweepA = Math.PI * 2 - (OPEN[1] - OPEN[0]);
    const lathe = (pts, m, a = from, l = sweepA, seg = 64) => { const o = new THREE.Mesh(new THREE.LatheGeometry(pts.map(([x, r]) => new THREE.Vector2(r, x)), seg, a, l).rotateZ(-Math.PI / 2), m); o.castShadow = o.receiveShadow = true; return o; };
    const steel = own('galv', { roughness: 0.42, metalness: 0.25, side: THREE.DoubleSide }), insert = own('white', { roughness: 0.55, side: THREE.DoubleSide }), cut = own('basalt', { side: THREE.DoubleSide });
    // Outer duct: folded steel with standing seams and a bolted flange at each joint
    const skin = [];
    for (let x = -1.75; x < 1.7; x += 0.44) skin.push([x, 0.515], [x + 0.2, 0.515], [x + 0.206, 0.538], [x + 0.226, 0.538], [x + 0.232, 0.515]);
    skin.push([1.75, 0.515]);
    g.add(lathe([...skin, ...skin.slice().reverse().map(([x]) => [x, 0.503]), skin[0]], steel));
    for (const x of [-1.0, 1.4]) {
      g.add(lathe([[x - 0.045, 0.51], [x - 0.045, 0.6], [x - 0.008, 0.6], [x - 0.008, 0.51]], steel), lathe([[x + 0.008, 0.51], [x + 0.008, 0.6], [x + 0.045, 0.6], [x + 0.045, 0.51]], steel), lathe([[x - 0.008, 0.51], [x - 0.008, 0.592], [x + 0.008, 0.592], [x + 0.008, 0.51]], mat('carbon')));
      g.add(many(new THREE.CylinderGeometry(0.016, 0.016, 0.15, 6).rotateZ(Math.PI / 2), 'steel', 12, (i, d) => { const a = from + 0.12 + (i / 11) * (sweepA - 0.24); d.position.set(x, -Math.sin(a) * 0.565, Math.cos(a) * 0.565); }));
    }
    // The throat: a solid ring with a narrow middle, cut open so you can see the shape
    const throat = group(), inner = [];
    for (let i = 0; i <= 40; i++) { const x = lerp(X[0], X[3], i / 40); inner.push([x, wall(x) - 0.004]); }
    throat.add(lathe([...inner, [X[3], 0.5], [X[0], 0.5], inner[0]], insert));
    for (const a of [from, from + sweepA]) {
      const sh = new THREE.Shape([...inner.map(([x, r]) => new THREE.Vector2(x, r)), new THREE.Vector2(X[3], 0.5), new THREE.Vector2(X[0], 0.5)]);
      const cap = new THREE.Mesh(new THREE.ShapeGeometry(sh), cut); cap.rotation.x = Math.PI / 2 + a; cap.receiveShadow = true; throat.add(cap);
    }
    g.add(throat);
    // Six reeds on a carbon ring, each with a magnet at the tip that passes a printed coil on the wall
    const reeds = [], RL = 0.35, tipX = -0.17 + RL, reedMat = own(C.carbon, { roughness: 0.35, side: THREE.DoubleSide }), ring = group(); g.add(ring);
    ring.add(new THREE.Mesh(new THREE.TorusGeometry(Rt - 0.022, 0.016, 10, 60).rotateY(Math.PI / 2), mat('carbon'))); ring.children[0].position.x = -0.19;
    const board = own(0x2f7d5a, { roughness: 0.5 });
    for (let i = 0; i < 6; i++) {
      const a = 0.3 + (i * Math.PI) / 3, arm = group(), geo = new THREE.BoxGeometry(RL, 0.007, 0.15, 14, 1, 1); geo.translate(RL / 2, 0, 0);
      const blade = new THREE.Mesh(geo, reedMat); blade.position.set(-0.19, Rt - 0.05, 0); blade.castShadow = true;
      const magnet = cyl(0.026, 0.03, 'steel', 0, 0, 0, 0.026, 14); magnet.castShadow = false;
      arm.add(blade, magnet, box(0.05, 0.02, 0.16, 'steel', -0.19, Rt - 0.055, 0));
      const cos = Math.cos(a), facing = ((((-a + Math.PI / 2) % (Math.PI * 2)) + Math.PI * 2) % (Math.PI * 2)); // where this reed sits on the lathe
      const onWall = facing > from && facing < from + sweepA; // two of the six look out of the window
      if (onWall) arm.add(box(0.17, 0.012, 0.17, board, tipX - 0.02, Rt - 0.013, 0), ...[0.03, 0.05, 0.07].map((r) => { const t = new THREE.Mesh(new THREE.TorusGeometry(r, 0.005, 6, 26).rotateX(Math.PI / 2), mat('memory', { metalness: 0.3, roughness: 0.4 })); t.position.set(tipX - 0.02, Rt - 0.016, 0); return t; }));
      arm.rotation.x = a - Math.PI / 2 + Math.PI / 2; ring.add(arm); reeds.push({ geo, magnet, base: geo.attributes.position.array.slice(), ph: i * 1.3, cos });
    }
    // Air: slim streaks that thin out and speed up through the throat
    const N = 150, air = new THREE.InstancedMesh(new THREE.CapsuleGeometry(0.011, 0.06, 3, 6).rotateZ(Math.PI / 2), own('cold', { basic: true, opacity: 0.75 }), N), d = new THREE.Object3D();
    air.frustumCulled = false; g.add(air);
    const bits = Array.from({ length: N }, (_, i) => ({ x: lerp(-1.75, 1.95, (i + 0.5) / N), a: i * 2.4, r: 0.8 * Math.sqrt((i * 0.7549) % 1) }));
    // Fan, its lever, the stand and the sensor
    const rotor = group(cyl(0.09, 0.14, 'steel', 0, -0.07), many(new THREE.BoxGeometry(0.36, 0.012, 0.17), 'steel', 7, (i, q) => { const a = (i / 7) * Math.PI * 2; q.position.set(Math.cos(a) * 0.27, 0, Math.sin(a) * 0.27); q.rotation.set(0, -a, 0); q.rotateX(0.6); }));
    rotor.rotation.z = -Math.PI / 2; rotor.position.x = -1.88; g.add(rotor);
    const cowl = new THREE.Mesh(new THREE.CylinderGeometry(0.53, 0.56, 0.36, 48, 1, true).rotateZ(Math.PI / 2), own('steel', { side: THREE.DoubleSide, roughness: 0.5 })); cowl.position.x = -1.92; cowl.castShadow = true;
    g.add(cowl, many(new THREE.TorusGeometry(1, 0.007, 6, 48).rotateY(Math.PI / 2), 'galv', 4, (i, q) => { q.position.x = -2.11; q.scale.setScalar(0.13 + i * 0.14); }), many(new THREE.BoxGeometry(0.012, 1.1, 0.012), 'galv', 4, (i, q) => { q.position.x = -2.11; q.rotation.x = (i * Math.PI) / 4; }));
    for (const x of [-1.4, 1.35]) g.add(box(0.1, 0.66, 0.1, 'steel', x, -1.22, -0.38), box(0.1, 0.66, 0.1, 'steel', x, -1.22, 0.38), box(0.12, 0.08, 0.96, 'steel', x, -0.6, 0), box(0.2, 0.04, 1.1, 'steel', x, -1.27, 0));
    g.add(box(4.6, 0.12, 2.5, 'concreteDark', -0.2, -1.39, 0.4), box(2.75, 0.06, 0.06, 'steel', -0.02, -1.1, -0.38));
    const lever = group(box(0.15, LV + 0.24, 0.1, 'white'), box(0.03, LV + 0.04, 0.02, 'carbon', 0, 0.1, 0.05), many(new THREE.BoxGeometry(0.06, 0.012, 0.012), 'carbon', 7, (i, q) => q.position.set(-0.045, 0.12 + (i * LV) / 6, 0.055)), box(0.34, 0.05, 0.3, 'steel', 0, -0.05, 0)); lever.position.set(-2.05, -1.22, 1.0);
    const knob = group(box(0.3, 0.09, 0.12, 'hot', 0, -0.045, 0), ball(0.07, 'hot', 0.17, 0, 0)); knob.position.z = 0.12; lever.add(knob); g.add(lever);
    const lamp = own(0x3a444b, { roughness: 0.3 }), hub = group(box(0.42, 0.17, 0.26, 'white'), box(0.44, 0.03, 0.28, 'carbon', 0, 0.06), ball(0.055, lamp, -0.1, 0.19, 0.03), cyl(0.012, 0.4, 'carbon', 0.15, 0.17, 0, 0.007, 8), box(0.5, 0.04, 0.1, 'steel', 0, -0.03)); hub.position.set(0.1, 0.55, -0.02); g.add(hub);
    g.add(pipe(new THREE.CatmullRomCurve3([V(0.16, 0.53, -0.18), V(0.3, 0.57, -0.17), V(0.35, 0.62, -0.05), V(0.31, 0.63, 0)]), 0.012, 'memory', 6));
    const waves = [0, 1, 2].map(() => { const m = own('good', { basic: true, opacity: 0.6 }), t = new THREE.Mesh(new THREE.TorusGeometry(1, 0.03, 6, 40, Math.PI * 0.7), m); t.rotation.z = Math.PI * 0.15; t.position.set(0.25, 1.22, 0); t.scale.setScalar(0.1); g.add(t); return t; });

    let U = 0, goal = 0, ramp = false, plain = false, slide = 0, node = 'small', T = 0, ui_ = null, awake = null;
    const now = () => collar(U, plain ? 1 : BETA);
    const chart = ui.chart({ title: 'Power from the reeds at each airflow', height: 160, x: { min: 0, max: 6, label: 'Air in the duct (m/s)', unit: 'm/s', ticks: [0, 2, 4, 6] }, y: { min: 0, max: 1, label: 'mW', unit: 'mW', ticks: [0, 0.5, 1], fmt: (v) => ui.fmt(v, v % 1 && v !== 0.5 ? 3 : 1) }, alt: 'Power against airflow, with the throat and without it' });
    const line = (b, v) => Array.from({ length: 121 }, (_, i) => [i / 20, collar(i / 20, b, v).power]);
    chart.data([{ name: 'With the throat', kind: 'ours', pts: line(BETA), labelAt: 0.98 }, { name: 'Plain duct', kind: 'other', pts: line(1), labelAt: 0.72 }]);

    function pose() {
      const q = now(), A = (q.amp / 1000) * 5 * 6; // five for the model, six more so the swing shows
      const k = 1 + slide * (R / Rt - 1) * 0.95; ring.scale.set(1, k, k);
      reeds.forEach(({ geo, magnet, base, ph }) => {
        const p = geo.attributes.position; let tip = 0;
        for (let i = 0; i < p.count; i++) { const s = base[i * 3] / RL, y = A * s * s * (1.5 - 0.5 * s) * Math.sin(calm ? 1.2 + ph : T * FLUTTER_HZ * 2 * Math.PI + ph - s * 1.1); p.array[i * 3 + 1] = base[i * 3 + 1] - Math.abs(A) * s * s * 0.55 + y * 0.55; if (s > 0.99) tip = p.array[i * 3 + 1]; }
        p.needsUpdate = true; if (A) geo.computeVertexNormals(); magnet.position.set(-0.19 + RL - 0.02, Rt - 0.05 + tip - 0.012, 0);
      });
      throat.position.set(slide * 0.1, -0.86 * smooth(slide * 1.6 - 0.6), 1.12 * smooth(slide * 1.7)); throat.scale.setScalar(1 - 0.18 * slide);
      knob.position.y = 0.12 + (U / 6) * LV;
      bits.forEach((b, i) => { const x = b.x, w = plain ? R : wall(x), v = (R / w) ** 2, on = U > 0.02 ? 1 : 0; d.position.set(x, Math.sin(b.a) * b.r * w, Math.cos(b.a) * b.r * w); d.scale.set(on * (0.5 + U * v * 0.55), on, on); d.updateMatrix(); air.setMatrixAt(i, d.matrix); });
      air.instanceMatrix.needsUpdate = true;
      const need = NEED[node], on = q.power >= need && slide < 0.5 === !plain;
      lamp.color.set(on ? C.good : q.power > 0 ? C.warm : 0x3a444b); lamp.emissive.set(on ? 0x2dff7c : q.power > 0 ? C.warm : 0); lamp.emissiveIntensity = on ? 1.6 : 0.35;
      waves.forEach((w, i) => { const u = calm ? 0.3 + i * 0.3 : (T * 0.55 + i / 3) % 1; w.visible = on; w.scale.setScalar(0.08 + u * 0.42); w.material.opacity = calm ? 0.7 : 0.8 * (1 - u); });
      if (awake !== null && on !== awake && U > 0) sound.play(on ? 'chime' : 'no'); awake = on;
    }
    function say() {
      if (!ui_) return;
      const q = now(), need = NEED[node], n = (x, k = 3) => ui.fmt(x, k), t = ui_.tags;
      ui_.nums.set({ v: n(q.Ut, 1), p: n(q.power, q.power ? 3 : 0), dp: n(q.dP, 1) });
      const air_ = `${n(q.Ut, 1)} m/s`;
      if (!U) ui_.v.say('idle', 'The fan is off. This sensor has no battery, so it is asleep.');
      else if (!q.moving) ui_.v.say('bad', `The air passes the reeds at ${air_}. Below ${n(CUT_IN, 2)} m/s they do not move, so they make nothing.`, 'Asleep');
      else if (q.power < need) ui_.v.say('warn', `The reeds flutter, but they make ${n(q.power)} mW and this sensor needs ${n(need)} mW. That is ${n((need / q.power) * 100, 0)}% of what there is.`, 'Not enough');
      else ui_.v.say('ok', `The reeds make ${n(q.power)} mW. The sensor needs ${n(need)} mW.`, 'Awake');
      t.fan.text(innerWidth > 760 ? `${n(U, 1)} m/s from the fan` : `${n(U, 1)} m/s`); t.mid.text(plain ? `Still ${air_}` : `${air_} in the throat`); t.mid.el.className = plain ? 'tag' : 'tag cold';
      const s = q.power >= need; t.hub.text(s ? 'Sensor awake' : 'Sensor asleep'); t.hub.el.className = `tag ${s ? 'ok' : U ? 'bad' : ''}`;
      ui_.go.label(!U ? 'Start the fan' : plain ? 'Put the throat back' : 'Pull the throat out'); ui_.air.set(U); chart.at(U);
    }
    function set(u) { U = clamp(Math.round(u * 20) / 20, 0, 6); goal = U; ramp = false; pose(); say(); }
    function swap() { plain = !plain; if (calm) slide = plain ? 1 : 0; sound.play('clunk'); if (U) done('venturi'); pose(); say(); }

    this.hood = [
      { h: 'Why the throat matters', p: 'The same air has to fit through 64% of the area, so it goes 1 ÷ 0.64 = 1.56 times faster there. The reeds start to flutter only when the air is quick enough to beat their own stiffness. The throat moves that point from 2.23 m/s in the duct down to 1.43 m/s.' },
      { eq: 'U_throat = U_duct ÷ β,  β = 0.64\nstart = 0.95 √(D ÷ (ρ w L³))\n      = 2.23 m/s\nswing = 2.6 mm × √(\n  (U² − 2.23²) ÷ (2.23² + 6))\n  and 4 mm at most' },
      'D is the bending stiffness of one reed, ρ the density of air, w = 30 mm its width and L = 70 mm its length. U is the air speed at the reed. Each magnet sweeps past a flat coil printed on a circuit board, and the changing field drives a current. The film on the reed adds a little more. It was tried alone first and made 0.048 mW at 4 m/s, which is too little.',
      { h: 'It costs the fan very little', p: `At 4 m/s the collar takes ${ui.fmt(sweep[2].dP_total_Pa, 1)} Pa of pressure. The air loses ${ui.fmt(sweep[2].P_fluid_loss_mW, 0)} mW and the reeds collect ${ui.fmt(sweep[2].P_total_harvested_mW, 2)} mW. The reeds can never collect more than the air loses, and the checker tests that. The newer version of the model puts the pressure at ${ui.fmt(newer.pressure_Pa_at_4, 1)} Pa.` },
      { h: 'Where it runs out', p: `At 1.8 m/s the collar makes ${ui.fmt(quiet, 3)} mW. The small sensor needs ${ui.fmt(NEED.small, 3)} mW, so ${ui.fmt((NEED.small / quiet) * 100)}% is spoken for. A larger sensor that needs ${ui.fmt(NEED.large, 3)} mW would take ${ui.fmt((NEED.large / quiet) * 100)}% of it. Two small ones on one collar would not fit either.` },
      ui.chart({ title: 'The formula changed after we pinned it', height: 170, x: { min: 1, max: 4, label: 'Air in the duct (m/s)', unit: 'm/s', ticks: [1, 2, 3, 4] }, y: { min: 0, max: 1, unit: 'mW', ticks: [0, 0.5, 1], fmt: (v) => ui.fmt(v, v % 0.5 ? 3 : 1) }, series: [{ name: 'Newer', kind: 'cold', pts: line(BETA, NEWER).filter(([x]) => x >= 1 && x <= 4), labelAt: 0.42 }, { name: 'Used here', kind: 'ours', pts: line(BETA).filter(([x]) => x >= 1 && x <= 4), labelAt: 0.63 }] }),
      `The constant 6 in the swing formula has no reason behind it, and the newer version drops it. That makes ${ui.fmt(newer.power_mW_at_1_8, 3)} mW at 1.8 m/s, so on paper the larger sensor would run from ${ui.fmt(wakeSpeed(NEED.large, BETA, NEWER), 1)} m/s instead of ${ui.fmt(wakeSpeed(NEED.large), 1)} m/s. Only a bench test can say which curve is right.`,
      { h: 'What is drawn', p: `The four published airflows and the curve between them come from the same formula. The reeds swing at their real rate, ${ui.fmt(FLUTTER_HZ, 2)} times a second, which does not change with airflow in this model. The air streaks are slowed and drawn, not computed.` },
    ];

    return {
      group: g,
      enter(here, el) {
        U = goal = 0; plain = false; slide = 0; node = 'small'; ramp = false; awake = null;
        const v = ui.verdict(), nums = ui.readouts({ v: ['Air at the reeds', 'm/s'], p: ['Power made', 'mW'], dp: ['Pressure lost', 'Pa'] });
        const go = ui.button('Start the fan', () => { if (!goal) { goal = 1.8; sound.play('whoosh'); if (calm) set(1.8); else ramp = true; } else swap(); }, { kind: 'main' });
        const airS = ui.slider({ label: 'Air from the fan', min: 0, max: 6, step: 0.1, value: 0, unit: 'm/s', ends: ['Off', 'Full'], onInput: set });
        const tags = { fan: here.tag('', V(AT[0] - 1.92, AT[1] + 0.62, AT[2])), mid: here.tag('', V(AT[0] + 0.05, AT[1] - 0.52, AT[2] + 0.55), { prio: 2 }), hub: here.tag('', V(AT[0] + 0.15, AT[1] + 0.96, AT[2]), { prio: 3 }) };
        if (innerWidth > 1000) here.tag('Six carbon reeds', V(AT[0] - 0.19, AT[1] + 0.4, AT[2]), { prio: 1 });
        ui_ = { v, nums, go, air: airS, tags };
        el.append(go, v, nums, airS, ui.choice({ label: 'What it has to power', options: [['small', `Small sensor, ${ui.fmt(NEED.small, 3)} mW`], ['large', `Larger, ${ui.fmt(NEED.large, 3)} mW`]], value: node, onChange: (x) => { node = x; pose(); say(); } }), chart,
          ui.note('The model is five times real size and cut open. The real duct is 200 mm across. The swing of the reeds is drawn six times larger again. You can also drag the orange lever, or click the white throat.'));
        let u0 = 0; here.onDrag(lever, V(0, 1, 0), (m, w) => { if (w === 'start') u0 = U; set(u0 + (m / LV) * 6); });
        here.onClick(throat, swap);
        pose(); say(); widen(world, here, 2.6);
      },
      tick(dt) {
        T += dt;
        if (ramp) { U = Math.min(goal, U + dt * 1.5); if (U >= goal) { ramp = false; U = goal; } say(); }
        slide = calm ? (plain ? 1 : 0) : damp(slide, plain ? 1 : 0, 5, dt);
        if (!calm) rotor.rotation.x += dt * U * 3.2;
        if (!calm) for (const b of bits) { const w = plain ? R : wall(b.x); b.x += U * (R / w) ** 2 * dt * 0.42; if (b.x > 2) b.x -= 3.7; }
        pose();
      },
      exit() { ui_ = null; },
    };
  },
};
