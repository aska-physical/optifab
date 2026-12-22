import { at, furnace, inside, lost, GLUED, GROUTED, SHELL, SOFT } from '../models/fire.js';

const Z = 30.8, SIT = 1.85, BIG = 3, THICK = 0.3 * BIG, W = 2.85, DEEP = 1.9, FACE = 0.95;     // m. The floor pieces are drawn three times thicker than life
const END = 120, TOPSIDE = Math.round(inside(SHELL, END));       // the last is °C at the top of the thin shell after two hours

// A phone shows a narrow strip, so the camera stands further back there
const back = (pos, target, k) => (innerWidth <= 760 ? { fov: 30, target: [target[0], target[1] + 0.9, target[2]], pos: pos.map((p, i) => target[i] + (p - target[i]) * k + (i === 1 ? 0.9 : 0)) } : { pos, target, fov: 30 });

export default {
  id: 'fire', zone: 'floor', el: ['S1'], prio: 5,
  pin: [-9, 4.4, 20], name: 'Two-hour fire', hook: 'Light the furnace under two floors and see whose strips let go',
  title: 'Strips that keep their pull in a two-hour fire',
  lede: 'Carbon fibre copes with heat. The glue that usually holds it goes soft before water boils, like a hot-glue stick. So we leave it out, lock the carbon at its ends and bury it in mortar beside the memory steel. This race is against glued carbon. An ordinary concrete slab would also last two hours.',
  get view() { return back([2.6, 3.7, 45], [0.35, 2.35, Z], 2.1); },
  isolate: { hide: ['trees', 'people', 'truck'] },
  value: [
    { big: '3.3 times', label: 'the pull the strips need, after two hours', was: 'Glued carbon has under a third of what it needs' },
    { big: `${TOPSIDE} °C`, label: `at the top of the ${SHELL} mm shell between the ribs. We have not checked that it survives`, was: 'It needs a fire layer or more depth' },
  ],
  site: [
    { h: 'What you would install', p: 'Strips laid in a channel in the rib, pinned at both ends, then filled with cement mortar. A mineral board closes the channel from below. The filling is ordinary wet trade work. Elsewhere on this page the strips are drawn bare, so you can see them.' },
    { h: 'What is different on the job', p: 'There is no two-part resin to mix and wait for. The end locks matter most, so they are the thing to inspect before the mortar goes in.' },
    { h: 'Why it matters to the owner', p: 'Crews need time to get people out and get water in. The floor above the fire is carrying racks the whole time. The strips are one part of that. The thin shell on top has still to be shown to last.' },
  ],
  hood: [
    { h: 'The fire', p: 'This check uses ISO 834, a standard heating curve for fire tests. The gas climbs past 550 °C in five minutes and reaches 1,049 °C at two hours.' },
    { eq: 'gas = 20 + 345 log₁₀(8t + 1)\nt in minutes, gas in °C' },
    { h: 'How heat soaks in', p: 'Concrete and mortar pass heat slowly. The temperature at a depth x is worked out as if the surface were at the furnace temperature:' },
    { eq: 'T(x, t) = 20 + (gas − 20)\n          × erfc( x / (2 √(α t)) )\nα = 0.42 mm²/s, t in seconds, erfc = complementary error function' },
    'Upstream works out the two-hour point only. For every other minute we put that minute’s furnace temperature into the same formula. That ignores how much cooler the furnace was earlier, so it errs on the hot side.',
    { h: 'What is left to pull with', p: 'The strips hold the ends of the arch together, so what counts is the pull they can still take. In a fire the code asks for 1.2 times the dead load and half the racks.' },
    { eq: 'glued: 4,320 kN of carbon\n  × ½ [1 − tanh((T − 82)/18)], ≥ 8%\nours: 3,214 kN of steel × [1 −\n  0.39 ((T − 100)/400)^1.15], ≥ 35%\n  + 2,592 kN of end-locked carbon × 65%' },
    { table: [['After 120 minutes', 'Glued carbon', 'Ours'], [['Depth of cover', '20 mm', '66 mm'], ['Temperature', '840.2 °C', '427.6 °C'], ['Can still pull', '345.6 kN', '3,903 kN'], ['Must pull', '1,172 kN', '1,172 kN']]] },
    { h: 'Is the race fair', p: 'Ours is deeper, has no glue and has memory steel as well as carbon. All three help. Bury glued carbon just as deep and by the same sum it would still reach 428 °C, far above the 82 °C at which its glue goes soft. Leave our carbon out altogether and the steel alone can still pull 2,218 kN, nearly twice what is needed.' },
    { h: 'What is drawn and not computed', p: 'The flames, the smoke and the way the floor breaks. The colours on the cut faces are computed. Both floors are drawn three times thicker than life, so the layers can be seen.' },
  ],
  sure: [
    { h: 'What is not checked', p: `Only the strips are. Between the ribs the floor is ${SHELL} mm of concrete. By the same sum its top, where the racks stand, passes ${Math.floor(TOPSIDE / 100) * 100} °C at two hours. Fire tests usually let the top side warm by 140 °C on average. The shell also carries the squeeze of the arch, and hot concrete is weaker. It needs a fire layer below it or more depth, and neither is designed.` },
    { h: 'What we are assuming', list: ['The mortar and board stay in place for the full two hours. Real concrete can burst off in a fire, and this sum has no bursting in it.', 'The end locks hold the carbon at 65% of its strength however hot they get. That number is a choice made upstream.', 'The memory steel never drops below 35%. With that rule the sum cannot tell us how a fire much longer than two hours would end.'] },
    { h: 'What would prove us wrong', p: 'A loaded floor on a real test furnace, with probes at the strips. If they pass 428 °C before two hours, or an end lock slips, the floor has less in hand than we say.' },
  ],
  sources: [['aska-physical/funi-floors', 'results/certificate.json', 'the two-hour figures'], ['aska-physical/funi-floors', 'verify.py', 'the heat and strength formulas'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 5, the margins']],

  setup({ kit, ui, sound, facts, done, building, calm, world }) {
    const { THREE, V, C, own, box, group, many, puffs, person, sign, heat, clamp, damp } = kit;
    const cert = facts.floors.iso834_120min_fire_crossover;
    const g = group(), all = group(); all.position.set(0, 0, Z); g.add(all);

    // ------------------------------------------------------------------------------- the furnace
    const brick = own(0x9c5238, { roughness: 1 }), lining = own(0x6f6259, { roughness: 1 }); lining.emissive = new THREE.Color(C.hot); lining.emissiveIntensity = 0;
    const PX = [-W - 0.15 - 0.15, 0, W + 0.15 + 0.15];
    all.add(box(6.9, 0.2, DEEP + 0.3, 'concreteDark'), box(6.6, 0.12, DEEP, lining, 0, 0.2), box(6.6, SIT - 0.2, 0.16, lining, 0, 0.2, -DEEP / 2 + 0.03));
    for (const x of PX) all.add(box(0.29, SIT - 0.2, DEEP - 0.02, lining, x, 0.2));
    const course = (SIT - 0.2) / 15;
    all.add(many(new THREE.BoxGeometry(0.145, course - 0.012, 0.1), brick, 90, (i, d) => { const k = i % 30, r = Math.floor(k / 2); d.position.set(PX[Math.floor(i / 30)] + (k % 2 ? 0.077 : -0.077), 0.2 + course * (r + 0.5), DEEP / 2 - 0.03 + (r % 2 ? 0.006 : 0)); }));
    all.add(many(new THREE.CylinderGeometry(0.05, 0.05, 0.14, 12), 'steel', 14, (i, d) => d.position.set((i < 7 ? -1 : 1) * (0.42 + (i % 7) * 0.4), 0.38, 0.1)));
    const clock = sign('0:00', { w: 1.05, h: 0.4, bg: '#10222b', ink: '#ffa53d', size: 0.9 }); Object.assign(clock.material, { emissive: new THREE.Color(0xffffff), emissiveMap: clock.material.map, emissiveIntensity: 0.55 });
    const post = group(clock, box(1.15, 0.5, 0.06, 'carbon', 0, -0.25, -0.045)); post.position.set(0, 0.86, DEEP / 2 + 0.12); post.scale.setScalar(0.62); all.add(post);
    // Flames
    const FN = 64, flameMat = own(0xffffff, { basic: true, opacity: 0.88 }), flames = new THREE.InstancedMesh(new THREE.LatheGeometry([[0.001, 0], [0.075, 0.04], [0.118, 0.14], [0.122, 0.24], [0.095, 0.44], [0.05, 0.7], [0.018, 0.9], [0.001, 1]].map(([x, y]) => new THREE.Vector2(x, y)), 12), flameMat, FN), d = new THREE.Object3D(), c = new THREE.Color(); flames.frustumCulled = false; all.add(flames);
    const fl = Array.from({ length: FN }, (_, i) => ({ x: (i % 2 ? 1 : -1) * (0.38 + ((i * 0.618) % 1) * 2.45), z: -0.55 + ((i * 0.377) % 1) * 1.1, p: i * 1.7, h: 0.55 + ((i * 0.23) % 1) * 0.6 }));
    fl.forEach((f, i) => flames.setColorAt(i, c.setHex([C.hot, C.warm, 0xffd45c][i % 3])));

    // -------------------------------------------------------------- two pieces of floor, each in two halves
    const { face, side } = building.rackMats, rackGeo = new THREE.BoxGeometry(0.6, 1.9, 1.05);
    const shine = own(0xffffff, { basic: true, vertexColors: true, opacity: 0.99, blending: THREE.AdditiveBlending }); world.onNight((k) => { shine.opacity = 0.85 * k; shine.visible = k > 0.02; });
    function piece(x, ours) {
      const L = W + 0.28, H = L / 2, o = group(), halves = [], gap = ours ? 0 : 0.004, cover = ((ours ? GROUTED : GLUED) / 1000) * BIG;
      for (const s of [-1, 1]) {
        const arm = group(); arm.position.set(x + s * H, SIT, 0);                    // hinged where it sits on the wall
        const at_ = (m, w, h, y, z, dz, cx = 0) => box(w, h, dz, m, -s * (H / 2 + cx), y, z);
        const body = at_(ours ? 'concrete' : 'concreteDark', H - gap, THICK, 0, 0, DEEP - 0.02); arm.add(body);
        const geo = new THREE.PlaneGeometry(H - gap, THICK, 1, 50); geo.setAttribute('color', new THREE.BufferAttribute(new Float32Array(geo.attributes.position.count * 3).fill(1), 3));
        const cut = new THREE.Mesh(geo, own(0xffffff, { vertexColors: true, roughness: 0.95 })); cut.position.set(-s * H / 2, THICK / 2, FACE); cut.receiveShadow = true;
        const soffit = new THREE.Mesh(new THREE.PlaneGeometry(H - gap, DEEP - 0.02), own(0xffffff, { roughness: 1 })); soffit.rotation.x = Math.PI / 2; soffit.position.set(-s * H / 2, -0.002, 0); arm.add(cut, soffit);
        // At night the hot layers shine by themselves
        const gg = geo.clone(), glow = new THREE.Mesh(gg, shine); glow.position.copy(cut.position); glow.position.z += 0.003; glow.renderOrder = 1; arm.add(glow);
        const zf = FACE + 0.012; let strip;
        if (ours) {
          arm.add(at_('white', H, 0.007, 0.024 * BIG, zf, 0.012), at_('steel', H, 0.006, 0.105 * BIG, zf, 0.01));
          strip = group(at_('memory', H, 0.036, cover, zf, 0.03), at_('carbon', H, 0.026, cover + 0.04, zf, 0.03)); strip.add(box(0.1, 0.16, 0.07, 'steel', -s * 0.07, cover - 0.045, zf), many(new THREE.CylinderGeometry(0.017, 0.017, 0.03, 6).rotateX(Math.PI / 2), 'galv', 2, (i, q) => q.position.set(-s * 0.07, cover - 0.01 + i * 0.09, zf + 0.045)));
          arm.add(many(new THREE.CylinderGeometry(0.014, 0.014, 0.012, 10).rotateX(Math.PI / 2), 'steel', 4, (i, q) => q.position.set(-s * (0.2 + i * 0.37), 0.036, zf)));
        } else strip = group(at_('carbon', H, 0.026, cover, zf, 0.03), at_(0xe0b23c, H, 0.014, cover - 0.014, zf, 0.026));
        arm.add(strip);
        const racks = group(...[0.42, 1.12].map((q) => { const r = new THREE.Mesh(rackGeo, [side, side, side, side, face, face]); r.position.set(-s * (H - q), THICK + 0.95, -0.1); r.castShadow = true; return r; })); arm.add(racks);
        // Steel plates on the racks, one for each step of extra load
        const plates = many(new THREE.BoxGeometry(1.24, 0.05, 0.95), 'steel', 11, (i, q) => q.position.set(-s * (H - 0.77) + ((i * 5) % 3 - 1) * 0.012, THICK + 1.93 + i * 0.058, -0.1)); plates.count = 0; arm.add(plates);
        o.add(arm); halves.push({ s, arm, geo, gg, soffit, strip, racks, plates });
      }
      all.add(o); return { x, ours, halves, down: false, a: 0, v: 0, cover, L };
    }
    const A = piece(-W / 2 - 0.15, false), B = piece(W / 2 + 0.15, true), both = [A, B];
    const smoke = puffs(V(A.x, SIT + THICK, Z), { n: 26, rise: 4.2, spread: 1.4, size: 0.55, color: 0x5b5752, opacity: 0.36, speed: 1.5 }); smoke.amount = 0; g.add(smoke);
    const smoke2 = puffs(V(B.x, SIT + THICK, Z), { n: 22, rise: 4.2, spread: 1.4, size: 0.55, color: 0x5b5752, opacity: 0.36, speed: 1.5 }); smoke2.amount = 0; g.add(smoke2);
    const fence = group(box(19, 5.6, 0.06, 0x3b5866), many(new THREE.BoxGeometry(0.03, 5.6, 0.02), 0x2c4450, 15, (i, q) => q.position.set(-8.54 + i * 1.22, 2.8, 0.04)), box(19, 0.09, 0.12, 0x2c4450, 0, 5.6, 0), box(19, 0.16, 0.12, 0x2c4450)); fence.position.set(0, 0, 26.3); g.add(fence, person(4.32, 0, Z - 0.3, -0.7), box(0.45, 1.05, 0.35, 'steel', 3.78, 0, Z + 0.3), box(0.36, 0.26, 0.03, 'carbon', 3.78, 0.7, Z + 0.48));

    // -------------------------------------------------------------------------------- state
    let t = 0, live = 15, lit = false, running = false, power = 0, ui_ = null, T = null, shown = -1, goneA = null, goneB = null;
    const mins = (m) => `${Math.floor(m / 60)}:${String(Math.floor(m % 60)).padStart(2, '0')}`;
    const tone = (deg) => 0.5 + 0.47 * clamp((deg - 20) / 900) ** 0.8;
    function paint() {
      for (const p of both) for (const h of p.halves) {
        const pos = h.geo.attributes.position, col = h.geo.attributes.color, lit_ = h.gg.attributes.color;
        for (let i = 0; i < pos.count; i++) { const u = tone(inside(((pos.getY(i) + THICK / 2) / BIG) * 1000, t)), w = clamp((u - 0.58) * 3.2); heat(u, c); lit_.setXYZ(i, c.r * w, c.g * w, c.b * w); if (!p.ours) c.multiplyScalar(0.86); col.setXYZ(i, c.r, c.g, c.b); }
        col.needsUpdate = lit_.needsUpdate = true; heat(tone(lit || t > 0 ? furnace(t) : 20), h.soffit.material.color);
      }
      lining.emissiveIntensity = lit ? 0.15 + 0.75 * clamp(furnace(t) / 1050) : 0;
    }
    function solve(silent) {
      const s = at(t, live); goneA = lost(live); goneB = lost(live, 'ours');
      A.down_ = goneA !== null && t >= goneA; B.down_ = goneB !== null && t >= goneB;
      for (const p of both) { if (p.down_ && !p.down && !silent) { sound.play('crack'); p.v = 0; } p.down = p.down_; }
      if (A.down) done('fire');
      if (Math.floor(t) !== shown) { shown = Math.floor(t); clock.text(mins(t)); chart.at(t || null); paint(); }
      if (!ui_) return;
      const { v, nums, bars, slide, main } = ui_, need = ui.fmt(s.need), n = (x) => ui.fmt(x);
      nums.set({ clock: mins(t), gas: n(lit || t ? s.gas : 20), shell: n(s.shell) }); slide.set(Math.floor(t));
      bars.limit(s.need); bars.set('a', s.gluedHolds, `${n(s.gluedHolds)} kN`).set('b', s.oursHolds, `${n(s.oursHolds)} kN`);
      T.a.text(A.down ? `Glue at ${n(s.glue)} °C. It let go` : `Glue at ${n(s.glue)} °C`); T.a.el.className = `tag ${A.down ? 'bad' : s.glue > 55 ? 'hot' : ''}`;
      T.b.text(`Steel at ${n(s.ours)} °C`); T.b.el.className = `tag ${B.down ? 'bad' : t > 0 ? 'ok' : ''}`; T.b1.visible = !B.down; T.a1.visible = !A.down;
      main.label(t >= END ? 'Put it out and start again' : running ? 'Put the fire out' : t > 0 ? 'Carry on burning' : 'Light the furnace');
      if (B.down) v.say('bad', `Too many racks. After ${n(t)} minutes the strips must pull ${need} kN and ours can manage ${n(s.oursHolds)}. In truth the top of the arch would be crushed sooner, at about 34 kPa, fire or no fire.`, 'Ours fails too');
      else if (t >= END) v.say('ok', `Two hours are up. Our strips can still pull ${n(s.oursHolds)} kN and need ${need}. The thin shell between the ribs is another matter: its top would be at ${n(s.shell)} °C, and we have not checked it.`, 'Our strips still hold');
      else if (A.down) v.say('ok', `The glue went soft early and let the carbon slip. Our strips need ${need} kN and still have ${n(s.oursHolds)}.`, 'Our strips hold');
      else if (t > 0) v.say('warn', `The glue goes soft at about ${SOFT} °C. It is at ${n(s.glue)} now.`, 'Heating up');
      else v.say('idle', 'Two pieces of floor over one furnace, both carrying racks. The left one has glued carbon. The right one is ours.');
    }
    function toggle() {
      if (t >= END || B.down) { t = 0; lit = running = false; power = 0; sound.play('whoosh'); shown = -1; solve(); return; }
      running = !running; lit = running; sound.play('whoosh');
      if (calm && running) { t = END; running = false; lit = true; }
      solve();
    }
    const chart = ui.chart({ title: 'How hot each part gets, °C', height: 190, x: { min: 0, max: END, label: 'Minutes in the furnace', unit: 'min', ticks: [0, 30, 60, 90, 120] }, y: { min: 0, max: 1100, unit: '°C', ticks: [0, 500, 1000] }, limit: { y: SOFT, text: 'Glue goes soft' }, alt: 'Furnace, glued carbon and our steel against time',
      series: [['Furnace', 'hot', furnace, 0.5], ['Glued carbon', 'other', (m) => inside(GLUED, m), 0.75], ['Our steel', 'ours', (m) => inside(GROUTED, m), 0.95]].map(([name, kind, fn, labelAt]) => ({ name, kind, labelAt, pts: Array.from({ length: 61 }, (_, i) => [i * 2, fn(i * 2)]) })) });
    this.hood.splice(5, 0, chart);

    function pose(dt, now) {
      power = calm ? +lit : damp(power, +lit, 3, dt);
      flames.visible = power > 0.01;
      if (flames.visible) { fl.forEach((f, i) => { const k = calm ? 0.8 : 0.62 + 0.24 * Math.sin(now * 7 + f.p) + 0.14 * Math.sin(now * 17 + f.p * 3), hgt = Math.max(0.01, f.h * k * power * (0.75 + 0.55 * clamp(t / 30))); d.position.set(f.x + (calm ? 0 : Math.sin(now * 3 + f.p) * 0.03), 0.42, f.z); d.rotation.set(0, f.p, calm ? 0 : Math.sin(now * 5 + f.p) * 0.1); d.scale.set(0.9 + 0.5 * power, Math.min(1.36, hgt * 1.35), 0.9 + 0.5 * power); d.updateMatrix(); flames.setMatrixAt(i, d.matrix); }); flames.instanceMatrix.needsUpdate = true; }
      for (const p of both) {
        const goal = p.down ? 0.54 : 0;
        if (calm) p.a = goal; else if (p.down) { const was = p.a; p.v += 7 * dt; p.a = Math.min(goal, p.a + p.v * dt); if (was < goal && p.a >= goal) sound.play('thud'); } else p.a = damp(p.a, 0, 7, dt);
        // The two halves hinge down into the furnace
        for (const h of p.halves) {
          h.arm.rotation.z = -h.s * -p.a; h.arm.position.y = SIT - p.a * 0.12;
          if (!p.ours) { h.strip.position.set(h.s * p.a * 0.22, -p.a * 0.05, 0.02 * (p.a > 0)); h.strip.rotation.z = h.s * p.a * -0.1; }
          h.racks.children.forEach((q, i) => { const lean = 0.85 * p.a, from = (i ? 0.445 : 1.145) - p.a * (i ? 0.63 : 0.48) - 0.95 * Math.sin(lean); q.position.set(-h.s * from, THICK + 0.95 * Math.cos(lean), -0.1); q.rotation.z = -h.s * lean; }); h.plates.count = Math.round((live - 15) / 5) * (p.a < 0.02 ? 1 : 0);
        }
        const sm = p.ours ? smoke2 : smoke, want = p.down && lit ? 0.9 : 0; sm.amount = calm ? 0 : damp(sm.amount, want, 1.5, dt); sm.visible = sm.amount > 0.02; if (sm.visible) sm.tick(dt);
      }
    }

    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), nums = ui.readouts({ clock: ['Time in the fire', 'h:min'], gas: ['Furnace', '°C'], shell: ['Top of shell', '°C'] }), main = ui.button('Light the furnace', toggle, { kind: 'main' });
        const max = 5200, bars = ui.bars({ title: 'Pull the strips can still take', max, limit: { value: cert.H_fire_120min_demand_kN, text: 'Needed' }, rows: [{ id: 'a', name: 'Glued', value: 0, text: '' }, { id: 'b', name: 'Ours', value: 0, text: '', kind: 'ours' }] });
        // Here a bar must reach the line, so the warning colour is the other way round
        const line = bars.querySelector('.limit'), rows = [...bars.querySelectorAll('.bar')], set = bars.set; let need = 0;
        bars.limit = (x) => { need = x; line.style.setProperty('--x', `${(x / max) * 100}%`); };
        bars.set = (k, x, text) => { set(k, x, text); rows[k === 'a' ? 0 : 1].classList.toggle('over', x < need); return bars; };
        const slide = ui.slider({ label: 'Time in the fire', min: 0, max: END, step: 1, value: t, format: (x) => `${ui.fmt(x)} min`, onInput: (x) => { t = x; running = false; lit = x > 0; solve(); } });
        const load = ui.slider({ label: 'Racks standing on it', min: 15, max: 70, step: 5, value: live, unit: 'kPa', onInput: (x) => { live = x; solve(); }, hint: '15 kPa (313 psf) is the design load. Push it far enough and ours gives way too.' });
        ui_ = { v, nums, main, bars, slide };
        el.append(main, v, nums, bars, slide, load, ui.note('The floors are drawn three times thicker than life, cut along a rib. The clock runs faster as it goes. The sum treats the concrete face as if it were as hot as the furnace, so the glue lets go sooner here than it should.'));
        const tight = innerWidth <= 1000, y = (p, mm) => SIT + (mm / 1000) * BIG;
        T = { a: here.tag('', V(A.x + (tight ? -0.35 : 0.55), y(A, GLUED) + 0.05, Z + FACE), { prio: 9 }), b: here.tag('', V(B.x + (tight ? 0.3 : -0.62), y(B, GROUTED) + 0.08, Z + FACE), { prio: 9 }), a1: here.tag('Carbon, glued on', V(A.x - 0.8, y(A, GLUED) + 0.05, Z + FACE), { prio: 5 }), b1: here.tag('In mortar, behind fire board', V(B.x + 0.72, SIT + 0.36, Z + FACE), { prio: 5 }) };
        here.onClick(all, toggle);
        shown = -1; solve(true); paint(); pose(1, 0);
        document.fonts?.ready.then(() => { shown = -1; solve(true); });
      },
      tick(dt, now) {
        if (running) { t = Math.min(END, t + dt * (0.9 + t * 0.16)); if (t >= END) { running = false; sound.play('chime'); } solve(); }
        pose(dt, now);
      },
      exit() { t = 0; live = 15; lit = running = false; power = 0; ui_ = null; for (const p of both) { p.down = false; p.a = 0; } shown = -1; },
    };
  },
};
