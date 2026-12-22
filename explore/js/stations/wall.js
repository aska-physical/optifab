import * as W from '../models/wall.js';

const X = 24.75, BASE = 0.22, Z1 = 24.2, Z0 = 20.3, OUT = 45, IN = 25, PULL = 0.62;

/** On a phone the model shares the screen with the panel, so stand further back. */
const fit = ({ pos, target, ...o }, want) => { const k = innerWidth <= 760 ? want : 1; return { ...o, target, pos: pos.map((p, i) => target[i] + (p - target[i]) * k) }; };

// Heat looks closely at the panel. The other two need room for the racks and a person.
const CLOSE = { pos: [15.7, 4.1, 29.8], target: [24.45, 1.8, 22.2] }, ROOM = { pos: [15.6, 4.3, 32.6], target: [23.3, 1.8, 22.2] };
const look = (v) => { const up = innerWidth <= 760 ? 0.55 : 0, lift = ([x, y, z]) => [x, y + up, z]; return fit({ pos: lift(v.pos), target: lift(v.target) }, 1.75); };

export default {
  id: 'wall', zone: 'shell', el: ['S2'], prio: 5,
  pin: [25.3, 7.4, 13], name: 'Coat wall', hook: 'See heat leak through steel pins',
  title: 'A wall that keeps the heat out',
  lede: 'A wall is the building’s coat. Ordinary ones are held together with steel pins, and each pin lets heat through like a gap in a zip. Ours is stitched with carbon fibre, which lets very little through, and its inner face soaks up noise.',
  get view() { return look(CLOSE); },
  isolate: { hide: ['roof', 'wallFront', 'wallRight', 'floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'columns1', 'control', 'people', 'ducts0', 'pipes0', 'pcm', 'chiller', 'basalt', 'plinths', 'yardpipes', 'wells', 'trees'] },
  value: [
    { big: '5.7×', label: 'less heat than the same wall with steel pins', was: 'Against an ordinary panel, which also has thin foam: 17.5×' },
    { big: '11 dB', label: 'quieter hall, about half as loud, with a treated ceiling too', was: 'Bare concrete sends 97% of the noise back' },
    { big: '14 min', label: 'of cool aisle air at full load after the cooling stops. 28 at half load', was: 'Bare concrete: 0.9 and 1.8 min' },
  ],
  site: [
    { h: 'What you would install', p: 'One precast sandwich panel, 260 mm thick (about 10 in). The outside is 48 mm of concrete with a carbon net in it instead of steel mesh. The middle is 160 mm of foam. The inside is a 52 mm liner of light expanded glass, already slotted.' },
    { h: 'What is different on the job', p: 'It weighs 160 kg/m² (33 psf), against 368 (75 psf) for the usual panel, so each lift is less than half as heavy. The liner is the finished face, with no lining to fix later. Do not drill steel through it: every steel fixing puts a leak back.' },
    { h: 'Why it matters to the owner', p: 'Less heat gets in on a hot day, people can talk in the hall, and if the cooling stops the aisles stay usable for about 14 minutes at full load, or 28 at half. With bare concrete it is under two minutes either way.' },
  ],
  hood: [
    { h: 'Adding up the layers', p: 'Each layer resists heat by its thickness **d** divided by how well it conducts, **k**. Add the resistances, add 0.17 for the still air at each face, and turn it upside down. The result, **U**, is the watts through each square metre for each degree across the wall.' },
    { eq: 'U = 1 / (0.17 + Σ d / k)\nk(foam) = (1 − ρ) k(core) + ρ k(pin)' },
    '**ρ** is the share of the foam’s area taken up by pins. Steel conducts about 1,400 times better than the foam in the ordinary wall, so a share of 0.35% is enough to triple the leak.',
    () => 'table',
    'So 17.5 is two gains multiplied: four times more foam, of a better kind, and pins that do not spoil it. Put steel pins through our own thick wall and it leaks 5.7 times as much as with carbon.',
    { h: 'Noise', p: 'Fan noise bounces around the hall until something soaks it up. Compare how much each hall soaks up:' },
    { eq: 'drop = 10 log₁₀(soaked with liner / soaked with bare concrete)\n= 10.97 dB' },
    'The liner’s slots and pores take in 72% of the sound that hits them. Bare concrete takes in 3%. The 11 dB also counts a treated ceiling that takes in 35%. The heat sum below puts our liner up there instead. With the liner in both sums the drop would be about 13 dB. Ten decibels is about half as loud to the ear.',
    { h: 'Wax that melts at 28 °C', p: 'The liner holds tiny capsules of wax, 28% of its weight. When the aisle warms to 28 °C the wax starts to melt, and it takes in heat without getting warmer. That is the flat part of the curve. Only the first few millimetres react in time, so the sum counts 10% of the liner.' },
    'The heat between pins, the sound paths and the size of the beads are drawn. Real capsules are far too small to see. The temperatures at each layer, the numbers and the curve are computed.',
  ],
  sure: [
    { h: 'What we are assuming', list: ['The liquid loops keep running and take 85% of the heat. The rest goes into the air: 1.5 MW at full load, 750 kW at half. Lights and walls would add 0.21 MW, and full load would then last about 12 minutes. If the loops stop too, the [cold battery](#store) has to cover it.', 'Those minutes also need the liner on the ceiling and partitions of the hall, 4,125 m² on top of 1,090 m² of wall.', 'The 72% is a stated figure for this kind of slotted expanded glass. The liner has not been tested, with or without wax in it.', 'The heat sum treats the pins as spread evenly. Real heat gathers around each pin, so a steel-pinned wall may be somewhat different from 2.31.', 'Joints, corners and windows are not in the sum.', 'The ordinary panel has 38 mm of foam, which is thin for a new building. With more foam it would do better, though steel pins would still spoil much of the gain.'] },
    { h: 'What would prove us wrong', p: 'A hot-box test on one panel, warm on one side and cool on the other. If it leaks much more than 0.13 W/m²K, the pins or the joints are worse than we think. A reverberation room would settle the 72%.' },
  ],
  sources: [['aska-physical/funi-frame', 'verify.py', 'solve_vibro_thermal_wall, the sums used here'], ['aska-physical/funi-frame', 'results/certificate.json', 'the pinned figures'], ['aska-physical/funi-frame', 'docs/ENGINEERING_STUDIES.md', 'the layers and the wax (section I.2)'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 3, the 20 °C difference and the wall area']],

  setup({ kit, ui, sound, facts, done, building, calm, world }) {
    const { THREE, V, own, mat, box, cyl, group, many, slabShape, flow, person, heat, clamp, damp, smooth } = kit;
    const f = facts.frame.domain_2_vibro_thermal_sandwich_wall, tall = facts.frame.domain_4_top_down_seismic_cellular_frame.total_building_height_m, fmt = ui.fmt;
    const g = group(), LEN = Z1 - Z0; g.position.set(X, BASE, 0);
    const rnd = (i) => { const s = Math.sin(i * 91.7 + 1.3) * 43758.5453; return s - Math.floor(s); };

    // ------------------------------------------------------- one layer, in its real look and as the camera sees it
    /** x0 to x1 is the thickness, inside face first. `cut` shortens the near end so each layer shows behind the next. */
    function layer(x0, x1, h, cut, look, pull) {
      const w = x1 - x0, len = LEN - cut, geo = new THREE.BoxGeometry(w, h, len, 3, 48, 56);
      const hot = new THREE.Mesh(geo, new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false })); geo.setAttribute('color', new THREE.BufferAttribute(new Float32Array(geo.attributes.position.count * 3), 3));
      hot.position.set((x0 + x1) / 2, h / 2, Z0 + len / 2); hot.visible = false; hot.castShadow = true;
      const o = group(look, hot); return { o, look, hot, x0, x1, h, len, pull };
    }
    const nets = (x, h, len) => group( // the carbon net, sticking out of the top and the near end like starter bars
      many(new THREE.BoxGeometry(0.007, 0.2, 0.012), 'carbon', 38, (i, d) => d.position.set(x, h + 0.1, Z0 + 0.05 + i * (len - 0.1) / 37)), many(new THREE.BoxGeometry(0.007, 0.01, 1), 'carbon', 2, (i, d) => { d.position.set(x, h + 0.07 + i * 0.09, Z0 + len / 2); d.scale.z = len; }),
      many(new THREE.BoxGeometry(0.007, 0.012, 0.16), 'carbon', 33, (i, d) => d.position.set(x, 0.06 + i * (h - 0.1) / 32, Z0 + len + 0.08)), many(new THREE.BoxGeometry(0.007, 1, 0.01), 'carbon', 2, (i, d) => { d.position.set(x, h / 2, Z0 + len + 0.05 + i * 0.08); d.scale.y = h; }));
    const slabBox = (x0, x1, h, len, m) => box(x1 - x0, h, len, m, (x0 + x1) / 2, 0, Z0 + len / 2);
    const foamM = own(0xe8c766, { glow: 0.3 }), oldFoam = own(0xdfe6ea, { glow: 0.22 }), linerM = own(0xf6f3ea, { roughness: 1, glow: 0.3 }), outerM = own(0xf1efe9, { glow: 0.2 }), oldM = own(0xbdbab2, { glow: 0.2 }), HO = 3.35, HF = 2.85, HL = 2.3, CF = 0.42, CL = 0.84;
    const seams = (x, h, len) => many(new THREE.BoxGeometry(0.004, h, 0.01), 'trunk', 3, (i, d) => d.position.set(x, h / 2, Z0 + 0.75 + i * 1.1));

    // The slotted liner. The profile is drawn flat and stood up.
    const linerLen = LEN - CL, slot = []; slot.push([0, 0], [0, linerLen]);
    const nSlot = 25, pitch = linerLen / nSlot; for (let i = nSlot - 1; i >= 0; i--) { const c = (i + 0.5) * pitch; slot.push([-0.052, c + pitch / 2], [-0.052, c + 0.012], [-0.016, c + 0.012], [-0.016, c - 0.012], [-0.052, c - 0.012]); } slot.push([-0.052, 0]);
    const liner = slabShape(slot.map(([x, z]) => [x, -z]), HL, linerM); liner.rotation.x = -Math.PI / 2; liner.position.z = Z0;
    // Wax beads and glass grains on the faces of the cut
    const NB = 620, waxM = own(0xffffff, { roughness: 0.35 }), wax = many(new THREE.SphereGeometry(0.0125, 6, 4), waxM, NB, (i, d) => {
      const a = rnd(i), b = rnd(i + 1000), c = rnd(i + 2000), k = i % 10;
      if (k < 3) d.position.set(-0.004 - a * 0.044, 0.02 + b * (HL - 0.04), Z0 + linerLen + 0.002); else if (k < 5) d.position.set(-0.004 - a * 0.012, HL + 0.002, Z0 + b * linerLen);
      else d.position.set(-0.0535, 0.02 + b * (HL - 0.04), Z0 + (Math.floor(a * nSlot) + 0.5) * pitch + (c < 0.5 ? -1 : 1) * (0.022 + (c * 2 % 1) * (pitch / 2 - 0.026))); d.scale.setScalar(0.6 + c * 0.6);
    }); wax.castShadow = false;
    const slots = many(new THREE.BoxGeometry(0.002, HL, 0.024), 'basalt', nSlot, (i, d) => d.position.set(-0.047, HL / 2, Z0 + (i + 0.5) * pitch)); slots.castShadow = false;
    const ours = [layer(-0.052, 0, HL, CL, group(liner, wax, slots), -1), layer(0, 0.16, HF, CF, group(slabBox(0, 0.16, HF, LEN - CF, foamM), seams(-0.001, HF, LEN)), 0), layer(0.16, 0.208, HO, 0, group(slabBox(0.16, 0.208, HO, LEN, outerM), nets(0.184, HO, LEN)), 1)];
    const old = [layer(-0.075, 0, HL, CL, slabBox(-0.075, 0, HL, LEN - CL, oldM), -1), layer(0, 0.038, HF, CF, slabBox(0, 0.038, HF, LEN - CF, oldFoam), 0), layer(0.038, 0.113, HO, 0, slabBox(0.038, 0.113, HO, LEN, oldM), 1)];
    const oursG = group(...ours.map((l) => l.o)), oldG = group(...old.map((l) => l.o)); g.add(oursG, oldG);

    // --------------------------------------------------------------------------- the pins
    const SP = 0.4, pinAt = []; for (let y = 0.3; y < HL; y += SP) for (let z = Z0 + 0.25; z < Z0 + linerLen; z += SP) pinAt.push([y, z]);
    const steelM = own(0x8f9ba3, { roughness: 0.35, metalness: 0.6 }), pins = new THREE.InstancedMesh(new THREE.CylinderGeometry(0.0135, 0.0135, 1, 12).rotateZ(Math.PI / 2), steelM, pinAt.length);
    const rows = 6, per = 13, carbonM = own(0x23282d, { roughness: 0.45 }), grid = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 0.012, 0.018), carbonM, rows * per);
    for (const o of [pins, grid]) { o.frustumCulled = false; o.castShadow = true; g.add(o); }
    const leaks = group(...pinAt.filter((_, i) => i % 3 === 1).map(([y, z]) => flow([[1, y, z], [0.5, y, z], [0, y, z]], { color: 'hot', size: 0.034, gap: 0.24, speed: 0.55, stretch: 1.3 }))); g.add(leaks);

    // ------------------------------------------------------------------- around it: racks, air, sound, a person
    const M = building.rackMats, live = [M.side, M.side, M.side, M.side, M.face, M.face], dead = mat('rack');
    const racks = [0, 1, 2].map((i) => { const o = new THREE.Mesh(new THREE.BoxGeometry(1.15, 2.35, 1.2), live); o.position.set(-4.7, 1.175 - BASE, Z0 + 0.35 + i * 1.2); o.rotation.y = Math.PI / 2; o.castShadow = o.receiveShadow = true; g.add(o); return o; });
    const kicker = box(1.7, 0.2, LEN + 0.1, 'concreteDark', 0.08, -0.21, (Z0 + Z1) / 2); g.add(kicker);
    const man = person(-1.45, -BASE, Z0 - 0.45, 0.6); g.add(man);
    const airM = own(0xffffff, { opacity: 0.34, roughness: 1 }), air = box(3.15, 2.3, 3.5, airM, -2.45, -BASE + 0.02, Z0 + 1.6); air.castShadow = air.receiveShadow = false; g.add(air);
    // Sound: beads fly from the racks to the wall, and whatever is not soaked up comes back
    const src = Array.from({ length: 7 }, (_, i) => { const y = 0.45 + (i * 0.29) % 1.75, z = Z0 + 0.4 + i * 0.41; return { a: V(-4.05, y, z - 0.5), b: V(-PULL - 0.09, y * 0.92 + 0.12, z), c: V(-3.6, y * 0.8 + 0.5, z + 1.1) }; });
    const path = (p, q) => [p, p.clone().lerp(q, 0.5), q], NO = { size: 0.045, speed: 3.4, stretch: 1.9, color: 'hivis', lit: true };
    const go = src.map((s) => flow(path(s.a, s.b), { ...NO, gap: 0.24 })), backAll = src.map((s) => flow(path(s.b, s.c), { ...NO, gap: 0.24 / (1 - W.SOAK.bare) })), backFew = src.map((s) => flow(path(s.b, s.c), { ...NO, gap: 0.24 / (1 - W.SOAK.liner) }));
    const goG = group(...go), allG = group(...backAll), fewG = group(...backFew); g.add(goG, allG, fewG);

    // -------------------------------------------------------------------------------- state
    let kind = 'ordinary', mode = 'heat', leak = W.LEAK_FULL, cam = false, apart = 0.6, e = 0.6, liner_ = false, playing = false, run = false, T = 0, over = false, u = null, tags = {}, dirty = true;
    const d = new THREE.Object3D(), c = new THREE.Color(), isOld = () => (mode === 'heat' ? kind === 'ordinary' : !liner_), layers = () => (isOld() ? old : ours);
    const scale = (t) => clamp(0.08 + ((t - IN) / (OUT - IN)) * 0.87);

    function thermal() { // paint what an infrared camera would see: computed layer temperatures, drawn warm spots at the pins
      const t = W.faces(W.WALLS[kind], OUT, IN), on = layers(), steel = kind !== 'carbon', deep = kind === 'ordinary';
      on.forEach((l, k) => {
        const p = l.hot.geometry.attributes.position, a = l.hot.geometry.attributes.color, tIn = t[3 - k], tOut = t[2 - k], w = l.x1 - l.x0;
        for (let i = 0; i < p.count; i++) {
          const x = (p.getX(i) + w / 2) / w, y = p.getY(i) + l.h / 2, z = p.getZ(i) + Z0 + l.len / 2; let T0 = tIn + (tOut - tIn) * x;
          if (steel) { const py = Math.round((y - 0.3) / SP) * SP + 0.3, pz = Math.round((z - Z0 - 0.25) / SP) * SP + Z0 + 0.25, r2 = (y - py) ** 2 + (z - pz) ** 2; if (py > 0.2 && py < HL && pz < Z0 + linerLen) T0 += Math.exp(-r2 / (k === 0 ? 0.008 : 0.004)) * (OUT - 3 - T0) * (deep ? 0.72 : k === 0 ? 0.42 : 0.8); }
          heat(scale(T0), c); a.setXYZ(i, c.r, c.g, c.b);
        }
        a.needsUpdate = true;
      });
    }
    function pose() {
      const on = layers(), was = isOld(); oursG.visible = !was; oldG.visible = was;
      const k = e * PULL, end = on[2];
      on.forEach((l) => { l.o.position.x = l.pull * k; const h = cam && mode === 'heat'; l.hot.visible = h; l.look.visible = !h; });
      const a = on[0].x1 - k - 0.02, b = end.x0 + k + 0.02, steel = mode === 'heat' ? kind !== 'carbon' : was;
      pins.visible = steel; grid.visible = !steel;
      pinAt.forEach(([y, z], i) => { d.position.set((a + b) / 2, y, z); d.rotation.set(0, 0, 0); d.scale.set(b - a, 1, 1); d.updateMatrix(); pins.setMatrixAt(i, d.matrix); }); pins.instanceMatrix.needsUpdate = true;
      for (let r = 0; r < rows; r++) for (let j = 0; j < per; j++) { const z = Z0 + 0.22 + r * 0.55, y0 = 0.08 + j * 0.165, up = j % 2, dy = 0.16 * (up ? -1 : 1), y = y0 + (up ? 0.16 : 0); d.position.set((a + b) / 2, y + dy / 2, z); d.rotation.set(0, 0, Math.atan2(dy, b - a)); d.scale.set(Math.hypot(b - a, dy), 1, 1); d.updateMatrix(); grid.setMatrixAt(r * per + j, d.matrix); } grid.instanceMatrix.needsUpdate = true;
      leaks.visible = steel && cam && mode === 'heat'; leaks.position.x = a; leaks.scale.x = b - a;
      const hot = cam && mode === 'heat'; steelM.color.setHex(hot ? 0xff5a1f : 0x8f9ba3); steelM.metalness = hot ? 0 : 0.6; carbonM.color.setHex(hot ? 0x7cc9f0 : 0x23282d); steelM.emissive.setHex(hot ? 0xb03a10 : 0); carbonM.emissive.setHex(hot ? 0x2f6f90 : 0);
      goG.visible = mode === 'noise' && playing; allG.visible = goG.visible && !liner_; fewG.visible = goG.visible && liner_;
      air.visible = mode === 'power'; man.visible = mode !== 'heat'; racks.forEach((o) => (o.visible = mode !== 'heat'));
      place(on, k);
    }
    function place(on, k) {
      if (!tags.a) return; const old_ = isOld(), hot = cam && mode === 'heat';
      const pos = [[tags.a, on[0], old_ ? 'Concrete: 75 mm' : mode === 'power' ? 'Liner with wax beads' : 'Liner: 52 mm, slotted'], [tags.b, on[1], old_ ? 'Foam: 38 mm' : 'Foam: 160 mm'], [tags.c, on[2], old_ ? 'Concrete: 75 mm' : 'Concrete: 48 mm']];
      for (const [t, l, s] of pos) { t.at.set(X + (l.x0 + l.x1) / 2 + l.pull * k, BASE + l.h + (l.pull > 0 && !old_ ? 0.22 : 0.02), Z0 + l.len * (l.pull < 0 ? 0.42 : l.pull ? 0.8 : 0.62)); if (t.el.textContent !== s) t.text(s); t.visible = !hot; }
      tags.out.visible = tags.in.visible = hot; tags.pin.visible = mode === 'heat'; const steel = kind !== 'carbon'; tags.pin.text(steel ? 'Steel pins' : 'Carbon stitching'); tags.pin.el.className = steel ? (hot ? 'tag hot' : 'tag bad') : hot ? 'tag cold' : 'tag ok';
      tags.pin.at.set(X + on[1].x1 + k * 0.75, BASE + 0.5, Z0 + linerLen + 0.06);
      tags.snd.visible = mode === 'noise' && playing; tags.snd.text(liner_ ? `Liner soaks up ${fmt(f.nrc_poraver_helmholtz * 100)}%` : 'Concrete soaks up 3%'); tags.snd.el.className = liner_ ? 'tag ok' : 'tag bad';
      tags.air.visible = mode === 'power';
    }
    const melted = new THREE.Color(0xff9a3d), glass = new THREE.Color(0xc9c9bd); // the wax is picked out only when it is the subject
    function melt() { const m = mode === 'power' && liner_ ? W.melted(T, leak) : 0; for (let i = 0; i < NB; i++) { if (mode !== 'power' || i % 10 === 9) c.copy(glass); else { const t = clamp(m * 1.25 - rnd(i + 77) * 0.25); c.setHex(0x3f9ee8).lerp(melted, t); } wax.setColorAt(i, c); } wax.instanceColor.needsUpdate = true; }

    function say() {
      if (!u) return; const v = u.v;
      if (mode === 'heat') {
        const U = W.uValue(W.WALLS[kind]), U0 = W.uValue(W.WALLS.carbon), per = U * (OUT - IN);
        u.nums.set({ m2: `${fmt(per, per < 10 ? 1 : 0)} W`, all: `${fmt((per * 4 * 50 * tall) / 1000, per < 10 ? 1 : 0)} kW`, u: fmt(U, 2) });
        if (kind === 'ordinary' && !cam) v.say('idle', 'An ordinary wall: thin foam, with steel pins right through it. Turn on the thermal camera to see where the heat gets in.');
        else if (kind === 'ordinary') v.say('bad', `Each hot spot is a steel pin. The pins fill ${fmt(W.SHARE.steel * 100, 2)}% of the area and triple the leak. Its foam is thin too, so it lets in ${fmt(U / U0, 1)} times as much heat as ours.`, 'Coat unzipped');
        else if (kind === 'steel') v.say('warn', `Our thick wall with steel pins put back in. It leaks ${fmt(U / U0, 1)} times as much as with carbon.`, 'Leaky');
        else v.say('ok', cam ? 'Hot outside, cool inside and no hot spots. The carbon adds under 3% to the leak.' : 'Four times more foam, stitched together with thin carbon bars.', 'Zipped up');
        return;
      }
      if (mode === 'noise') { if (!playing) v.say('idle', 'Press listen, then switch the wall. The sound plays through your speakers.'); else if (liner_) v.say('ok', `Our liner, with a treated ceiling, makes the hall ${fmt(f.hall_reverberant_noise_reduction_dBA)} dB quieter. That is about half as loud.`, 'Quieter'); else v.say('bad', 'Bare concrete throws nearly all of the fan noise straight back. Now put our liner on.', 'Loud'); return; }
      const Ta = W.aisle(T, liner_, leak), end = W.lasts(liner_, leak), wet = W.melted(T, leak); u.nums.set({ t: `${fmt(T, 1)} min`, deg: `${fmt(Math.min(Ta, 35), 1)} °C`, wax: liner_ ? `${fmt(wet * 100)}%` : 'no wax' });
      if (over) v.say(liner_ ? 'warn' : 'bad', liner_ ? `Our wall gets there too, but after ${fmt(end)} minutes. Bare concrete takes ${fmt(W.lasts(false, leak), 1)}.` : `The aisle reached 35 °C in ${fmt(end, 1)} minutes, hardly time to find out what broke. Now put our liner on.`, liner_ ? 'Warm at last' : 'Too warm');
      else if (T > 0) v.say(Ta > 30 ? 'warn' : 'ok', liner_ && wet > 0 && wet < 1 ? 'The wax is melting. It takes in heat and holds the air at 28 °C.' : 'The air is warming up.', Ta > 30 ? 'Getting warm' : 'Holding on');
      else v.say('idle', `With the air cooling off, ${fmt(leak)} kW of heat still gets into the aisle. The air should stay under 35\u00a0°C.`);
    }
    function paintAir() { const Ta = Math.min(W.aisle(T, liner_, leak), 35); heat(0.16 + ((Ta - 24) / 11) * 0.74, airM.color); tags.air?.text(`${fmt(Ta, 0)} °C`); if (tags.air) tags.air.el.className = Ta > 30 ? 'tag hot' : 'tag cold'; racks.forEach((o) => (o.material = over ? dead : live)); u?.chart?.at(T > 0 ? T : null); }
    function refresh() { if (cam && mode === 'heat') thermal(); melt(); paintAir(); pose(); say(); }
    const stop = () => { run = false; over = false; T = 0; u?.go?.label('Stop the cooling'); };
    function listen(on) { playing = on; if (on) { sound.roar(liner_ ? -f.hall_reverberant_noise_reduction_dBA : 0, liner_ ? 1000 : 2200); done('wall'); } else sound.hush(); u?.ear?.label(on ? 'Stop the noise' : 'Listen to the hall'); }

    const curve = (l) => Array.from({ length: 121 }, (_, i) => { const t = (i / 120) * W.lasts(l, leak); return [t, W.aisle(t, l, leak)]; });
    const hood = this.hood, at = hood.findIndex((x) => typeof x === 'function'), U = (k) => fmt(W.uValue(W.WALLS[k]), 3);
    if (at >= 0) hood[at] = ui.table(['Wall', 'U with no pins', 'U with its pins'], [['Ordinary, 38 mm foam, steel', U('ordinaryNoPins'), U('ordinary')], ['Ours, 160 mm foam, carbon', U('oursNoPins'), U('carbon')], ['Ours, if pinned with steel', U('oursNoPins'), U('steel')]]);

    return {
      group: g,
      enter(here, el) {
        const slot = ui.h('div', { style: 'display:grid;gap:14px' });
        const gap = ui.slider({ label: 'Pull the layers apart', min: 0, max: 100, step: 1, value: apart * 100, unit: '%', onInput: (x) => { apart = x / 100; if (calm) { e = apart; } dirty = true; }, hint: 'Or drag a layer in the model.' });
        const side = () => ui.choice({ label: 'The wall facing the hall', options: [[false, 'Bare concrete'], [true, 'Our liner']], value: liner_, onChange: (x) => { liner_ = x; if (mode === 'power') stop(); else if (playing) listen(true); refresh(); } });
        const plot = () => ui.chart({ title: 'Air in the cold aisle, °C', height: 160, x: { min: 0, max: 30, label: 'Minutes with the cooling off', unit: 'min', ticks: [0, 10, 20, 30] }, y: { min: 22, max: 37, unit: '°C', ticks: [24, 28, 35] }, limit: { y: 35, text: '' }, series: [{ name: 'Our liner', kind: 'ours', pts: curve(true), labelAt: 0.6 }, { name: 'Bare', kind: 'hot', pts: [...curve(false)], labelAt: 0.6 }], alt: `With bare concrete the air reaches 35 degrees in ${fmt(W.lasts(false, leak), 1)} minutes. With our liner it pauses at 28 degrees while the wax melts and reaches 35 after ${fmt(W.lasts(true, leak), 1)} minutes.` });
        function fill() {
          const v = ui.verdict(); u = { v }; gap.hidden = mode === 'power'; // that tab has a control of its own instead
          if (mode === 'heat') {
            u.nums = ui.readouts({ m2: ['Through each m²'], all: ['Through all the walls'], u: ['U value, W/m²K'] });
            const b = ui.button(cam ? 'Turn the camera off' : 'Turn on the thermal camera', () => { cam = !cam; b.label(cam ? 'Turn the camera off' : 'Turn on the thermal camera'); sound.play('tick'); if (cam) done('wall'); refresh(); }, { kind: 'main' });
            slot.replaceChildren(b, ui.choice({ label: 'Which wall', options: [['ordinary', 'Ordinary'], ['steel', 'Ours, steel pins'], ['carbon', 'Ours, carbon']], value: kind, onChange: (x) => { kind = x; sound.play('clunk'); if (cam) done('wall'); refresh(); } }), v, u.nums, ui.note(`For ${OUT} °C outside and ${IN} °C in the hall.`));
          } else if (mode === 'noise') {
            u.ear = ui.button('Listen to the hall', () => { listen(!playing); refresh(); }, { kind: 'main', icon: 'sound' });
            slot.replaceChildren(u.ear, side(), v);
          } else {
            u.nums = ui.readouts({ t: ['Cooling off for'], deg: ['Aisle air'], wax: ['Wax melted'] });
            u.go = ui.button('Stop the cooling', () => { if (run) stop(); else { stop(); run = true; sound.play('alarm'); u.go.label('Start over'); if (calm) { T = W.lasts(liner_, leak); over = true; run = false; done('wall'); } } refresh(); }, { kind: 'main' });
            u.chart = plot();
            slot.replaceChildren(u.go, side(), ui.choice({ label: 'How busy are the servers?', options: [[W.LEAK, 'Half load'], [W.LEAK_FULL, 'Full load']], value: leak, onChange: (x) => { leak = x; stop(); u.chart.replaceWith((u.chart = plot())); refresh(); } }), v, u.nums, u.chart);
          }
          refresh();
        }
        const T_ = (s, o) => here.tag(s, V(), o);
        tags = { a: T_('', { prio: 3 }), b: T_('', { prio: 2 }), c: T_('', { prio: 2 }), pin: T_('', { prio: 4 }), snd: T_('', { prio: 4 }), air: T_('', { prio: 4 }), out: T_(`Outside: ${OUT} °C`, { cls: 'tag hot', prio: 3 }), in: T_(`Hall: ${IN} °C`, { cls: 'tag cold', prio: 3 }) };
        tags.out.at.set(X + 1.1, BASE + HO + 0.2, Z0 + 2.6); tags.in.at.set(X - PULL - 0.5, BASE + HL + 0.25, Z0 + 1.4); tags.snd.at.set(X - PULL - 0.1, BASE + HL - 0.45, Z0 + 1.9); tags.air.at.set(X - 2.5, BASE + 2.35, Z0 + 1.8);
        el.append(ui.choice({ label: 'What to try', options: [['heat', 'Heat'], ['noise', 'Noise'], ['power', 'No cooling']], value: mode, onChange: (x) => { if (playing) listen(false); stop(); mode = x; world.flyTo({ ...look(x === 'heat' ? CLOSE : ROOM), time: 1 }); fill(); } }), slot, gap);
        let from = 0;
        for (const l of [...ours, ...old]) if (l.pull) here.onDrag(l.o, V(l.pull, 0, 0), (m, s) => { if (s === 'start') from = apart; apart = clamp(from + m / PULL); if (calm) e = apart; gap.set(apart * 100); dirty = true; });
        fill();
      },
      tick(dt) {
        if (Math.abs(e - apart) > 1e-3) { e = calm ? apart : damp(e, apart, 9, dt); dirty = true; }
        if (dirty) { pose(); dirty = false; }
        if (!calm) { if (leaks.visible) leaks.children.forEach((o) => o.tick(dt)); if (goG.visible) { go.forEach((o) => o.tick(dt)); (liner_ ? backFew : backAll).forEach((o) => o.tick(dt)); } }
        if (run) { const old_ = Math.floor(T * 10); T += dt * 1.6; const end = W.lasts(liner_, leak); if (T >= end) { T = end; run = false; over = true; sound.play('alarm'); u.go?.label('Run it again'); done('wall'); } else if (Math.floor(T * 10) === old_) return; melt(); paintAir(); say(); }
      },
      exit() { sound.hush(); playing = false; run = over = false; T = 0; cam = false; kind = 'ordinary'; mode = 'heat'; liner_ = false; leak = W.LEAK_FULL; apart = e = 0.6; u = null; tags = {}; refresh(); },
    };
  },
};
