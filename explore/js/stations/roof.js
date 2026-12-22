import * as R from '../models/roof.js';

const DRAWN = 20, FLOOR = 5.45, Y = 10.6, X0 = -12.5, Z0 = 17, N = R.SPAN / 2;
const HIDE = ['roof', 'wallFront', 'wallRight', 'columns1', 'racks1', 'power1', 'pipes1', 'ducts1', 'control', 'people', 'trees', 'truck', 'wallLeft'];

/** On a phone the model shares the screen with the panel, so stand further back. */
const fit = ({ pos, target, ...o }, want) => { const k = innerWidth <= 760 ? want : 1; return { ...o, target, pos: pos.map((p, i) => target[i] + (p - target[i]) * k) }; };

const NEAR = { pos: [-25.4, 15.8, 55], target: [-13, 9.2, 17] }, WIDE = { pos: [-36, 32, 60], target: [-11.5, 9.2, 11.5] };

export default {
  id: 'roof', zone: 'shell', el: ['S2', 'S3', 'S4'], prio: 8, ride: 'roof',
  pin: [-12.5, 14, 0], name: 'Bow roof', hook: 'Cut the string and watch the roof drop',
  title: 'A roof that stands like a bow',
  lede: 'The curve is squeezed and the string along the bottom is pulled tight, as in an archer’s bow. Each holds the other, so a thin shell crosses 24 m with no deep truss and no columns in the way.',
  get view() { return fit(NEAR, 2.25); },
  isolate: { hide: HIDE, ghost: ['wallBack'] },
  value: [
    { big: '920 mm', label: 'less roof depth over the same 24 m', was: 'Ordinary steel truss: 2.4 m deep. Ours: 1.48 m' },
    { big: '52%', label: 'lighter, at 219 kg/m²', was: 'Ordinary roof with ballast: 460 kg/m². One held by anchors could be lighter than ours' },
    { big: '12 mm', label: 'of sag in the middle under full load', was: 'A usual limit, 1/360 of the span: 67 mm' },
  ],
  site: [
    { h: 'What you would install', p: 'Precast strips 3 m wide and 24 m long (about 10 ft by 79 ft). Each is a 70 mm concrete shell on four slim ribs, with 150 mm of foam and a mirror-like skin on top. Four strings run along the bottom, each a carbon bar beside a strip of memory steel. A strip weighs about 16 tonnes, so it needs a big crane and a wide-load lorry.' },
    { h: 'What is different on the job', p: 'Nobody jacks the strings. Memory steel tries to shrink back when it is heated, so the crew warms it to 175 °C with an electric current and it pulls itself tight. Do that only once the plant is on the roof, because on a bare strip the full pull bends the crown up and can crack it. That order is our reading, and an engineer has to set it.' },
    { h: 'Holding it down', p: 'The roof is too light to sit still in a tornado, so carbon tie-downs run down the columns. They are part of the structure. If one is left out or left loose, the sum no longer works.' },
    { h: 'Why it matters to the owner', p: 'The 920 mm saved is height that does not have to be built and clad, or room for bigger pipes. Each 24 m bay is clear of columns, so the racks upstairs can go where they suit.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['The 11.5 kPa design load is 7.5 for plant on top and 4.0 for pipes and power hung below. No plant has been laid out yet, so the other views draw the roof bare and the fan units here only stand for the weight.', 'The load is even along the strip. Plant bunched at one side bends an arch, and that case is not worked out here.', 'The memory steel reaches 423 MPa of pull when warmed, and keeps it. Any slow loss over the years is not in this sum.', 'The 783 kN tie-down capacity and the 93 W/m² sky cooling are stated design values. The model does not derive them. Plant on the roof would shade part of the cooling skin, which is not counted.', 'The sag figure uses 0.18 of a plain beam’s sag to allow for the arch. That factor is stated in the source without a derivation.', 'Past the design load, only the crown is checked. The string, its anchors and the feet have limits of their own that are not worked out here.', 'The ordinary roof in the tornado is held by weight alone. One with tie-downs of its own could stay on.', 'The tornado sum is about the roof only. Glass, walls, doors and flying debris are not worked out.', 'The glass-fibre string in the test is smaller as well as stretchier: 4 bars of 420 mm², with no pull put in first. The source also takes 18% off its pull without saying why. A fatter one would do better than this, though the crown still cracks without that 18%.'] },
    { h: 'What would prove us wrong', p: 'Load one full-size strip with test weights and measure the sag and the strain at the crown. If the sag at 11.5 kPa is far from 12 mm, or cracks show, the sum is wrong.' },
  ],
  sources: [['aska-physical/funi-frame', 'verify.py', 'solve_funicular_roof, the sums used here'], ['aska-physical/funi-frame', 'results/certificate.json', 'the pinned figures'], ['aska-physical/funi-frame', 'docs/ENGINEERING_STUDIES.md', 'the layers and the loads'], ['aska-physical/cfrp-truss', 'README.md', 'the carbon ties'], ['aska-physical/optifab', 'results/certificate.json', 'uplift with the 1.5 factor']],

  hood: [
    { h: 'Why a string makes it thin', p: 'A beam carries load by bending, so it needs depth. A curved strip under an even load is only squeezed, as long as its feet cannot spread. The string stops them.' },
    { eq: 'H = (w L² / 8f + χ P) / (1 + χ)\nM = w L² / 8 − H f\nsqueeze = H / A + |M| / S' },
    '**H** is the pull in the string, **w** the load on each metre of strip, **L** = 24 m the span and **f** = 1.35 m the rise. **χ** = 0.011 compares how hard the shell is to bend with how hard the string is to stretch. **P** = 1,948 kN is the pull from the warmed memory steel. **M** is the bending left at the crown, **A** and **S** the area and bending strength of the cross-section.',
    'At the design load the bending nearly cancels: M is 3 kNm, where a beam would have to carry 2,949 kNm. The crown sees 9.60 MPa of squeeze against an allowed 24.75.',
    () => 'chart',
    { h: 'Why the feet must not move', p: 'The arch is shallow, 1.35 m in 24. If the two halves stay stiff and hinge at the crown, each foot has to slide only 76 mm before the arch is flat. That is why the string has to be stiff as well as strong, and why glass fibre, which stretches about four times as much as carbon for the same stress, lets the crown crack.' },
    'With the glass-fibre string the sum gives 266 MPa of pull at the crown, as if concrete could not crack. It cracks at 4.6 MPa, so read that as a clear fail. The size of the crack, the way the roof falls and the path of the tornado are drawn.',
    { h: 'Wind', p: 'A tornado sucks the roof upwards. The weight of the roof takes some of that, and the tie-downs hold the rest. The suction used is 6.2 kPa, which the source gives for an EF-2 tornado. On the usual scale that means gusts of about 180 to 220 km/h (111 to 135 mph).' },
    { eq: 'uplift = (suction − 0.9 × own weight) × 72 m²\n(6.2 − 0.9 × 2.15) × 72 = 307 kN' },
    'The plant on the roof is not counted, which is the cautious way round. With a safety factor of 1.5 it is 461 kN, 59% of what the tie-downs hold. The same sum for a 460 kg/m² roof leaves 154 kN pulling up. Weight alone is not enough for that one either.',
    { h: 'The skin that cools at noon', p: 'It reflects 96% of the sunlight and glows strongly in the band of infrared (8 to 13 µm) that passes straight through the air to space. The design figure is 93 W/m² at noon, a little under 5 °C below the air.' },
    'The strings are drawn thicker than they are so that you can see them.',
  ],

  setup({ kit, ui, sound, facts, done, building, calm, world }) {
    const { THREE, V, own, mat, box, cyl, group, many, slabShape, flow, puffs, arrow, person, clamp, damp, smooth } = kit;
    const f = facts.frame.domain_1_funicular_radiative_roof, fmt = ui.fmt;
    const g = group(); g.position.set(X0, 0, Z0);
    const arc = (X) => R.ROOF_RISE * (1 - ((N - X) / N) ** 2), slope = (X, sag) => Math.atan((2 * (R.ROOF_RISE - sag) * (N - X)) / N ** 2);
    const SQUEEZE = 'hivis', PULL = 0x9b4fd6, foam = mat(0xe8c766), skin = mat(0xcfe9f3, { roughness: 0.16, metalness: 0.45 }), dark = mat(0x2a2020);
    const rnd = (i) => { const s = Math.sin(i * 127.1 + 3.7) * 43758.5453; return s - Math.floor(s); };

    // --------------------------------------------------- the strip: two halves that meet at the crown
    const bend = []; // meshes whose points move down with the sag
    function band(lo, hi, m, z0, z1, from = 0, to = N) {
      const n = 26, pts = []; for (let i = 0; i <= n; i++) { const X = from + ((to - from) * i) / n; pts.push([X, hi(X)]); } for (let i = n; i >= 0; i--) { const X = from + ((to - from) * i) / n; pts.push([X, lo(X)]); }
      const o = slabShape(pts, Math.abs(z1 - z0), m); o.position.z = Math.min(z0, z1); o.userData.y0 = o.geometry.attributes.position.array.slice(); bend.push(o); return o;
    }
    function cooler() {
      const c = group(box(2.6, 0.95, 1.9, 'white', 0, 0.3), box(2.62, 0.5, 1.92, 'steel', 0, 0.42), many(new THREE.BoxGeometry(0.12, 0.34, 0.12), 'carbon', 4, (i, d) => d.position.set(i % 2 ? 1.15 : -1.15, 0.15, i < 2 ? 0.8 : -0.8)),
        many(new THREE.CylinderGeometry(0.52, 0.56, 0.14, 24), 'galv', 2, (i, d) => d.position.set(i ? 0.65 : -0.65, 1.31, 0)), many(new THREE.CylinderGeometry(0.44, 0.44, 0.15, 24), 'carbon', 2, (i, d) => d.position.set(i ? 0.65 : -0.65, 1.315, 0)));
      return c;
    }
    function half(side) { // side -1 left, 1 right. `s` keeps the cut face towards the viewer on both.
      const s = side < 0 ? 1 : -1, body = group(), hinge = group(body), foot = group(hinge);
      if (side > 0) body.rotation.y = Math.PI;
      const z = (v) => v * s;
      body.add(band((X) => arc(X) - 0.035, (X) => arc(X) + 0.035, 'concrete', z(-1.5), z(1.5)), band((X) => arc(X) + 0.035, (X) => arc(X) + 0.185, foam, z(-1.5), z(1.28)));
      const zr = [-1.4, -0.5, 0.4, 1.38], keys = group();
      for (const v of zr) { body.add(band((X) => arc(X) - 0.245, (X) => arc(X) - 0.03, 'concrete', z(v), z(v) + 0.075, 0.2, 11.55)); keys.add(band((X) => arc(X) - 0.245, (X) => arc(X) - 0.03, 'concrete', z(v), z(v) + 0.075, 11.55, N)); }
      body.add(keys);
      const tiles = many(new THREE.BoxGeometry(1.86, 0.05, 2.5), skin, 6, () => {}); body.add(tiles);
      // Foot block with the plates and nuts that hold the strings
      body.add(box(0.95, 0.62, 3.04, 'concrete', -0.05, -0.36), box(0.05, 0.34, 2.9, 'steel', -0.55, -0.17));
      body.add(many(new THREE.CylinderGeometry(0.075, 0.075, 0.12, 6).rotateZ(Math.PI / 2), 'memory', 4, (i, d) => d.position.set(-0.62, 0, -1.05 + i * 0.7)));
      // Hangers from the arch down to the string
      const hang = group(...[3, 6, 9].map((X) => many(new THREE.CylinderGeometry(0.018, 0.018, arc(X), 6), 'steel', 2, (i, d) => d.position.set(X, arc(X) / 2 - 0.05, i ? 1.05 : -1.05)))); body.add(hang);
      // A jagged crack at the crown, shown when the crown opens
      const crack = group(...[z(1.51), z(1.29)].map((zc) => { const o = slabShape([[12.03, arc(12) + 0.21], [11.93, arc(12) + 0.13], [11.97, arc(12) + 0.08], [11.8, arc(12) + 0.02], [11.88, arc(12) - 0.01], [11.62, arc(12) - 0.045], [12.03, arc(12) - 0.045]], 0.02, dark); o.position.z = zc - (s < 0 ? 0.02 : 0); return o; })); body.add(crack);
      const plant = [2.7, 6.2, 9.7].map((X, i) => { const c = cooler(); c.userData = { X, X1: [5.6, 8.4, 10.95][i], k: 1, i }; body.add(c); return c; });
      const blocks = new THREE.InstancedMesh(new THREE.BoxGeometry(1.2, 0.8, 1.16), own(0xffffff, { roughness: 1 }), 76); blocks.castShadow = blocks.receiveShadow = true; blocks.frustumCulled = false; body.add(blocks);
      const col = new THREE.Color(); for (let i = 0; i < 76; i++) blocks.setColorAt(i, col.setHex(i % 3 ? 0xb9b4a8 : 0xa8a397));
      const P = Array.from({ length: 40 }, (_, i) => { const X = N - (i / 39) * (N - 0.1); return V(X, arc(X), z(1.62)); });
      const beads = flow(new THREE.CatmullRomCurve3(P), { color: SQUEEZE, size: 0.125, gap: 0.72, speed: 1.4, stretch: 1.5, lit: true }); const bg = group(beads); body.add(bg);
      foot.position.set(side * N, Y, 0); g.add(foot);
      return { side, hinge, foot, tiles, keys, crack, hang, plant, blocks, beads, bg };
    }
    const halves = [half(-1), half(1)];

    // ------------------------------------------------------------------- what it stands on
    function stand(side, z = 0) {
      const p = group(box(1.35, 0.38, 3.3, 'concrete', 0, Y - 0.74 - FLOOR), box(0.46, Y - 0.74 - FLOOR, 0.46, 'concrete', 0, 0, 1.2), box(0.46, Y - 0.74 - FLOOR, 0.46, 'concrete', 0, 0, -1.2), box(0.8, 0.06, 3.4, 'steel'));
      p.position.set(side * N, FLOOR, z); g.add(p); return p;
    }
    const stands = [stand(-1), stand(1)];
    const downs = stands.map((p, i) => { // carbon tie-downs, foot block to footing
      const s = i ? 1 : -1, d = group();
      for (const z of [1.72, -1.72]) d.add(cyl(0.045, Y - FLOOR + 0.05, 'carbon', s * 0.1, 0, z, 0.045, 10), box(0.36, 0.09, 0.3, 'steel', s * 0.1, Y - FLOOR + 0.02, z), box(0.5, 0.1, 0.4, 'steel', s * 0.1, 0, z), cyl(0.07, 0.1, 'memory', s * 0.1, Y - FLOOR + 0.11, z, 0.07, 6));
      p.add(d); return d;
    });
    const holdBeads = [-1, 1].map((s) => { const o = flow([[s * (N + 0.1), Y + 0.1, 1.72], [s * (N + 0.1), 8, 1.72], [s * (N + 0.1), FLOOR, 1.72]], { color: PULL, size: 0.12, gap: 0.6, speed: 1.6, lit: true }); o.visible = false; g.add(o); return o; });

    // --------------------------------------------------------------------- the string
    const SEG = 18, zs = [-1.05, -0.35, 0.35, 1.05], tieMat = own(0x23282d, { roughness: 0.45 });
    const carbon = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 0.07, 0.07), tieMat, SEG * 8), bronze = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 0.03, 0.15), mat('memory', { metalness: 0.35, roughness: 0.45 }), SEG * 8);
    for (const o of [carbon, bronze]) { o.castShadow = true; o.frustumCulled = false; g.add(o); }
    const tieBeads = [-1, 1].map((s) => { const o = flow([[0, Y - 0.02, 1.36], [s * 6, Y - 0.02, 1.36], [s * (N - 0.5), Y - 0.02, 1.36]], { color: PULL, size: 0.115, gap: 0.72, speed: 1.4, lit: true }); g.add(o); return o; });
    const hung = group(); // pipes and power trays below the string
    for (const [z, c] of [[-0.75, 'hot'], [-0.3, 'cold']]) { const o = new THREE.Mesh(new THREE.CylinderGeometry(0.13, 0.13, 22.4, 16).rotateZ(Math.PI / 2), mat(c)); o.position.set(0, Y - 0.52, z); o.castShadow = true; hung.add(o); }
    hung.add(box(22.4, 0.1, 0.5, 'galv', 0, Y - 0.6, 0.55), many(new THREE.BoxGeometry(0.05, 0.62, 0.05), 'steel', 14, (i, d) => d.position.set(-10.5 + Math.floor(i / 2) * 3.5, Y - 0.34, i % 2 ? 0.85 : -0.98)), many(new THREE.BoxGeometry(0.06, 0.05, 1.95), 'steel', 7, (i, d) => d.position.set(-10.5 + i * 3.5, Y - 0.67, -0.06)));
    g.add(hung);

    // ---------------------------------------------------------- racks below, people, the rest of the roof
    const rackMat = [building.rackMats.side, building.rackMats.side, building.rackMats.side, building.rackMats.side, building.rackMats.face, building.rackMats.face], dead = mat('rack');
    const racks = Array.from({ length: 6 }, (_, i) => { const o = new THREE.Mesh(new THREE.BoxGeometry(1.15, 2.35, 1.2), rackMat); o.position.set((i - 2.5) * 1.32, FLOOR + 1.175, 0); o.castShadow = o.receiveShadow = true; g.add(o); return o; });
    const crew = [person(-7.5, FLOOR, 5.4, 2.6), person(-6.5, FLOOR, 5.7, 3.4, 'hot'), person(8.6, FLOOR, 5, 3.6)]; g.add(...crew);
    const rest = slabShape([...Array(25)].map((_, i) => [i - N, arc(N - Math.abs(i - N)) + 0.05]).concat([...Array(25)].map((_, i) => [N - i, arc(N - Math.abs(N - i)) - 0.05])), 39, mat(0x9fc4d6, { opacity: 0.14, side: THREE.DoubleSide }));
    rest.position.set(0, Y, -41); g.add(rest);

    // ------------------------------------------------------------------- the ordinary roof
    const ZT = -12, truss = group(), lift = group(truss); lift.position.set(0, Y - 0.3, ZT); g.add(lift);
    const tStands = [stand(-1, ZT), stand(1, ZT)];
    const H = 2.4, bar = (a, b, w) => { const d = V(b[0] - a[0], b[1] - a[1]), o = new THREE.Mesh(new THREE.BoxGeometry(d.length(), w, w), mat('steel')); o.position.set((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, 0); o.rotation.z = Math.atan2(d.y, d.x); o.castShadow = true; return o; };
    truss.add(bar([-12.2, 0.1], [12.2, 0.1], 0.22), bar([-12.2, H - 0.3], [12.2, H - 0.3], 0.22));
    for (let i = 0; i <= 8; i++) { const x = -12 + i * 3; truss.add(bar([x, 0.1], [x, H - 0.3], 0.13)); if (i < 8) truss.add(i < 4 ? bar([x, H - 0.3], [x + 3, 0.1], 0.1) : bar([x, 0.1], [x + 3, H - 0.3], 0.1)); }
    truss.add(many(new THREE.BoxGeometry(0.1, 0.12, 3), 'steel', 17, (i, d) => d.position.set(-12 + i * 1.5, H - 0.17, 0)), box(24.6, 0.04, 3, 'galv', 0, H - 0.1));
    const paver = many(new THREE.BoxGeometry(0.72, 0.1, 0.68), 'concreteDark', 132, (i, d) => d.position.set(-12 + 0.375 + (i % 33) * 0.75 - 0.35, H - 0.01, -1.1 + Math.floor(i / 33) * 0.73)); truss.add(paver);
    const dims = group(); // height marks at the right-hand end
    const mark = (x, y0, y1, z, m) => group(box(0.05, y1 - y0, 0.05, m, x, y0, z), box(0.4, 0.05, 0.05, m, x, y0, z), box(0.4, 0.05, 0.05, m, x, y1, z));
    dims.add(mark(13.2, Y - 0.1, Y - 0.1 + H, ZT, 'bad'), mark(13.2, Y - 0.1, Y - 0.1 + 1.48, 0, 'good')); g.add(dims);

    // --------------------------------------------------------------- wind, dust, rubble, heat to the sky
    const wind = new THREE.InstancedMesh(new THREE.IcosahedronGeometry(0.16, 0), own(0x7d8790, { opacity: 0.72, roughness: 1 }), 620); wind.frustumCulled = false; wind.visible = false; g.add(wind);
    // The funnel itself: three thin skins, narrow at the floor and wide at the top
    const funnel = group(...[1, 0.72, 0.45].map((k, i) => { const o = new THREE.Mesh(new THREE.LatheGeometry(Array.from({ length: 16 }, (_, j) => new THREE.Vector2((0.7 + (j / 15) ** 1.8 * 6.4) * k + 0.1, j * 1.7)), 28), mat(0x66717b, { opacity: 0.2 + i * 0.08, side: THREE.DoubleSide, roughness: 1 })); return o; })); funnel.visible = false; g.add(funnel);
    const suck = group(...Array.from({ length: 8 }, (_, i) => { const x = -10.5 + i * 3, y = Y + arc(N - Math.abs(x)) + 1.9; return arrow([x, y, 0.4], [x, y + 1.9, 0.4], PULL, 0.09); })); suck.visible = false; g.add(suck);
    const suck2 = suck.clone(); suck2.position.set(0, 1.1, ZT); g.add(suck2); suck2.visible = false;
    const dust = puffs(V(0, FLOOR + 1.5, 0), { n: 26, rise: 4, spread: 5.5, size: 1, color: 0xe8e2d6, opacity: 0.4, speed: 2.4 }); dust.amount = 0; dust.tick(0); g.add(dust);
    const NB = 54, bits = new THREE.InstancedMesh(new THREE.DodecahedronGeometry(0.17, 0), mat('concreteDark'), NB); bits.castShadow = true; bits.frustumCulled = false; bits.count = 0; g.add(bits);
    const bit = Array.from({ length: NB }, (_, i) => ({ x: (rnd(i) - 0.5) * (i < 12 ? 1 : 3), z: (rnd(i + 90) - 0.5) * 2.8, vx: (rnd(i + 7) - 0.5) * (i < 12 ? 1.4 : 5), vz: (rnd(i + 31) - 0.5) * 3.4 + 0.6, s: 0.5 + rnd(i + 50) }));
    const sky = Array.from({ length: 9 }, (_, i) => { const x = -10.4 + i * 2.6, y = Y + arc(N - Math.abs(x)) + 0.35; return flow(new THREE.CatmullRomCurve3(Array.from({ length: 22 }, (_, k) => V(x + Math.sin(k * 0.95) * 0.3, y + k * 0.24, 0.95 - (i % 2) * 0.35))), { color: 'hot', size: 0.075, gap: 0.3, speed: 1.7, stretch: 1.8 }); });
    const skyG = group(...sky); skyG.visible = false; g.add(skyG);

    // ------------------------------------------------------------------------------ state
    const t0 = Math.atan(R.ROOF_RISE / N), chord = Math.hypot(N, R.ROOF_RISE), FALL = -0.312, THROWN = 4.4; // seconds into the storm when the ordinary roof is off
    let tie = 'memory', cut = false, q = R.Q_DESIGN, ordinary = false, noon = false, storm = null, blown = 0;
    let sag = 0, phi = 0, vel = 0, whip = 0, bitT = 0, dirty = true, was = 'ok', u = null, tags = {};
    const now = () => R.strip(q, cut ? 'none' : tie);
    const state = () => (cut ? 'cut' : tie === 'glass' ? 'cracked' : now().squeeze >= R.FC_STRENGTH ? 'crushed' : 'ok');
    const goals = () => { const s = state(); return { s, fallen: s === 'cut' || s === 'crushed', phi: s === 'cut' || s === 'crushed' ? FALL : s === 'cracked' ? -(0.06 + 0.045 * Math.min(1.6, q / R.Q_DESIGN)) : 0, sag: s === 'ok' ? (now().sag / 1000) * DRAWN : 0 }; };
    const d = new THREE.Object3D();

    function pose() {
      const fell = smooth(phi / FALL * 1.05), open = phi < -0.004, part = tie === 'glass' && !cut ? clamp(-phi / 0.09) * 0.11 : 0; // the open crack
      // Points along the shell move down with the sag
      for (const o of bend) { const a = o.geometry.attributes.position, b = o.userData.y0; for (let i = 0; i < a.count; i++) a.array[i * 3 + 1] = b[i * 3 + 1] - sag * (1 - ((N - b[i * 3]) / N) ** 2); a.needsUpdate = true; }
      const lay = (X) => arc(X) * (1 - sag / R.ROOF_RISE), over = q > R.Q_DESIGN, spread = chord * Math.cos(t0 + phi) - N;
      const nB = over ? Math.round(R.tonnes(q) / 2.76 / 2) : 0, nP = over ? 0 : Math.round((q / R.Q_DESIGN) * 6);
      for (const h of halves) {
        h.foot.position.x = h.side * (N + spread + Math.sin(Math.PI * clamp(phi / FALL)) * 0.25 + part); h.hinge.rotation.z = -h.side * phi;
        for (let i = 0; i < 6; i++) { const X = 0.98 + i * 2; d.position.set(X, lay(X) + 0.215, h.side < 0 ? -0.27 : 0.27); d.rotation.set(0, 0, slope(X, sag)); d.scale.set(1, 1, 1); d.updateMatrix(); h.tiles.setMatrixAt(i, d.matrix); } h.tiles.instanceMatrix.needsUpdate = true;
        h.keys.visible = !open; h.crack.visible = open; h.hang.visible = !open; h.bg.scale.y = 1 - sag / R.ROOF_RISE; h.bg.visible = !open;
        for (const c of h.plant) { const X = c.userData.X + (c.userData.X1 - c.userData.X) * fell; c.position.set(X, lay(X) + 0.24 + fell * 0.12 * c.userData.i, 0); c.rotation.set(fell * (rnd(c.userData.i + h.side) - 0.5) * 0.5, fell * (rnd(c.userData.i * 3 + h.side) - 0.5) * 0.9, slope(X, sag) + fell * 0.25 * (rnd(c.userData.i + 4) - 0.4)); c.visible = [2, 1, 3][c.userData.i] <= Math.ceil(nP / 2 - (h.side > 0 ? 0.5 : 0)); }
        h.blocks.count = Math.min(76, nB); const j = [4, 0, 8, 2, 6, 1, 7, 3, 5];
        for (let i = 0; i < h.blocks.count; i++) { const n = i % 18, L = Math.floor(i / 18), X = 0.95 + j[Math.floor(n / 2)] * 1.29 + fell * (0.4 + rnd(i) * 1.1) * (1 - j[Math.floor(n / 2)] / 9), a = slope(X, sag); d.position.set(X - Math.sin(a) * L * 0.8, lay(Math.min(X, N)) + 0.66 + L * 0.81 + fell * rnd(i + 5) * 0.2, (n % 2 ? 0.6 : -0.6) + fell * (rnd(i + 9) - 0.5)); d.rotation.set(fell * (rnd(i + 2) - 0.5), fell * (rnd(i + 3) - 0.5), a + fell * (rnd(i + 4) - 0.5) * 0.8); d.scale.set(1, 1, 1); d.updateMatrix(); h.blocks.setMatrixAt(i, d.matrix); }
        h.blocks.instanceMatrix.needsUpdate = true;
      }
      stands.forEach((p, i) => { p.rotation.z = -(i ? 1 : -1) * (Math.max(0, spread) + Math.sin(Math.PI * clamp(phi / FALL)) * 0.25) / (Y - FLOOR); });
      // The string: straight, pushed down by a fallen arch, or cut and lying on the floor
      const footX = N + spread, k = smooth(whip), drop = Y - FLOOR - 0.06, glass = tie === 'glass';
      const at = (s, side) => { // s from the foot (0) to the middle (1)
        const arch = Y + (Math.tan(t0 + phi)) * N * s - 0.42, x = side * (footX - 0.4 - s * (footX - 0.4)), y = open ? Math.min(Y, arch) : Y;
        const L = s * N, fx = side * (footX - 0.5 - Math.max(0, L - drop) - Math.min(L, drop) * 0.12), fy = Y - Math.min(L, drop); return [x + (fx - x) * k, y + (fy - y) * k];
      };
      let n = 0;
      for (const side of [-1, 1]) for (const z of zs) for (let i = 0; i < SEG; i++) { const a = at(i / SEG, side), b = at((i + 1) / SEG, side), dx = b[0] - a[0], dy = b[1] - a[1], w = glass ? 0.7 : 1; d.position.set((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, z); d.rotation.set(0, 0, Math.atan2(dy, dx)); d.scale.set(Math.hypot(dx, dy) + 0.02, w, w); d.updateMatrix(); carbon.setMatrixAt(n, d.matrix); d.position.x += Math.sin(d.rotation.z) * 0.055; d.position.y -= Math.cos(d.rotation.z) * 0.055; d.updateMatrix(); bronze.setMatrixAt(n++, d.matrix); }
      carbon.instanceMatrix.needsUpdate = bronze.instanceMatrix.needsUpdate = true; bronze.visible = !glass; tieMat.color.setHex(glass ? 0xb9d9a4 : 0x23282d);
      tieBeads.forEach((o) => (o.visible = !cut && !open));
      hung.visible = q >= 2 && phi > -0.11; hung.position.y = open ? phi * 6 : 0;
      const hit = phi < FALL * 0.97;
      racks.forEach((o, i) => { o.material = hit ? dead : rackMat; o.rotation.z = hit ? (rnd(i + 21) - 0.5) * 0.34 : 0; o.position.y = FLOOR + 1.175 - (hit ? 0.12 + rnd(i) * 0.15 : 0); });
      bits.count = open ? (goals().fallen ? NB : 12) : 0;
      for (let i = 0; i < bits.count; i++) { const b = bit[i], t = Math.min(bitT, 3), h = Y + 0.9, fallT = Math.sqrt((2 * (h - FLOOR)) / 9.8), tt = Math.min(t, fallT), onRack = Math.abs(b.x + b.vx * fallT) < 4 && Math.abs(b.z + b.vz * fallT) < 0.65, y = Math.max(h - 4.9 * t * t, FLOOR + 0.1 + (onRack ? 2.35 : 0)); d.position.set(b.x + b.vx * tt, y, b.z + b.vz * tt); d.rotation.set(i, i * 2 + tt * 4, i * 3); d.scale.setScalar(b.s); d.updateMatrix(); bits.setMatrixAt(i, d.matrix); }
      bits.instanceMatrix.needsUpdate = true;
    }
    function posture() { // where the ordinary roof is, and what the tornado is doing
      const T = storm ?? 0, up = storm === null || calm ? 0 : smooth((T - 1.6) / 0.9) * (1 - smooth((T - 4.2) / 0.5)), end = blown;
      lift.position.set(end * 1.23 + up * 0.5, Y - 0.3 + up * 2.6 + up * Math.sin(T * 9) * 0.16 - end * 2.25, ZT + end * 0.6); lift.rotation.set(up * 0.12, up * -0.05, up * Math.sin(T * 5) * 0.07 + end * 0.206); // ends with one end on the floor
      suck.visible = storm !== null && T > 1.2 && T < 5.2; suck2.visible = suck.visible && ordinary; suck2.position.y = up * 2.6 - 0.6; holdBeads.forEach((o) => (o.visible = suck.visible));
      lift.visible = ordinary; tStands.forEach((p) => (p.visible = ordinary)); dims.visible = ordinary; rest.visible = !ordinary;
    }

    function say() {
      if (!u) return;
      const s = now(), st = state(), t = R.tonnes(q);
      u.nums.set({ load: `${fmt(t)} t`, pull: cut ? 'none' : `${fmt(s.H)} kN`, crown: st === 'ok' || st === 'crushed' ? `${fmt(s.squeeze, 1)} MPa` : 'cracked' });
      u.cut.label(cut ? 'Put the string back' : 'Cut the string');
      if (storm !== null && storm < THROWN && !calm) return u.v.say('warn', 'The wind is sucking up on both roofs. Watch the one behind.', 'Here it comes');
      if (storm !== null || blown) return u.v.say('ok', `The tornado pulls up with ${fmt(f.tornado_net_uplift_kN)} kN and the tie-downs can hold ${fmt(f.tornado_tiedown_capacity_kN)} kN. The ordinary roof behind is held by its weight alone, which is ${fmt(R.uplift(R.ORDINARY_KG))} kN too little. Glass and walls are not worked out.`, 'Our roof stays put');
      if (st === 'cut') u.v.say('bad', 'With no string the feet slide apart and the roof falls through. If each foot moves 76 mm, the arch is already flat.', 'Down it comes');
      else if (st === 'cracked') u.v.say('bad', 'Glass fibre stretches too much. The feet spread, the crown bends and the concrete there cracks open.', 'Cracked');
      else if (st === 'crushed') u.v.say('bad', `${fmt(t)} tonnes crushed the crown. That is ${fmt(q / R.Q_DESIGN, 1)} times the load it is designed for.`, 'Crushed');
      else if (s.squeeze > R.FC_ALLOW) u.v.say('warn', `This is ${fmt(q / R.Q_DESIGN, 1)} times the design load. The crown is squeezed harder than the ${fmt(R.FC_ALLOW, 2)} MPa we allow, and crushes near ${R.FC_STRENGTH}.`, 'Past our limit');
      else if (s.pull > R.CRACK) u.v.say('warn', 'With almost nothing on the roof, the tight string bends the crown up and can crack it. The plant should go on before the string is tightened.', 'Too light');
      else u.v.say('ok', `The concrete is squeezed to ${fmt((s.squeeze / R.FC_ALLOW) * 100)}% of what we allow${s.sag >= 0.5 ? `, and the middle sags ${fmt(s.sag)} mm over 24 m` : ''}.`, 'Stands easily');
    }
    function change(quiet) {
      const a = goals(), before = was; was = a.s; dirty = true;
      if (a.s !== before) { bitT = 0; vel = 0; if (a.s === 'cut') { if (!quiet) sound.play('crack'); done('roof'); } else if (a.s === 'cracked' || a.s === 'crushed') { if (!quiet) sound.play('crack'); done('roof'); } else if (before !== 'ok' && !quiet) sound.play('clunk'); }
      if (calm) { phi = a.phi; sag = a.sag; whip = cut ? 1 : 0; bitT = 9; }
      label(); say(); pose(); posture();
    }
    function label() {
      if (!u) return; const st = state(), ok = st === 'ok';
      const w = storm !== null || blown > 0; tags.top.visible = tags.low.visible = ok && !noon && !w; tags.sag.visible = (ok || st === 'cracked') && !ordinary && !w; tags.sag.text(ok ? `Sag drawn ${DRAWN} times larger` : 'Crack drawn much larger'); tags.crown.visible = !ok; tags.crown.text(st === 'cracked' ? 'Crown cracks open' : st === 'crushed' ? 'Crown crushed' : 'Nothing holds the feet in');
      tags.crown.at.set(X0, st === 'cracked' ? Y + 1.1 : Y + 0.6, Z0 + 1); tags.sky.visible = noon && ok; tags.low.text(tie === 'glass' ? 'Glass-fibre string' : 'String: pulled');
      tags.t1.visible = ordinary; tags.t2.visible = ordinary && !w && !noon;
      const off = blown > 0 || storm > THROWN; tags.hold.visible = off; tags.t1.el.className = off ? 'tag bad' : 'tag'; tags.t1.text(off ? 'Thrown off its seats' : `Ordinary truss: ${fmt(2.4, 2)} m deep`);
    }
    function side(on) { if (on === ordinary) return; ordinary = on; u.beside.set(on); if (!on) calmWind(); world.flyTo({ ...fit(on ? WIDE : NEAR, 2.25), time: 1.1 }); change(true); }
    function tornado() {
      if (cut || tie !== 'memory' || q > 40) { cut = false; tie = 'memory'; u.kind.set('memory'); if (q > 40) { q = R.Q_DESIGN; u.load.set(q); } change(true); }
      blown = 0; side(true); done('roof');
      if (calm) { storm = 3; blown = 1; posture(); storm = null; suck.visible = true; holdBeads.forEach((o) => (o.visible = true)); label(); say(); return; }
      storm = 0; sound.play('whoosh'); label(); say();
    }
    const calmWind = () => { storm = null; blown = 0; wind.visible = funnel.visible = false; };
    const snip = () => { cut = !cut; calmWind(); change(); };

    // The live picture for "How it works": squeeze at the crown against load
    const hood = this.hood, slot = hood.findIndex((x) => typeof x === 'function' || x.nodeType);
    const pts = []; for (let x = 0; x <= 50; x += 0.5) pts.push([x, R.strip(x).squeeze]);
    const graph = ui.chart({ title: 'Squeeze at the crown as the load grows', x: { min: 0, max: 50, label: 'Load on the roof, kPa', unit: 'kPa', ticks: [0, 11.5, 22.9, 50], fmt: (v) => fmt(v, v % 1 ? 1 : 0) }, y: { min: 0, max: 60, unit: 'MPa', ticks: [0, 20, 40, 60], fmt: (v) => fmt(v, v % 20 ? 1 : 0) }, series: [{ name: 'Squeeze, MPa', kind: 'ours', pts }], limit: { y: R.FC_ALLOW, text: 'Allowed: 24.75 MPa' }, alt: 'Squeeze falls slightly from 8.5 to 7.6 megapascals up to a load of 10 kilopascals, then rises. It passes the allowed 24.75 at 22.9 kilopascals.' });
    if (slot >= 0) hood[slot] = graph;

    pose(); posture();
    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), nums = ui.readouts({ load: ['Load on this strip'], pull: ['Pull in the string'], crown: ['Squeeze at the crown'] });
        const cutB = ui.button('Cut the string', snip, { kind: 'main' });
        const kind = ui.choice({ label: 'Make the string from', options: [['memory', 'Carbon and memory steel'], ['glass', 'Glass fibre']], value: tie, onChange: (x) => { tie = x; cut = false; calmWind(); change(); } });
        const load = ui.slider({ label: 'Load on the roof', min: 0, max: 50, step: 0.5, value: q, format: (x) => `${fmt(x, 1)} kPa`, ends: ['Bare roof', 'Four times the design'], hint: 'Designed for 11.5 kPa: 7.5 of plant on top, 4.0 of pipes and power hung below. Past that we stack concrete test blocks.', onInput: (x) => { q = x; calmWind(); change(); graph.at(q); } });
        const beside = ui.toggle({ label: 'Stand an ordinary truss behind it', value: ordinary, onChange: side });
        const sun = ui.toggle({ label: 'Show heat leaving for the sky at noon', value: noon, onChange: (x) => { noon = x; skyG.visible = x; label(); } });
        u = { v, nums, cut: cutB, kind, load, beside };
        el.append(ui.row(cutB, ui.button('Send a tornado', tornado)), v, nums, load, kind, ui.h('div', beside, sun));
        const T = (s, x, y, z, o) => here.tag(s, V(X0 + x, y, Z0 + z), o);
        tags = { top: T('Curve: squeezed', -6.2, Y + 1.75, 1.5, { prio: 3 }), low: T('String: pulled', 6.6, Y - 1.35, 1.5, { prio: 3 }), sag: T(`Sag drawn ${DRAWN} times larger`, -3.5, Y - 1.45, 1.5),
          crown: T('', 0, Y + 1, 1, { cls: 'tag bad', prio: 5 }), sky: T(`${fmt(f.noon_radiative_sky_cooling_W_m2)} W/m² of heat to the sky`, 0, Y + 4.4, 1, { cls: 'tag hot', prio: 4 }),
          hold: T(`Tie-downs hold ${fmt(f.tornado_tiedown_capacity_kN)} kN`, -11.4, FLOOR + 1.6, 2, { cls: 'tag ok', prio: 4 }), t1: T('', -3, Y + 3.4, ZT, { prio: 3 }), t2: T('Ours: 1.48 m, 920 mm less', 9.2, Y + 2.3, 1, { cls: 'tag ok', prio: 3 }) };
        // The string itself can be cut by clicking it
        here.onClick(carbon, snip); here.onClick(bronze, snip);
        graph.at(q); skyG.visible = noon; change(true);
      },
      tick(dt, t) {
        const a = goals();
        if (!calm) {
          for (const h of halves) { h.beads.speed = 0.5 + now().H / 2200; if (h.bg.visible) h.beads.tick(dt); }
          for (const o of tieBeads) { o.speed = 0.5 + now().H / 2200; if (o.visible) o.tick(dt); }
          if (skyG.visible) sky.forEach((o) => o.tick(dt));
          let moving = false;
          if (a.fallen && phi > FALL) { vel -= dt * 0.85; phi += vel * dt; if (phi <= FALL) { phi = FALL; dust.amount = 1; sound.play('thud'); } moving = true; }
          else if (!a.fallen && Math.abs(phi - a.phi) > 1e-4) { phi = damp(phi, a.phi, a.s === 'cracked' ? 9 : 5, dt); if (Math.abs(phi - a.phi) < 3e-4) phi = a.phi; moving = true; }
          if (Math.abs(sag - a.sag) > 1e-4) { sag = damp(sag, a.fallen ? 0 : a.sag, 8, dt); moving = true; }
          const w = cut ? 1 : 0; if (whip !== w) { whip = w ? Math.min(1, whip + dt * 1.7) : 0; moving = true; }
          if (phi < -0.004 && bitT < 2.2) { bitT += dt; moving = true; }
          if (moving || dirty) pose(); dirty = false;
          if (dust.amount > 0) { dust.amount = Math.max(0, dust.amount - dt * 0.32); dust.tick(dt); }
          if (storm !== null) {
            const T = (storm += dt); wind.visible = true;
            const cx = 34 - T * 11, cz = ZT / 2 + Math.sin(T * 1.7) * 1.5, k = smooth(T * 1.5) * (1 - smooth((T - 5.4) / 1.2));
            for (let i = 0; i < 620; i++) { const s = rnd(i), y = 0.2 + s * 24, r = 1 + (y / 9) ** 1.7 * 1.6 + rnd(i + 700) * 0.9, w2 = t * (9 - y * 0.2) + rnd(i + 300) * 6.28; d.position.set(cx + Math.cos(w2) * r + Math.sin(y * 0.3 + T * 2) * 1.2, FLOOR + ((y + T * 3 * (0.3 + rnd(i + 5))) % 24), cz + Math.sin(w2) * r); d.rotation.set(w2, i, 0); d.scale.set(k * (0.6 + rnd(i + 9) * 1.3), k * 0.6, k * (0.6 + rnd(i + 9))); d.updateMatrix(); wind.setMatrixAt(i, d.matrix); }
            wind.instanceMatrix.needsUpdate = true; funnel.visible = k > 0.02; funnel.position.set(cx, FLOOR, cz); funnel.scale.set(k, 1, k); funnel.children.forEach((o, i) => { o.rotation.y = t * (3 + i * 2); o.rotation.z = Math.sin(t * 2 + i) * 0.035; }); blown = smooth((T - 4) / 0.8); posture(); holdBeads.forEach((o) => o.visible && o.tick(dt));
            if (T > 2.4 && T - dt <= 2.4) sound.play('whoosh');
            if (T > THROWN && T - dt <= THROWN) { label(); say(); sound.play('thud'); }
            if (T > 6.8) { storm = null; wind.visible = funnel.visible = false; blown = 1; posture(); label(); say(); }
          }
        }
      },
      exit() { cut = false; tie = 'memory'; q = R.Q_DESIGN; ordinary = noon = false; storm = null; blown = 0; phi = sag = vel = whip = 0; was = 'ok'; dust.amount = 0; dust.tick(0); wind.visible = funnel.visible = false; u = null; pose(); posture(); },
    };
  },
};
