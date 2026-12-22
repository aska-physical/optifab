import { compare, COUNTS, quake, shakingAtLimit, QUAKE_S, OURS, ORDINARY, LIMIT, loadT } from '../models/frame.js';

// Two models at one quarter of full size stand on a pair of scales, then on a shake table.
const K = 0.25, AT = [0, 0, 12], ARM = 7.7, DRAWN = 12, MOST = 0.8;
const hood = [
  { h: 'Why weight matters', p: 'An earthquake moves the ground. The building wants to stay where it is, and its own weight is what the ground has to push. Half the weight means half the push. The racks and roof plant weigh the same in both buildings, so our push comes out 44% smaller, not 65%.' },
  { eq: 'V = (S ÷ R) × (W + Q) × g\n\nV  sideways force at the base, kN\nS  design shaking, 1.20\nR  ductility allowance:\n   5.0 ours, 4.5 ordinary\nW  weight of the structure, t\nQ  what the building carries, t.\n   2,868 in our first sum: roof plant\n   and a quarter of the racks\ng  9.80665 m/s²' },
  { eq: 'sway = V × Cd ÷ (K × Ie × h)\n\nCd  deflection factor, 4.0\nIe  importance factor, 1.5\nK  sideways stiffness of a storey:\n   880,000 kN/m ours, 185,000 ordinary\nh  storey height:\n   5.45 m ours, 6.00 m ordinary' },
];

export default {
  id: 'frame', zone: 'shell', el: ['S2'], prio: 7,
  pin: [-24, 11.4, -18], name: 'Light frame', hook: 'Weigh two buildings, then shake the ground',
  title: 'Less weight for an earthquake to shake',
  lede: 'In an earthquake the ground jerks sideways and a building’s own weight does the damage, like a heavy rucksack when the bus brakes. Our shell weighs about a third of an ordinary one, and its walls lock into a stiff box.',
  // The pair is wide, so a phone needs to stand further back.
  get view() { const k = innerWidth <= 760 ? 2.1 : 1, y = k > 1 ? 8 : 5; return { pos: [7 * k, y + 8.5 * k, 12 + 53 * k], target: [0, y, 12] }; },
  value: [
    { big: '65% lighter', label: 'shell: 1,431 t of floor, roof and walls', was: 'Ordinary shell with a roof held down by ballast: 4,070 t' },
    { big: '0.56% sway', label: 'by our first sum, and 1.61% with everything counted. The limit is 1.00%', was: 'Ordinary open frame: 4.36% and 10.20%' },
    { big: '2 m', label: 'less building height to clad and seal', was: '12.38 m against 14.40 m' },
  ],
  site: [
    { h: 'What you would install', p: 'Two storeys on a 50 m square. Arched concrete floors on columns, a thin vaulted roof, and sandwich walls with a black carbon grid running corner to corner inside them. The walls are joined at every edge, so they brace the building and there are no separate steel braces to fit.' },
    { h: 'What is different on the job', p: 'There are 2,638 tonnes less to deliver, lift and carry on the foundations. The joints between wall, floor and roof do the bracing, so they matter more than on a job where the walls only keep the weather out.' },
    { h: 'Racks can go upstairs first', p: 'This is the hard case. If the top floor is filled while the ground floor is still empty, the weight sits high up, like a person standing on a chair. The sway figures here are for that case, and our first sum counts only a quarter of those racks. The owner could open one floor while the other is being finished.' },
  ],
  hood,
  sure: [
    { h: 'Two readings of one number', p: 'The source uses 1.20 for the shaking and divides the sway by an importance factor of 1.5. It never says whether the 1.20 already includes that 1.5. If it does, ours sways 0.56%. If it does not, ours sways 0.84%. An engineer has to settle which.' },
    { h: 'What the first sum leaves out', p: 'It counts a quarter of the racks, a share building codes use for storage floors. Racks are fixed plant, so a checker may ask for all of them. It also leaves out about 1,020 tonnes of pipes and power trays hung from the roof. Any one of the three changes on the shake table keeps ours inside the limit. Any two take it over.' },
    { h: 'What we are assuming', list: ['The stiffness of each storey is a stated input. No drawing or computer model of the frame has produced it yet, and nothing shows that it allows for the soft pads on the [Quiet mounts](#vibration) page.', 'The walls, floors and roof act as one box. The joints that make this true have not been designed in detail.', 'The sum uses one steady sideways force, the way building codes allow for simple buildings. It does not follow the shaking second by second.', 'The ordinary building is an open frame with no bracing. A braced heavy frame would sway less than the one shown.', 'The ordinary roof is weighed down with ballast, 460 kg/m². A steel deck held down by anchors could weigh less than our roof.', 'The weights count the upper floor, the roof and the outside walls. Columns, the ground slab and foundations are left out of both figures. So are the solid column heads and the member that carries our floor pans to the columns, which are not designed yet.'] },
    { h: 'What would prove us wrong', p: 'A full structural model, or a real shake table test of one bay. By our first sum ours goes past the limit if a storey turns out less than about 56% as stiff as assumed. On the stricter reading it is 84%.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'weights, forces and sway (domain 4)'], ['aska-physical/funi-frame', 'verify.py', 'solve_whole_frame_seismic, copied line for line here'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 5, storey sway as a margin']],

  setup({ kit, ui, sound, facts, done, building, calm }) {
    const { THREE, V, own, mat, box, cyl, group, slabShape, many, puffs, person, clamp, smooth } = kit;
    const roofKg = facts.frame.domain_1_funicular_radiative_roof.dead_mass_kg_m2, wallKg = facts.frame.domain_2_vibro_thermal_sandwich_wall.wall_mass_kg_m2;
    const at1 = compare(roofKg, wallKg), M = at1.ours.mass, H = at1.ordinary.mass, t = (x) => ui.fmt(x);
    const grid = [-18, -9, 0, 9, 18], spots = grid.flatMap((x) => grid.map((z) => [x, z]));

    // ------------------------------------------------------------ the two models
    // Floors, roof and walls lean as one. Columns bend between floors. Racks ride on their floor.
    const bar = (a, b, w, m, d = w) => { const L = Math.hypot(b[0] - a[0], b[1] - a[1]), o = box(L, w, d, m); o.geometry.translate(0, 0, 0); o.position.set((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, 0); o.rotation.z = Math.atan2(b[1] - a[1], b[0] - a[0]); return o; };
    function frameOf(B, col, colMat, upper) {
      const geo = new THREE.BoxGeometry(col, B.storey, col, 1, 9, 1).translate(0, B.storey / 2, 0), rest = geo.attributes.position.array.slice();
      const low = many(geo, colMat, 25, (i, d) => d.position.set(spots[i][0], 0, spots[i][1])), up = many(geo, colMat, upper.length, (i, d) => d.position.set(upper[i][0], B.storey, upper[i][1]));
      low.frustumCulled = up.frustumCulled = false;
      const lean = group(), g = group(lean, low, up); lean.matrixAutoUpdate = false;
      const rackGeo = new THREE.BoxGeometry(1.15, 2.35, 1.2).translate(0, 1.175, 0), rows = [20, 11, 2, -7, -16], per = 24, rm = building.rackMats;
      const racks = new THREE.InstancedMesh(rackGeo, [rm.side, rm.side, rm.side, rm.side, rm.face, rm.face], rows.length * per), dummy = new THREE.Object3D(); racks.castShadow = racks.receiveShadow = true; racks.frustumCulled = false; g.add(racks);
      // Yellow marks the weight that is counted: lids on the racks, and the pipes and trays hung from the roof
      const lids = many(new THREE.BoxGeometry(1.2, 0.3, 1.25).translate(0, 2.5, 0), 'hivis', rows.length * per, () => {}); lids.frustumCulled = false; g.add(lids);
      const every4 = (i) => (i < 30 ? i * 4 : i - 30 + Math.floor((i - 30) / 3) + 1); // the first 30 lids go on every fourth rack
      const hung = group(...[-18, -6, 6, 18].flatMap((z) => [-0.45, 0.45].map((s) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(0.3, 0.3, 46, 10).rotateZ(Math.PI / 2), mat('galv')); o.position.set(1, 2 * B.storey - 1.15, z + s); return o; }))); lean.add(hung);
      let was = null;
      /** Knock the racks over, `f` from 0 to 1. */
      const topple = (f) => { if (f === was) return; was = f; for (let i = 0; i < rows.length * per; i++) { const k = i % per, u = smooth(clamp(f * 2 - k / per)); dummy.position.set(-19.6 + k * 1.24 + Math.floor(k / 8) * 4.6, 0, rows[Math.floor(i / per)]); dummy.rotation.set(0, 0, -u * (k % 8 === 7 ? 1.5 : 1.02)); dummy.updateMatrix(); racks.setMatrixAt(i, dummy.matrix); }
        for (let i = 0; i < rows.length * per; i++) { racks.getMatrixAt(every4(i), dummy.matrix); lids.setMatrixAt(i, dummy.matrix); } racks.instanceMatrix.needsUpdate = lids.instanceMatrix.needsUpdate = true; };
      topple(0);
      return { g, lean, racks, lids, hung, topple, count(c) { lids.count = Math.round(rows.length * per * (c.racks ?? 0.25)); hung.children.forEach((o) => (o.material = mat(c.hung ? 'hivis' : 'galv'))); }, set(s) {
        lean.matrix.set(1, s, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1); lean.matrixWorldNeedsUpdate = true;
        const p = geo.attributes.position; for (let i = 0; i < p.count; i++) p.array[i * 3] = rest[i * 3] + s * B.storey * smooth(rest[i * 3 + 1] / B.storey);
        p.needsUpdate = true; up.position.x = s * B.storey; racks.position.set(s * B.storey, B.storey, 0); lids.position.copy(racks.position);
      } };
    }
    /** Panels at the left end of the open front. They drop off when a building goes past its limit. */
    function skin(B, m, thick, edge) {
      const list = [];
      for (let k = 0; k < 2; k++) for (let i = 0; i < 2; i++) {
        const h = B.storey - 0.25, p = group(box(3.4, h, thick, m), box(3.4, 0.35, thick + 0.06, edge)); p.position.set(-23.1 + i * 3.6, k * B.storey + 0.1, 25 + thick / 2); p.userData = { home: p.position.clone(), k, i }; list.push(p);
      }
      const fall = (f) => list.forEach((p) => { const { home, k, i } = p.userData, u = clamp(f * 1.7 - (1 - k) * 0.35 - i * 0.18), e = u * u; p.position.set(home.x + (k ? 1.6 : 0) * e, home.y - (k ? B.storey - 0.35 : 0) * e, home.z + (k ? 1.8 : 0) * e); p.rotation.x = 1.53 * e; });
      return { list, fall };
    }

    function ours() {
      const f = frameOf(OURS, 0.55, mat('concrete'), grid.map((z) => [0, z])), h = OURS.storey, top = 2 * h;
      const arch = (L) => { const p = [[0, 0], [0, -0.4]]; for (let i = 0; i <= 12; i++) { const u = i / 12; p.push([0.2 + u * (L - 0.4), -0.4 + 0.29 * (1 - (2 * u - 1) ** 2)]); } p.push([L, -0.4], [L, 0]); return slabShape(p, 0.16, 'concrete').geometry; };
      f.lean.add(box(50.6, 0.35, 50.6, 'concrete', 0, -0.35), box(50, 0.09, 50, 'slab', 0, h - 0.09), box(50.1, 0.07, 0.2, 'memory', 0, h - 0.47, 24.95));
      for (const [L, xs] of [[9, [-18, -9, 0, 9]], [7, [-25, 18]]]) f.lean.add(many(arch(L), 'concrete', xs.length * 21, (i, d) => d.position.set(xs[i % xs.length], h - 0.06, -25 + Math.floor(i / xs.length) * 2.49)));
      // Vaulted roof on carbon ties
      const v = (u) => 1.3 * (1 - (2 * u - 1) ** 2), pts = []; for (let i = 0; i <= 24; i++) pts.push([(i / 24) * 24.8, v(i / 24) + 0.18]); for (let i = 24; i >= 0; i--) pts.push([(i / 24) * 24.8, v(i / 24) - 0.12]);
      for (const x of [-24.8, 0]) { const s = slabShape(pts, 50, 'white'); s.position.set(x, top, -25); const tl = many(new THREE.BoxGeometry(2, 0.05, 2.7), own(0xdcf1f8, { roughness: 0.2, metalness: 0.3 }), 11 * 16, (i, d) => { const u = ((i % 11) + 0.5) / 11; d.position.set(x + u * 24.8, top + v(u) + 0.21, -22.6 + Math.floor(i / 11) * 3); d.rotation.z = Math.atan((-5.2 * (2 * u - 1)) / 24.8); }); f.lean.add(s, tl, many(new THREE.BoxGeometry(24.6, 0.12, 0.12), 'carbon', 9, (i, d) => d.position.set(x + 12.4, top - 0.1, -24 + i * 6.1))); }
      f.lean.add(box(0.5, 0.45, 50, 'concrete', 0, top - 0.5));
      // The box: three walls with a carbon grid corner to corner. The front is left off to show the inside.
      const grid45 = own('carbon', { roughness: 0.5 }), walls = group(box(50.5, top + 0.1, 0.26, 'white', 0, 0, -25.1), box(0.26, top + 0.1, 50, 'white', -25.1), box(0.26, top + 0.1, 50, 'white', 25.1));
      const D = Math.hypot(h, 5), xs = Array.from({ length: 10 }, (_, i) => -22.5 + i * 5), tilt = Math.atan2(h, 5);
      const web = (put) => many(new THREE.BoxGeometry(D, 0.26, 0.09), grid45, 40, (i, d) => { d.rotation.order = 'YXZ'; put(xs[i % 10], h / 2 + (Math.floor(i / 10) % 2) * h, d); d.rotation.z = i < 20 ? tilt : -tilt; });
      walls.add(web((a, y, d) => d.position.set(a, y, -24.9)), web((a, y, d) => { d.position.set(-24.9, y, a); d.rotation.y = Math.PI / 2; }), web((a, y, d) => { d.position.set(24.9, y, a); d.rotation.y = Math.PI / 2; }), web((a, y, d) => { d.position.set(25.27, y, a); d.rotation.y = Math.PI / 2; }));
      const sk = skin(OURS, mat('white'), 0.3, mat('hot')); f.lean.add(walls, ...sk.list);
      return { ...f, B: OURS, walls, grid45, sk };
    }
    function ordinary() {
      const dark = mat(0x99958c), f = frameOf(ORDINARY, 0.95, dark, spots), h = ORDINARY.storey, top = 2 * h, pale = mat(0xb9b5ab);
      f.lean.add(box(50.6, 0.5, 50.6, dark, 0, -0.5), box(50, 0.5, 50, pale, 0, h - 0.5), box(50, 0.55, 50, pale, 0, top + 1.95));
      for (const y of [h, top + 0.05]) f.lean.add(many(new THREE.BoxGeometry(50, 0.75, 0.6), dark, 5, (i, d) => d.position.set(0, y - 0.85, grid[i])), many(new THREE.BoxGeometry(0.6, 0.75, 50), dark, 5, (i, d) => d.position.set(grid[i], y - 0.85, 0)), box(50, 0.75, 0.5, dark, 0, y - 1.22, 24.75));
      // Deep steel roof trusses
      const zs = [-24, -16, -8, 0, 8, 16, 24.6]; for (const y of [0.1, 1.75]) f.lean.add(many(new THREE.BoxGeometry(50, 0.24, 0.24), 'steel', zs.length, (i, d) => d.position.set(0, top + y, zs[i])));
      f.lean.add(many(new THREE.BoxGeometry(Math.hypot(2.5, 1.65), 0.16, 0.16), 'steel', zs.length * 20, (i, d) => { const k = i % 20; d.position.set(-23.75 + k * 2.5, top + 0.92, zs[Math.floor(i / 20)]); d.rotation.z = (k % 2 ? -1 : 1) * Math.atan2(1.65, 2.5); }));
      // Heavy wall panels, hung on the frame with a gap between them
      const place = (turn) => many(new THREE.BoxGeometry(5.9, ORDINARY.height - 0.4, 0.4), dark, 8, (i, d) => { const a = -21.8 + i * 6.23; d.rotation.y = turn; if (turn) d.position.set(Math.sign(turn) * 25.2, 7, a); else d.position.set(a, 7, -25.2); });
      const sk = skin(ORDINARY, dark, 0.45, mat('steel')); f.lean.add(place(0), place(Math.PI / 2), place(-Math.PI / 2), ...sk.list);
      const hinge = many(new THREE.BoxGeometry(1.25, 0.9, 1.25), own('bad', { glow: 0.5 }), 10, (i, d) => d.position.set(grid[i % 5], i < 5 ? h - 1.7 : 0.45, 18)); hinge.visible = false; f.lean.add(hinge);
      return { ...f, B: ORDINARY, sk, hinge };
    }
    const A = ours(), O = ordinary();
    const hang = (b) => { const s = group(...[[-20, 20], [20, 20], [-20, -20], [20, -20]].map(([x, z]) => { const m = new THREE.Mesh(new THREE.CylinderGeometry(0.09, 0.09, 1, 6), mat('steel')); const p = V(x, b.height - 0.4, z), q = V(0, b.height + 17, 0), d = q.clone().sub(p); m.scale.y = d.length(); m.position.copy(p).addScaledVector(d, 0.5); m.quaternion.setFromUnitVectors(V(0, 1, 0), d.normalize()); return m; }), box(2, 2.4, 1.6, 'hivis', 0, b.height + 16.6), cyl(0.16, 90, 'steel', 0, b.height + 19)); return s; };
    const ropes = [hang(OURS), hang(ORDINARY)]; A.rope = ropes[0]; O.rope = ropes[1]; A.g.add(A.rope); O.g.add(O.rope);
    // Two more of our shells to put on top of the first
    const spare = [0, 1].map(() => { for (const o of [A.racks, A.lids, A.hung]) o.visible = false; const g = A.g.clone(true); return { g, rope: g.children[g.children.length - 1] }; });
    const g = group(A.g, O.g, ...spare.map((s) => s.g)); g.position.set(...AT);
    for (const b of [A, O, ...spare]) b.g.scale.setScalar(K);

    // ---------------------------------------------------------------- the scales
    const deck = () => group(box(13.6, 0.35, 13.6, 'steel', 0, -0.35), box(13.3, 0.06, 13.3, 'white', 0, -0.02), ...[-5.2, 5.2].map((z) => box(0.5, 3.3, 0.4, 'steel', 0, -3.6, z)), many(new THREE.BoxGeometry(0.22, 0.5, 13.4), 'galv', 5, (i, d) => d.position.set(-5.6 + i * 2.8, -0.58, 0)));
    const pans = [deck(), deck()], beams = [0, 1].map((k) => group(...[-5.65, 5.65].map((z) => box(ARM * 2 + 0.9, k ? 0.42 : 0.62, 0.34, 'hot', 0, k ? -0.21 : -0.31, z)), ...[-ARM, 0, ARM].map((x) => { const p = new THREE.Mesh(new THREE.CylinderGeometry(0.3, 0.3, 11.9, 20).rotateX(Math.PI / 2), mat('carbon')); p.position.x = x; return p; })));
    beams[0].position.y = 3.35; beams[1].position.y = 1.85;
    const needle = group(box(0.16, 2.2, 0.1, 'bad', 0, 0.2)); needle.position.set(0, 3.35, 6.15);
    const post = group(...[-6.0, 6.0].map((z) => slabShape([[-2, 0], [2, 0], [0.45, 4], [-0.45, 4]], 0.26, 'carbon').translateZ(z - 0.13)), box(4.6, 0.3, 13, 'steel'), box(ARM * 2 + 6, 0.12, 13.6, 'concreteDark'));
    const scales = group(post, ...beams, ...pans, needle); g.add(scales);

    // ----------------------------------------------------------- the shake table
    const table = group(box(31.4, 0.55, 17, 'steel', 0, 0.75, 0.6), box(31.5, 0.14, 17.1, 'hivis', 0, 1.0, 0.6), box(31, 0.05, 16.6, 'white', 0, 1.3, 0.6)), ram = group(box(1.6, 1.5, 3, 'carbon', -19.6, 0, 2.6)), rod = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.22, 4, 16).rotateZ(Math.PI / 2), mat('galv'));
    rod.position.set(-17.3, 0.98, 2.6);
    const rollers = many(new THREE.CylinderGeometry(0.36, 0.36, 16, 18).rotateX(Math.PI / 2), 'galv', 9, (i, d) => d.position.set(-14 + i * 3.5, 0.4, 0.6));
    const flags = [];
    // Posts at the limit: a building that touches one has swayed too far
    for (const [b, x0] of [[A, -ARM], [O, ARM]]) for (const s of [-1, 1]) { const h = b.B.height * K, gap = (LIMIT / 100) * DRAWN * h, w = 12.75 / 2; const p = group(cyl(0.07, h + 0.35, 'white', 0, 0, 0, 0.07, 12), many(new THREE.CylinderGeometry(0.075, 0.075, h / 8, 12), 'bad', 4, (i, d) => d.position.set(0, h * (0.12 + i * 0.25), 0)), box(0.32, 0.08, 0.5, 'steel')); p.position.set(x0 + s * (w + gap + 0.07), 1.35, 6.9); flags.push(p); }
    const quakeRig = group(table, rod, ...flags), rig = group(quakeRig, rollers, ram); g.add(rig); rig.visible = false;
    const dust = [puffs(V(-ARM, 1.6, 5), { n: 26, rise: 2.4, spread: 6, size: 1.1, color: 0xcfc6b6, opacity: 0.16, speed: 2 }), puffs(V(ARM, 1.6, 5), { n: 40, rise: 3, spread: 8, size: 1.3, color: 0xcfc6b6, opacity: 0.18, speed: 2 })]; dust.forEach((d) => { d.amount = 0; g.add(d); });
    const crew = group(person(-2.2, 0, 10.6, 0.5), person(17.6, 0, 9.4, -1.2, 'hot')); g.add(crew);

    // -------------------------------------------------------------------- state
    let mode = 'weigh', n = 0, tilt = 0, vel = 0, shaking = 1, boxed = true, count = 'first', clock = -1, U = null, tags = {};
    const lift = [1, 1, 1, 1]; // height above the pan of: ours, second, third, ordinary. 0 is landed.
    const sway = { a: 0, o: 0 }, broke = { a: 0, o: 0 }, rest = { a: 0, o: 0 }, peak = { a: 0, o: 0 };
    const now = () => compare(roofKg, wallKg, { shaking, boxed, ...COUNTS[count] });
    const goalTilt = () => { if (lift[0] > 0.02 || lift[3] > 0.02) return 0; const L = M * (1 + (n > 1 && lift[1] < 0.02) + (n > 2 && lift[2] < 0.02)), d = (L - H) / H; return Math.sign(d) * (0.3 + 0.7 * Math.abs(d)) * 0.145; };

    function pose() {
      const weigh = mode === 'weigh'; scales.visible = weigh; rig.visible = !weigh;
      for (const b of [A, O]) b.racks.visible = b.lids.visible = b.hung.visible = !weigh;
      if (weigh) {
        const dy = Math.sin(tilt) * ARM; beams.forEach((b) => (b.rotation.z = tilt)); needle.rotation.z = tilt;
        const xa = -Math.cos(tilt) * ARM, ya = 4.35 - dy, yo = 4.35 + dy;
        pans[0].position.set(xa, ya, 0); pans[1].position.set(-xa, yo, 0);
        const drop = (b, x, y, l, high) => { b.g.position.set(x, y + 0.09 + l * high, 0); b.rope.visible = l > 0.02; };
        drop(A, xa, ya, lift[0], 2.6); drop(O, -xa, yo, lift[3], 2.6);
        const step = OURS.height * K + 0.12; spare.forEach((s, i) => { s.g.visible = n > i + 1; drop(s, xa, ya + step * (i + 1), lift[i + 1], 6); });
      } else {
        spare.forEach((s) => (s.g.visible = false)); A.rope.visible = O.rope.visible = false;
        const j = clock >= 0 ? quake(clock) * 0.42 * Math.min(1.4, shaking) : 0; quakeRig.position.x = j;
        A.g.position.set(-ARM + j, 1.45, 0); O.g.position.set(ARM + j, 1.45, 0);
      }
      A.set(clamp(sway.a, -MOST, MOST)); O.set(clamp(sway.o, -MOST, MOST)); A.walls.visible = boxed || weigh;
      if (tags.a) { const top = A.g.position.y + OURS.height * K + 0.35; tags.a.at.set(AT[0] + A.g.position.x, top + (weigh && n > 1 ? (n - 1) * 3.2 : 0), AT[2]); tags.o.at.set(AT[0] + O.g.position.x + sway.o * (innerWidth <= 760 ? 0 : 3), O.g.position.y + ORDINARY.height * K + 0.35, AT[2]); }
    }
    function damage(k, f) {
      const b = k === 'a' ? A : O; b.sk.fall(f); b.topple(k === 'o' || !boxed ? f : f * 0.5);
      if (k === 'o') O.hinge.visible = f > 0.02; else { A.grid45.color.set(f > 0.02 ? 0xd92b2b : kit.C.carbon); }
    }
    function crash(k) { broke[k] = 0.001; dust[k === 'a' ? 0 : 1].amount = 1; sound.play('crack'); }
    function heal() { clock = -1; for (const k of ['a', 'o']) { sway[k] = 0; broke[k] = 0; rest[k] = 0; peak[k] = 0; damage(k, 0); } dust.forEach((d) => (d.amount = 0)); }

    const TAIL = {
      first: 'This counts only a quarter of the racks. Try counting more.',
      roof: `This adds ${t(loadT(COUNTS.roof) - loadT())} tonnes of pipes and trays hung from the roof.`,
      racks: 'This counts every rack upstairs. Our first sum counts a quarter.',
      strict: 'This pushes 1.5 times as hard. The source does not say if its figure already includes that.',
      all: '',
    };
    const set = (tag, s, c) => { if (tag.el.textContent !== s) tag.text(s); tag.el.className = c; };
    function say() {
      if (!U) return;
      if (mode === 'weigh') {
        U.main.label(n === 0 ? 'Put both on the scales' : n < 3 ? 'Add another of ours' : 'Start again');
        U.nums.set({ a: t(M * Math.max(1, n)), o: t(H) });
        set(tags.a, n > 1 ? `${n} of ours: ${t(M * n)} t` : `Ours: ${t(M)} t`, 'tag ok'); set(tags.o, `Ordinary: ${t(H)} t`, 'tag');
        U.v.say(...(n === 0 ? ['idle', 'Two empty shells with the same floor space. Lower them on and see which way it tips.'] : n === 1 ? ['ok', `The ordinary shell is ${t(H - M)} tonnes heavier. How many of ours would balance it?`, 'Lighter'] : n === 2 ? ['ok', 'Two of ours still weigh less than one ordinary shell.', 'Still lighter'] : ['ok', 'It takes three of ours to outweigh one ordinary shell.', 'Three for one']));
        return;
      }
      const x = now(), p = (v) => `${v.toFixed(2)}%`, badA = x.ours.drift > LIMIT, badO = x.ordinary.drift > LIMIT, live = clock >= 0, ran = U.ran && !live;
      for (const [k, v] of [['a', x.ours.drift], ['o', x.ordinary.drift]]) { const s = live ? peak[k] : ran ? v : 0; U.bars.set(k, s, live || ran ? p(s) : '–'); } U.main.label(live ? 'Shake it again' : ran ? 'Shake it again' : 'Shake the ground');
      const name = (tag, who, v, bad, gone) => set(tag, ran ? `${who}: ${p(v)}` : who, (ran ? bad : gone) ? 'tag bad' : ran ? 'tag ok' : 'tag');
      name(tags.a, boxed ? 'Ours' : 'Ours, no box', x.ours.drift, badA, broke.a); name(tags.o, 'Ordinary', x.ordinary.drift, badO, broke.o);
      if (live) U.v.say(broke.a ? 'bad' : 'warn', broke.a ? 'Ours has gone past its posts.' : broke.o ? 'The ordinary frame has gone past its posts.' : 'Watch the striped posts.', broke.a || broke.o ? 'Too far' : 'Shaking');
      else if (!ran) U.v.say('idle', 'Racks are upstairs only, which is the hard case. The ordinary frame has no bracing. The striped posts mark the most a building may sway and stay in use.');
      else if (!boxed && badA) U.v.say('bad', `Light is not enough by itself. With the walls taken out, ours sways ${p(x.ours.drift)}, past the 1.00% limit.`, 'Needs its walls');
      else if (badA && count === 'all') U.v.say('bad', `Count every rack and the roof pipes, take the stricter reading, and ours sways ${p(x.ours.drift)}. The limit is 1.00%. ${shaking === 1 ? `Any one of the three alone still fits. Together they need storeys about ${x.ours.drift.toFixed(1)} times as stiff.` : ''}`, 'Ours goes too far');
      else if (badA) U.v.say('bad', `This is ${shaking.toFixed(1)} times the design earthquake. Ours sways ${p(x.ours.drift)}, past the 1.00% limit. It runs out at ${shakingAtLimit(x.ours.drift / shaking).toFixed(2)} times.`, 'Too much for ours');
      else if (badO) U.v.say('ok', `Ours sways ${p(x.ours.drift)}, and the limit is 1.00%. The ordinary frame, with no bracing, sways ${p(x.ordinary.drift)}. ${TAIL[count]}`, count === 'first' ? 'Ours stands, by our first sum' : 'Still inside');
      else U.v.say('ok', 'A gentle shake. Both buildings stay between their posts.', 'Both stand');
    }
    /** Reduced motion: go straight to the far end of the swing. */
    function still() { const x = now(); sway.a = (x.ours.drift / 100) * DRAWN; sway.o = (x.ordinary.drift / 100) * DRAWN; for (const [k, v] of [['a', x.ours.drift], ['o', x.ordinary.drift]]) { broke[k] = v > LIMIT ? 1 : 0; damage(k, broke[k]); } }
    function weighNext() {
      if (n === 3) { n = 0; lift.fill(1); tilt = vel = 0; } else if (n === 0) { n = 1; done('frame'); } else n++;
      if (calm) { lift[0] = lift[3] = n ? 0 : 1; lift[1] = lift[2] = 0; tilt = goalTilt(); if (n) sound.play('thud'); }
      pose(); say();
    }
    function shake() { heal(); U.ran = true; if (calm) still(); else { clock = 0; sound.play('thud'); } pose(); say(); done('frame'); }
    const recount = (x) => { count = x; A.count(COUNTS[x]); O.count(COUNTS[x]); };
    function setMode(m) { mode = m; heal(); if (U) { U.a.style.display = m === 'weigh' ? 'grid' : 'none'; U.b.style.display = m === 'weigh' ? 'none' : 'grid'; U.ran = false; U.pick.set(m); U.scale.textContent = m === 'weigh' ? 'Models are a quarter of full size.' : `Sway drawn ${DRAWN} times larger. Models are a quarter of full size. Yellow marks the racks and pipes we count.`; } if (tags.l) tags.l.visible = m !== 'weigh'; pose(); say(); }

    // Extra depth for the panel, made here because it needs live numbers
    const every = compare(roofKg, wallKg, COUNTS.all), { roof: cR, racks: cK, strict: cS } = COUNTS;
    const line = (v, end = 2) => [0, 0.5, 1, 1.5, 2].filter((q) => q < end).concat(end).map((q) => [q, v * q]);
    const f1 = at1.ordinary.shear / at1.ours.shear, f2 = OURS.K / ORDINARY.K, f3 = OURS.storey / ORDINARY.storey, nobox = compare(roofKg, wallKg, { boxed: false }).ours.drift;
    hood.splice(3, Infinity,
      ui.chart({ title: 'Sway against how hard the ground shakes', x: { min: 0, max: 2, label: 'shaking, as a multiple of the design earthquake', unit: '×', ticks: [0, 0.5, 1, 1.5, 2] }, y: { min: 0, max: 3, unit: '%', ticks: [0, 1, 2, 3] }, limit: { y: LIMIT, text: '' }, series: [{ name: 'Ours, first sum', kind: 'ours', pts: line(at1.ours.drift) }, { name: 'Ours, all counted', kind: 'hot', pts: line(every.ours.drift, 1.85), labelAt: 0.75 }, { name: 'Ordinary', kind: 'other', pts: line(at1.ordinary.drift, 0.68), labelAt: 0.9 }], alt: `By our first sum our building reaches the one percent limit at ${shakingAtLimit(at1.ours.drift).toFixed(2)} times the design earthquake. With everything counted it reaches it at ${shakingAtLimit(every.ours.drift).toFixed(2)} times. The ordinary frame reaches it at ${shakingAtLimit(at1.ordinary.drift).toFixed(2)} times by the first sum.` }),
      { h: 'Where the difference comes from', p: `The ordinary frame sways ${(at1.ordinary.drift / at1.ours.drift).toFixed(1)} times as far. **${f1.toFixed(1)} times** comes from the larger push on a heavier building. **${f2.toFixed(1)} times** comes from having no stiff box of walls. Its taller storey takes a little back, because sway is measured against storey height. Light helps, and the walls do more. Without them our own frame would sway ${nobox.toFixed(2)}%, if we take it to be as stiff as the ordinary one.` },
      { h: 'What we count, and what it does to the sway', p: 'The stricter reading puts the importance factor into the force as well, V = (S × Ie ÷ R) × (W + Q) × g, so it cancels out of the sway. The limit is 1.00%.' },
      { table: [['Counted', 'Ours', 'Ordinary'], [['First sum', {}], ['with roof pipes', cR], ['with every rack', cK], ['on the stricter reading', cS], ['pipes and racks', { ...cR, ...cK }], ['pipes, stricter', { ...cR, ...cS }], ['racks, stricter', { ...cK, ...cS }], ['all three', COUNTS.all]].map(([n_, c]) => { const x = compare(roofKg, wallKg, c); return [n_, `${x.ours.drift.toFixed(2)}%`, `${x.ordinary.drift.toFixed(2)}%`]; })] },
      { table: [['First sum, step by step', 'Ours', 'Ordinary'], [['Structure', `${t(M)} t`, `${t(H)} t`], ['Plant and a quarter of the racks', `${t(loadT())} t`, `${t(loadT())} t`], ['Sideways force', `${t(at1.ours.shear)} kN`, `${t(at1.ordinary.shear)} kN`], ['Sway of a storey', `${at1.ours.drift.toFixed(3)}%`, `${at1.ordinary.drift.toFixed(3)}%`], ['Shaking that reaches 1.00%', `${shakingAtLimit(at1.ours.drift).toFixed(2)} times design`, `${shakingAtLimit(at1.ordinary.drift).toFixed(2)} times design`]]] },
      { h: 'What the slider does', p: 'Sway grows in step with the shaking: twice the shaking gives twice the sway. That is how the sum in the model works. A real building past its limit would crack and soften, and sway more than this.' },
      { h: 'What is drawn and what is computed', p: `The weights and the largest sway of each building are computed. The rhythm of the shaking, the bend of the columns, the damage and how far the scales tip are drawn. Sway is drawn ${DRAWN} times larger, and very large sways are held back so the model stays in view. Every storey is drawn with the same sway.` });

    const names = building.names(), keep = ['soil', 'site', 'slab', 'trees', 'basalt', 'substation'];
    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: names.filter((k) => !keep.includes(k)) });
        const main = ui.button('', () => (mode === 'weigh' ? weighNext() : shake()), { kind: 'main' });
        const v = ui.verdict(), nums = ui.readouts({ a: ['Ours, on the scales', 't'], o: ['One ordinary shell', 't'] });
        const pick = ui.choice({ label: 'Two things to try', options: [['weigh', 'On the scales'], ['shake', 'On the shake table']], value: mode, onChange: setMode });
        const cnt = ui.choice({ label: 'What we count', options: [['first', 'First sum'], ['roof', 'Add roof pipes'], ['racks', 'Add every rack'], ['strict', 'Stricter rule'], ['all', 'All three']], value: 'first', onChange: (x) => { recount(x); shake(); } });
        const b = ui.bars({ title: 'Sway of one storey, share of its height', max: 5, limit: { value: LIMIT, text: 'limit 1.00%' }, rows: [{ id: 'a', name: 'Ours', value: 0, kind: 'ours' }, { id: 'o', name: 'Ordinary', value: 0 }] });
        const again = () => { if (U.ran) shake(); else { heal(); pose(); say(); } };
        const sl = ui.slider({ label: 'How hard the ground shakes', min: 10, max: 200, step: 10, value: shaking * 100, unit: '%', ends: ['a tremor', 'twice the design quake'], onInput: (x) => { shaking = x / 100; U.ran = calm ? U.ran : false; if (calm && U.ran) { still(); pose(); say(); } else { heal(); pose(); say(); } } });
        const tg = ui.toggle({ label: 'Our walls locked into a box', value: boxed, onChange: (x) => { boxed = x; sound.play('clunk'); again(); } });
        const grid_ = (...k) => { const d = ui.h('div', ...k); d.style.cssText = 'display:grid;gap:14px'; return d; };
        U = { main, v, nums, bars: b, pick, a: grid_(nums), b: grid_(cnt, b, sl, tg), scale: ui.note(''), ran: false };
        el.append(main, v, pick, U.a, U.b, U.scale);
        tags = { a: here.tag('Ours', V(), { solid: true }), o: here.tag('Ordinary', V(), { solid: true }), l: here.tag('Limit posts', V(AT[0] - ARM + 6.85, 5, AT[2] + 6.9), {}) };
        here.onClick(A.g, () => main.click()); here.onClick(O.g, () => main.click()); here.onClick(table, () => main.click()); spare.forEach((s) => here.onClick(s.g, () => main.click()));
        n = 0; lift.fill(1); tilt = vel = 0; recount('first'); setMode('weigh');
      },
      tick(dt) {
        dust.forEach((d) => { if (d.amount > 0 || d.visible) { d.visible = d.amount > 0.01; d.tick(dt); d.amount = Math.max(0, d.amount - dt * 0.28); } });
        if (calm) return;
        if (mode === 'weigh') {
          if (!n) { pose(); return; }
          const want = [n > 0, n > 1, n > 2, n > 0]; let moved = false;
          want.forEach((w, i) => { if (w && lift[i] > 0) { lift[i] = Math.max(0, lift[i] - dt * (i === 3 || !i ? 1.6 : 1.3)); moved = true; if (!lift[i]) { sound.play('thud'); } } });
          const goal = goalTilt(); if (!moved && Math.abs(goal - tilt) < 1e-4 && Math.abs(vel) < 1e-4) return;
          const was = tilt; vel += ((goal - tilt) * 26 - vel * 4.2) * dt; tilt += vel * dt; if (Math.sign(was) !== Math.sign(tilt) && was) sound.play('clunk');
          pose(); return;
        }
        if (clock < 0 && !(broke.a && broke.a < 1) && !(broke.o && broke.o < 1)) return;
        const x = now();
        if (clock >= 0) {
          clock += dt;
          for (const [k, d, lag] of [['a', x.ours.drift, 0.05], ['o', x.ordinary.drift, 0.16]]) {
            const s = quake(clock - lag) * d; peak[k] = Math.max(peak[k], Math.abs(s)); if (!broke[k] && Math.abs(s) > LIMIT) { crash(k); rest[k] = Math.sign(s) * Math.min(0.5, (d / 100) * DRAWN * 0.55); }
            const e = smooth((clock - 4) / (QUAKE_S - 4)); sway[k] = (s / 100) * DRAWN * (1 - (broke[k] ? 0.5 * e : 0)) + rest[k] * (broke[k] ? smooth(broke[k] * 0.6 + 0.4 * e) : 0);
            if (clock > QUAKE_S) sway[k] = rest[k];
          }
          if (clock > QUAKE_S + 0.2) clock = -1;
          say();
        }
        for (const k of ['a', 'o']) if (broke[k] && broke[k] < 1) { broke[k] = Math.min(1, broke[k] + dt * 0.55); damage(k, broke[k]); }
        pose();
      },
      exit() { heal(); U = null; tags = {}; },
    };
  },
};
