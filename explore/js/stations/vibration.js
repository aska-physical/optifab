import { STAGES, STEEL, TONES, level, along, pass, lateCopy, rings, dB } from '../models/vibration.js';

// A full-size slice of the plant yard and the hall, cut open, standing where the generators are.
const Z = 14.2, FRONT = 16, FLOOR = 6.1, MX = 45.4, CX = 39.5, CX2 = 30.5;
const NAMES = { springs: 'Ring springs', head: 'Column head', seat: 'Carbon seat' }, KEYS = Object.keys(NAMES);
const hood = [
  { h: 'How a soft mount stops a hum', p: 'Hold a weight on a rubber band. Move your hand slowly and the weight follows. Shake it fast and the weight stays still. Each break is tuned far below the machine’s hum: 4.5 Hz for the springs and 9.2 Hz for the seats, against tones of 29.5, 49, 60 and 120 Hz.' },
  { eq: 'T(f) = √( (1 + η²) ÷ (r² + η²) )\nr = 1 − (f ÷ fₙ)²\n\nT   share of the hum that gets through\nf   frequency of the hum, Hz\nfₙ  natural frequency of the mount, Hz\nη   loss factor: how much it damps' },
  { eq: 'rack = √ Σ ( a × T₁(f) × T₂(f) × 0.40 )²\n\na   strength of each tone, g\nT₁  ring springs: fₙ 4.5 Hz, η 0.16\nT₂  carbon seats: fₙ 9.2 Hz, η 0.12\n0.40  share that passes the column head' },
];

export default {
  id: 'vibration', zone: 'sense', el: ['S2', 'N3'], prio: 5,
  pin: [48, 4.5, 12], name: 'Quiet mounts', hook: 'Start the generator and watch a glass of water',
  title: 'The hum dies on the way to the racks',
  lede: 'Pumps and generators hum, and concrete carries a hum the way a table carries a tapping finger. Fast optical switches in the racks have to hold beams of light dead still, and a hum moves them. Three soft breaks between the machines and the racks stop it on the way.',
  get view() { const k = innerWidth <= 760 ? 2.05 : 1, y = k > 1 ? 7 : 5.2; return { pos: [40 + 5.5 * k, y + 6 * k, Z + 43 * k], target: [40, y, Z] }; },
  value: [
    { big: '18%', label: 'of the shaking the switches allow is what reaches them', was: 'Ordinary steel frame: 274 times the limit' },
    { big: '3 breaks', label: 'with no motors, sensors or power', was: 'The springs and the seats are enough without the third' },
  ],
  site: [
    { h: 'What you would install', p: 'Pumps and generators sit on heavy concrete bases, and each base sits on stacks of bronze-coloured steel rings. Black carbon pads go between the floor units and the columns. A collar at each column head is the third break. These soft pads and the tight ring on the [Column collar](#collar) page have not been fitted together in one column head yet.' },
    { h: 'What is different on the job', p: 'The breaks only work if nothing bridges them. One rigid pipe bracket, a bolt through a pad or a wedge left under a base lets the hum straight past. Pipes and cables to the machines need flexible connections.' },
    { h: 'Why it matters to the owner', p: 'By this sum the machines can stand next to the hall, so the pipes stay short and the racks stay quiet.' },
  ],
  hood,
  sure: [
    { h: 'No sensor watches this yet', p: 'The limit is set at 0.0005 g, but nobody has designed a sensor that measures it at the rack. On our list of parts this one is marked missing. Until it exists, the building could not tell you that a pad has been bridged.' },
    { h: 'What we are assuming', list: ['The four tones and their strengths are stated inputs. No machine has been chosen or measured.', 'The column head lets through 40% at every frequency. That is a stated figure.', 'Each break works on its own, and the hum travels one way along a simple path. In a real frame they affect each other.', 'The floor sits on soft pads here. That changes how the building stands up in an earthquake, and the [Light frame](#frame) sums do not show that they allow for it.', 'The 0.0005 g limit comes from a switch maker’s figure.', 'The ordinary frame is a stated case too, and an unlucky one. It sways most easily at 26 Hz, close to the 29.5 Hz tone, and nearly all of its 0.137 g comes from that. Without that one tone it would pass 0.0035 g, still 7 times the limit.'] },
    { h: 'What would prove us wrong', p: 'Put a machine on one real base and measure the floor beside it. If more than about 5.6 times as much hum gets through as the model says, the racks are past their limit.' },
  ],
  sources: [['aska-physical/funi-frame', 'results/certificate.json', 'levels at the rack (domain 3)'], ['aska-physical/funi-frame', 'verify.py', '_th and solve_vibration_cascade, copied line for line here'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 10, how late a loop may be'], ['aska-physical/optifab', 'docs/STRUCTURE.md', 'element N3, the missing sensor']],

  setup({ kit, ui, sound, facts, done, building, calm }) {
    const { THREE, V, own, mat, box, cyl, group, slabShape, many, pipe, person, clamp, smooth, lerp } = kit;
    const F = facts.frame.domain_3_broadband_vibration_cascade, limit = F.oem_switch_limit_g_rms, L = facts.campus.loop_timing;
    const g = group();

    // ------------------------------------------------------------ ground and machines
    const deep = 3.6, slab = group(box(24.6, 0.42, deep, 'slab', 40.3, 0, Z), box(24.6, 0.1, 0.04, 'concreteDark', 40.3, 0.12, FRONT + 0.005));
    g.add(slab);
    /** A stack of conical steel rings, seen from the side as alternating bands. */
    const ringStack = (spots) => { const n = 6, h = 0.5, a = group(many(new THREE.CylinderGeometry(0.27, 0.23, h / n, 24), 'memory', spots.length * n, (i, d) => { const k = i % n; d.position.set(spots[(i / n) | 0][0], (k + 0.5) * (h / n), spots[(i / n) | 0][1]); d.rotation.x = k % 2 ? Math.PI : 0; }), many(new THREE.CylinderGeometry(0.17, 0.17, h, 14), 'steel', spots.length, (i, d) => d.position.set(spots[i][0], h / 2, spots[i][1])), many(new THREE.CylinderGeometry(0.33, 0.33, 0.04, 24), 'carbon', spots.length, (i, d) => d.position.set(spots[i][0], 0.02, spots[i][1]))); return a; };
    const blocks = (spots) => group(many(new THREE.BoxGeometry(0.5, 0.5, 0.5), 'steel', spots.length, (i, d) => d.position.set(spots[i][0], 0.25, spots[i][1])), many(new THREE.CylinderGeometry(0.05, 0.05, 0.1, 6), 'carbon', spots.length * 2, (i, d) => { const s = spots[i >> 1]; d.position.set(s[0] + (i % 2 ? 0.34 : -0.34), 0.06, s[1] + 0.12); }), many(new THREE.BoxGeometry(0.9, 0.05, 0.5), 'steel', spots.length, (i, d) => d.position.set(spots[i][0], 0.03, spots[i][1])));
    const pads = (spots) => group(many(new THREE.BoxGeometry(0.62, 0.2, 0.62), 'carbon', spots.length, (i, d) => d.position.set(spots[i][0], 0.1, spots[i][1])), many(new THREE.BoxGeometry(0.62, 0.28, 0.62), 'steel', spots.length, (i, d) => d.position.set(spots[i][0], 0.36, spots[i][1])));
    const at = [[-2.3, 1.05], [0, 1.05], [2.3, 1.05], [-2.3, -1.05], [0, -1.05], [2.3, -1.05]].map(([x, z]) => [MX + x, Z + z]).concat([[50.1, Z + 1.05], [51.7, Z + 1.05], [50.1, Z - 0.3], [51.7, Z - 0.3]]);
    const under = { on: ringStack(at), off: blocks(at), steel: pads(at) }; for (const u of Object.values(under)) { u.position.y = 0.42; g.add(u); }

    // An open generator set: radiator, engine, flywheel, alternator, on one heavy base
    const spin = [], rot = (o) => { spin.push(o); return o; }, lie = (r, l, m, x, y, z = 0, seg = 28) => { const o = cyl(r, l, m, 0, 0, 0, r, seg); o.geometry.rotateZ(Math.PI / 2); o.position.set(x, y, z); return o; };
    const fanBlades = rot(group(many(new THREE.BoxGeometry(0.05, 0.62, 0.2), 'white', 6, (i, d) => { const a = (i * Math.PI) / 3; d.position.set(0, Math.cos(a) * 0.36, Math.sin(a) * 0.36); d.rotation.set(a, 0, 0); }), lie(0.1, 0.12, 'carbon', 0, 0)));
    fanBlades.position.set(-1.72, 1.55, 0);
    const wheel = rot(group(lie(0.62, 0.16, 'carbon', 0, 0), many(new THREE.CylinderGeometry(0.07, 0.07, 0.19, 10).rotateZ(Math.PI / 2), 'white', 6, (i, d) => d.position.set(0, Math.cos(i * 1.047) * 0.42, Math.sin(i * 1.047) * 0.42)))); wheel.position.set(0.98, 1.3, 0);
    const engine = 'hivis';
    const gen = group(box(5.7, 0.46, 2.7, 'concrete', 0, 0), box(5.4, 0.2, 1.3, 'carbon', 0, 0.46),
      box(0.34, 1.75, 1.75, 'carbon', -2.45, 0.68), box(0.42, 0.14, 1.85, 'steel', -2.45, 2.38), many(new THREE.BoxGeometry(0.02, 1.55, 0.04), 'galv', 15, (i, d) => d.position.set(-2.27, 1.55, -0.74 + i * 0.106)),
      box(2.25, 0.75, 0.95, engine, -0.42, 0.72), box(2.15, 0.5, 0.72, engine, -0.42, 1.47), many(new THREE.BoxGeometry(0.28, 0.2, 0.6), 'carbon', 6, (i, d) => d.position.set(-1.28 + i * 0.345, 2.06, 0)), many(new THREE.CylinderGeometry(0.075, 0.075, 0.5, 10).rotateX(1.1), 'steel', 6, (i, d) => d.position.set(-1.28 + i * 0.345, 1.75, 0.5)), lie(0.1, 2.2, 'steel', -0.42, 1.62, 0.72, 14), box(1.7, 0.3, 0.7, 'carbon', -0.42, 0.62, 0.08),
      lie(0.13, 0.34, 'galv', -0.95, 1.05, 0.55, 14), lie(0.13, 0.34, 'galv', -0.3, 1.05, 0.55, 14),
      lie(0.68, 1.35, 'cold', 1.86, 1.35), lie(0.6, 0.16, 'steel', 2.6, 1.35), many(new THREE.TorusGeometry(0.685, 0.025, 6, 30).rotateY(Math.PI / 2), 'carbon', 5, (i, d) => d.position.set(1.35 + i * 0.24, 1.35, 0)), box(0.6, 0.45, 0.55, 'steel', 1.86, 1.98), box(0.9, 0.3, 0.9, 'carbon', 1.86, 0.55),
      pipe([[0.6, 1.62, 0.72], [0.6, 2.75, 0.4], [0.6, 3.5, 0.4]], 0.11, 'steel', 14), lie(0.24, 1.2, 'galv', 0.35, 2.9, -0.25, 20), fanBlades, wheel);
    const shaft = rot(group(lie(0.17, 0.36, 'steel', 0, 0), box(0.06, 0.42, 0.06, 'hot', 0, -0.21), box(0.06, 0.06, 0.42, 'hot', 0, -0.03))); shaft.position.set(-0.1, 1.02, 0);
    const pump = group(box(2.5, 0.46, 2.1, 'concrete', 0, 0), box(2.2, 0.14, 0.9, 'carbon', 0, 0.46), lie(0.36, 0.95, 'steel', 0.6, 1.02), many(new THREE.BoxGeometry(0.85, 0.05, 0.82), 'steel', 5, (i, d) => { d.position.set(0.6, 1.02, 0); d.rotation.x = i * 0.63; }), lie(0.46, 0.4, 'cold', -0.55, 1.02), lie(0.2, 0.5, 'cold', -0.95, 1.02), cyl(0.17, 1.1, 'cold', -0.55, 1.35, 0), cyl(0.27, 0.07, 'steel', -0.55, 1.9, 0), box(0.5, 0.4, 0.4, 'cold', -0.55, 0.52, 0), box(0.6, 0.4, 0.4, 'carbon', 0.6, 0.52, 0), shaft);
    const bases = [gen, pump]; gen.position.set(MX, 0.92, Z); pump.position.set(50.9, 0.92, Z + 0.38); g.add(gen, pump);

    // -------------------------------------------------------------- columns and floor
    const zs = [FRONT - 0.42, Z - 1.35], cols = [CX, CX2].flatMap((x) => zs.map((z) => [x, z])), four = (geo, m, y, dz = 0) => many(geo, m, 4, (i, d) => d.position.set(cols[i][0], y, cols[i][1] + dz));
    const B = (w, h, d) => new THREE.BoxGeometry(w, h, d);
    const HEAD = 4.35, SEAT = 5.12, under2 = 5.62; // bottoms of the head break, the seat and the floor units
    const cap = new THREE.CylinderGeometry(0.92, 0.42, 0.5, 4).rotateY(Math.PI / 4);
    const conc = group(four(B(0.6, 3.5, 0.6), 'concrete', 0.42 + 1.75), four(cap, 'concrete', 4.1), four(B(1.3, 0.24, 0.8), 'concrete', 4.99));
    const head = { on: group(four(B(1.16, 0.1, 0.72), 'memory', HEAD + 0.05), four(B(1.2, 0.09, 0.76), 'carbon', HEAD + 0.15), four(B(1.16, 0.1, 0.72), 'memory', HEAD + 0.25), four(B(1.2, 0.09, 0.76), 'carbon', HEAD + 0.35), four(B(1.16, 0.12, 0.72), 'memory', HEAD + 0.46)), off: four(B(1.16, 0.52, 0.72), 'concreteDark', HEAD + 0.26) };
    const seatOn = group(); for (let i = 0; i < 5; i++) seatOn.add(four(B(1.06 - (i % 2) * 0.1, 0.1, 0.7 - (i % 2) * 0.06), i % 2 ? 'galv' : 'carbon', SEAT + 0.05 + i * 0.1));
    const seat = { on: seatOn, off: four(B(1.0, 0.5, 0.66), 'concreteDark', SEAT + 0.25) };
    // Arched floor units, as in the building
    const span = 9, rib = [[-1.1, 0.38], [-1.1, 0.02], [-0.45, 0]]; for (let i = 0; i <= 26; i++) { const u = i / 26; rib.push([0.45 + u * (span - 0.9), 0.3 * (1 - (2 * u - 1) ** 2)]); } rib.push([span + 0.45, 0], [span + 1.1, 0.02], [span + 1.1, 0.38]);
    const oct = (x) => Array.from({ length: 8 }, (_, i) => { const a = Math.PI / 8 + (i * Math.PI) / 4; return [x + 0.09 * Math.cos(a), 0.2 + 0.09 * Math.sin(a)]; });
    const ribs = many(slabShape(rib, 0.14, 'concrete', [oct(1.2), oct(7.8)]).geometry, 'concrete', 5, (i, d) => d.position.set(CX2, under2, Z - 1.72 + i * 0.845));
    const arch = group(ribs, box(span + 2.2, 0.1, deep, 'slab', 35, FLOOR - 0.1, Z), box(span - 0.3, 0.035, 0.1, 'carbon', 35, under2 + 0.005, FRONT - 0.14), box(span - 0.3, 0.02, 0.16, 'memory', 35, under2 - 0.02, FRONT - 0.14));
    // The ordinary way: rolled steel columns and beams, bolted straight together
    const H = (h, m, y) => group(four(B(0.5, h, 0.05), m, y, 0.22), four(B(0.5, h, 0.05), m, y, -0.22), four(B(0.05, h, 0.42), m, y));
    const steelM = mat(0x8794a0), steel = group(H(5.1, steelM, 0.42 + 2.55), four(B(0.9, 0.06, 0.8), steelM, 0.46), four(B(0.7, 0.05, 0.7), steelM, 5.5),
      many(B(span + 2, 0.05, 0.3), steelM, 4, (i, d) => d.position.set(35, i < 2 ? 5.56 : 5.9, zs[i % 2])), many(B(span + 2, 0.32, 0.05), steelM, 2, (i, d) => d.position.set(35, 5.73, zs[i])), many(B(0.12, 0.3, 3), steelM, 8, (i, d) => d.position.set(30.6 + i * 1.26, 5.74, Z)),
      box(span + 2.2, 0.17, deep, 'concreteDark', 35, FLOOR - 0.17, Z), many(new THREE.CylinderGeometry(0.04, 0.04, 0.08, 6), 'carbon', 16, (i, d) => d.position.set((i < 8 ? CX : CX2) + (i % 2 ? 0.16 : -0.16), 0.52 + (i % 4 < 2 ? 0 : 5), zs[(i >> 2) % 2] + 0.33)));
    g.add(conc, head.on, head.off, seat.on, seat.off, arch, steel);

    // ----------------------------------------------------- racks, glass, laser and target
    const top = group(); top.position.y = FLOOR; g.add(top);
    const rm = building.rackMats, rack = new THREE.InstancedMesh(new THREE.BoxGeometry(1.15, 2.35, 1.2), [rm.side, rm.side, rm.side, rm.side, rm.face, rm.face], 2); [34.2, 35.42].forEach((x, i) => rack.setMatrixAt(i, new THREE.Matrix4().makeTranslation(x, 1.175, Z))); rack.castShadow = rack.receiveShadow = true;
    const lamp = own('good', { glow: 0.9 }), beamM = own(0xff2a2a, { basic: true, opacity: 0.75 });
    top.add(rack, box(2.36, 0.09, 1.22, lamp, 34.81, 2.36, Z), box(0.6, 0.24, 0.3, 'carbon', 34.0, 2.45, Z + 0.2), box(0.12, 0.12, 0.12, 'bad', 33.68, 2.51, Z + 0.2));
    const muzzle = V(33.62, FLOOR + 2.57, Z + 0.2), eye = V(28.7, 9.0, 11.9), aim = muzzle.clone().sub(eye).normalize(), R = 2.05, STEPS = 4.4;
    const board = group(cyl(0.09, 7.4, 'steel', 0, -9.0, -0.12), box(0.9, 0.14, 0.9, 'concrete', 0, -9.0, -0.12)); const disc = (r, m, z) => { const o = new THREE.Mesh(new THREE.CircleGeometry(r, 56), mat(m)); o.position.z = z; o.receiveShadow = true; return o; };
    const back = new THREE.Mesh(new THREE.CylinderGeometry(R + 0.07, R + 0.07, 0.1, 56).rotateX(Math.PI / 2), mat('carbon')); back.position.z = -0.055; back.castShadow = true;
    board.add(back, disc(R, 'white', 0), disc((R * 4) / STEPS, 0xf6c9c4, 0.006), disc((R * 3) / STEPS, 'white', 0.012), disc((R * 2) / STEPS, 0xf6c9c4, 0.018), disc((R * 1) / STEPS, 'good', 0.024));
    board.position.copy(eye); board.rotation.y = Math.atan2(aim.x, aim.z); g.add(board);
    const N = 90, scrib = new THREE.InstancedMesh(new THREE.CircleGeometry(0.075, 12), own(0xd30000, { basic: true }), N), dm = new THREE.Object3D(); scrib.frustumCulled = false; board.add(scrib);
    const beam = new THREE.Mesh(new THREE.CylinderGeometry(0.022, 0.022, 1, 8), beamM); g.add(beam); const spot = V(), Y = V(0, 1, 0), dir = V();
    // Pointers from the labels to the parts
    const lead = (x, y, a, b) => pipe([[x, y, FRONT], [a, b, FRONT]], 0.025, 'carbon', 6); g.add(lead(42.85, 0.68, 41.4, 0.68), lead(CX + 0.6, 4.6, CX + 2.3, 4.3), lead(CX2 + 0.55, 5.35, CX2 + 2.6, 4.5));
    // The glass, far larger than life so it can be seen
    const GX = 38.1, gl = group(cyl(0.52, 0.09, 'white', 0, 0, 0, 0.52, 36)), RAD = 0.43, LEVEL = 0.92; gl.position.set(GX, 0, Z + 0.55); gl.scale.setScalar(1.45); top.add(gl);
    const glassM = own(0xd7f0f8, { opacity: 0.3, roughness: 0.05, side: THREE.DoubleSide }), wall = new THREE.Mesh(new THREE.CylinderGeometry(0.5, 0.45, 1.3, 40, 1, true), glassM); wall.position.y = 0.74; wall.renderOrder = 3; const rim = new THREE.Mesh(new THREE.TorusGeometry(0.5, 0.018, 8, 40).rotateX(Math.PI / 2), mat('glass')); rim.position.y = 1.39; gl.add(wall, rim);
    const waterM = own(0x2f9fe0, { roughness: 0.12, side: THREE.DoubleSide }), side = new THREE.Mesh(new THREE.CylinderGeometry(RAD + 0.03, RAD, 1, 36, 1, true).translate(0, 0.5, 0), waterM), surf = new THREE.Mesh(new THREE.RingGeometry(0.001, RAD + 0.03, 36, 9).rotateX(-Math.PI / 2), own(0x6cc4f2, { roughness: 0.1, side: THREE.DoubleSide })); side.position.y = 0.1; surf.position.y = 0.1; gl.add(side, surf);
    const drops = many(new THREE.SphereGeometry(0.045, 8, 6), 0x2f9fe0, 14, () => {}); drops.frustumCulled = false; gl.add(drops);
    top.add(person(37.0 - 4.9, 0, Z + 0.7, 0.7));

    // ------------------------------------------------------------ the path of the hum
    const zf = FRONT + 0.12, P = [[MX, 1.75], [MX, 0.95, 'springs'], [MX, 0.21], [CX, 0.21], [CX, 4.2], [CX, 4.62, 'head'], [CX, 5.35, 'seat'], [CX, 5.93], [35.4, 5.93], [35.4, 7.1]];
    const seg = []; let len = 0; const cut = {}; for (let i = 1; i < P.length; i++) { const d = Math.hypot(P[i][0] - P[i - 1][0], P[i][1] - P[i - 1][1]); seg.push([len, d]); len += d; if (P[i][2]) cut[P[i][2]] = len; }
    const NB = 64, beads = new THREE.InstancedMesh(new THREE.SphereGeometry(1, 14, 10), own(0xffffff, { basic: true }), NB), cBad = new THREE.Color(kit.C.hot), cOk = new THREE.Color(kit.C.good); beads.frustumCulled = false; g.add(beads);
    for (let i = 0; i < NB; i++) beads.setColorAt(i, cBad);
    const point = (s, o) => { let i = 0; while (i < seg.length - 1 && s > seg[i][0] + seg[i][1]) i++; const u = (s - seg[i][0]) / seg[i][1]; return o.set(lerp(P[i][0], P[i + 1][0], u), lerp(P[i][1], P[i + 1][1], u), zf); };

    // -------------------------------------------------------------------------- state
    const on = { springs: true, head: true, seat: true }; let kind = 'ours', run = false, rough = 1, power = 0, T = 0, U = null, tags = {};
    const chain = () => (kind === 'steel' ? [STEEL.pads, STEEL.frame, STEEL.joint] : KEYS.map((k) => (on[k] ? STAGES[k] : { pass: 1 })));
    let lv = [0, 0, 0, 0], shares = [1, 1, 1, 1];
    const gs = (x) => (x >= 0.1 ? x.toFixed(3) : x >= 0.0001 ? String(+x.toPrecision(2)) : x.toFixed(5)), times = (x) => (x / limit >= 10 ? ui.fmt(x / limit) : (x / limit).toFixed(1));

    function dress() {
      const s = kind === 'steel'; under.on.visible = !s && on.springs; under.off.visible = !s && !on.springs; under.steel.visible = s;
      head.on.visible = !s && on.head; head.off.visible = !s && !on.head; seat.on.visible = !s && on.seat; seat.off.visible = !s && !on.seat; conc.visible = arch.visible = !s; steel.visible = s;
      const c = chain(); lv = along(c, rough); shares = TONES.map(([f, a]) => a * c.reduce((q, z) => q * pass(z, f), 1)); const sum = shares.reduce((a, b) => a + b); shares = shares.map((x) => x / sum);
    }
    const wob = (t, k) => shares.reduce((s, w, i) => s + w * Math.sin(t * TONES[i][0] * 0.12 + i * 2.1 + k * (1.3 + i * 0.4)), 0);
    /** Draw the moment: dot, water, pulses and machines. */
    function draw() {
      const G = lv[3], ring = rings(G, limit) * power, reach = clamp(ring / STEPS) * R;
      for (let i = 0; i < N; i++) { const t = T - i * 0.03, x = wob(t, 0) * reach, y = wob(t * 1.07, 1) * reach; dm.position.set(x, y, 0.03 + (N - i) * 0.0002); dm.rotation.set(0, 0, 0); dm.scale.setScalar(i ? (reach > 0.02 ? 0.55 * (1 - i / N) + 0.12 : 0.001) : 1.15); dm.updateMatrix(); scrib.setMatrixAt(i, dm.matrix); if (!i) spot.set(x, y, 0.04); }
      scrib.instanceMatrix.needsUpdate = true; board.updateMatrixWorld(); board.localToWorld(spot);
      dir.copy(spot).sub(muzzle); beam.scale.y = dir.length(); beam.position.copy(muzzle).addScaledVector(dir, 0.5); beam.quaternion.setFromUnitVectors(Y, dir.normalize());
      // Water: rings on the surface, then waves, then splashes
      const A = 0.2 * smooth(clamp((ring - 0.6) / 3)) , big = clamp((ring - 2.6) / 0.9), wave = (x, z) => { const r = Math.hypot(x, z); return A * (Math.cos(r * 24 - T * 9) * (1 - big * 0.55) * 0.75 * (1 - r * 0.6) + big * (Math.sin(x * 7 + T * 6.1) * 0.7 + Math.cos(z * 9 - T * 7.3) * 0.5)); };
      const p = surf.geometry.attributes.position; for (let i = 0; i < p.count; i++) p.setY(i, LEVEL + wave(p.getX(i), p.getZ(i))); p.needsUpdate = true; surf.geometry.computeVertexNormals();
      const q = side.geometry.attributes.position; for (let i = 0; i < 37; i++) q.setY(i, LEVEL + wave(q.getX(i), q.getZ(i))); q.needsUpdate = true;
      for (let i = 0; i < 14; i++) { const u = (T * 1.1 + i / 14) % 1, a = i * 2.4, v = 0.25 + (i % 5) * 0.12; dm.position.set(Math.cos(a) * v * (0.4 + u * 1.5), LEVEL + 0.15 + 3.2 * u * (1.05 - u) * (0.6 + (i % 3) * 0.3) - u * u * 0.8, Math.sin(a) * v * (0.4 + u * 1.5)); dm.scale.setScalar(big > 0.3 ? big * (0.7 + (i % 3) * 0.3) : 0.001); dm.updateMatrix(); drops.setMatrixAt(i, dm.matrix); } drops.instanceMatrix.needsUpdate = true;
      // Pulses: size and colour follow the level after each break
      for (let i = 0; i < NB; i++) {
        const s = ((i / NB + T * 0.07) % 1) * len, k = s < cut.springs ? 0 : s < cut.head ? 1 : s < cut.seat ? 2 : 3, r = rings(lv[k], limit);
        point(s, dm.position); dm.rotation.set(0, 0, 0); dm.scale.setScalar(power * (0.028 + 0.036 * r) * (0.8 + 0.35 * Math.sin(i * 1.7 + T * 5))); dm.updateMatrix(); beads.setMatrixAt(i, dm.matrix); beads.setColorAt(i, lv[k] > limit ? cBad : cOk);
      }
      beads.visible = power > 0.01; beads.instanceMatrix.needsUpdate = true; beads.instanceColor.needsUpdate = true;
      const j = calm ? 0 : power * 0.022 * Math.min(2.2, 0.8 + rough * 0.15); bases.forEach((b, i) => { b.position.y = 0.92 + (run || power > 0.01 ? j * Math.sin(T * 41 + i) : 0); b.rotation.z = j * 0.12 * Math.sin(T * 33 + i * 2); });
      const shakeTop = calm ? 0 : clamp((ring - 2) / 2) * 0.03; rack.position.x = shakeTop * Math.sin(T * 47); 
      const bad = run && G > limit; lamp.color.set(bad ? kit.C.bad : kit.C.good); lamp.emissive.copy(lamp.color); lamp.emissiveIntensity = bad && !calm ? 0.7 + 0.6 * Math.sin(T * 10) : 0.9;
    }
    function say() {
      if (!U) return; const G = lv[3], bad = G > limit, s = kind === 'steel', off = KEYS.filter((k) => !on[k]), st = level(Object.values(STEEL), rough), log = (x) => Math.max(0, Math.log10(x / 1e-5));
      U.go.label(run ? 'Stop the machines' : 'Start the machines');
      U.bars.set('now', run ? log(G) : 0, run ? `${gs(G)} g` : 'off'); U.bars.set('steel', run ? log(st) : 0, run ? `${gs(st)} g` : 'off');
      U.kind.set(kind); KEYS.forEach((k) => { U.t[k].set(on[k]); U.t[k].disabled = s; U.t[k].style.opacity = s ? 0.45 : ''; });
      tags.rack.text(run ? `At the rack: ${gs(G)} g` : 'Optical switches'); tags.rack.el.className = !run ? 'tag' : bad ? 'tag bad' : 'tag ok';
      for (const k of KEYS) { tags[k].text(s ? { springs: 'Rubber pads', head: 'Bolted steel', seat: 'Bolted joint' }[k] : on[k] ? NAMES[k] : { springs: 'Bolted down', head: 'Solid head', seat: 'Solid seat' }[k]); tags[k].el.className = `tag${s || on[k] ? '' : ' bad'}`; }
      if (!run) U.v.say('idle', 'All quiet. The laser sits still on the target and the water is flat.');
      else if (s) U.v.say('bad', `In an ordinary steel frame ${gs(G)} g reaches the rack. The switches allow ${limit} g, so this is ${times(G)} times the limit.`, 'Far too rough');
      else if (bad && !off.length) U.v.say('bad', `These machines shake ${rough} times harder than planned. Even with all three breaks, ${times(G)} times the limit gets through.`, 'Too much for ours');
      else if (bad) U.v.say('bad', `With ${off.length === 3 ? 'all three breaks' : off.map((k) => ({ springs: 'the springs', head: 'the column head', seat: 'the seat' }[k])).join(' and ')} solid, the rack feels ${times(G)} times what its switches allow.`, 'The hum gets through');
      else U.v.say('ok', `${gs(G)} g reaches the rack, ${ui.fmt((G / limit) * 100)}% of what its switches allow.${off.length ? ' The other two breaks are enough without it.' : ' Now switch off a break, or try ordinary steel.'}`, off.length ? 'Still quiet' : 'Quiet');
    }
    function refresh() { dress(); if (calm) power = run ? 1 : 0; draw(); say(); if (run && (kind === 'steel' || rough > 1 || KEYS.some((k) => !on[k]))) done('vibration'); }
    const flip = (k, v = !on[k]) => { if (kind === 'steel') return; on[k] = v; sound.play('clunk'); refresh(); };
    dress(); draw();

    // How it works: curves and the table for the powered alternative
    const fs = Array.from({ length: 130 }, (_, i) => i + 1), curve = (z) => fs.map((f) => [f, dB(z.reduce((q, s) => q * pass(s, f), 1))]), S = STAGES;
    const tones = L.plant_tones, n = (v) => v.toFixed(2);
    hood.splice(3, Infinity,
      ui.chart({ title: 'How much of a hum gets through, dB', height: 200, x: { min: 1, max: 130, label: 'frequency of the hum, Hz', unit: 'Hz', ticks: [1, 29.5, 49, 60, 120], fmt: String }, y: { min: -120, max: 60, unit: 'dB', ticks: [-120, -60, 0, 60] }, limit: { y: 0, text: 'nothing stopped' }, series: [{ name: 'Ordinary steel', kind: 'other', pts: curve(Object.values(STEEL)) }, { name: 'All three breaks', kind: 'ours', pts: curve(Object.values(S)) }], alt: 'Transmission against frequency. Both amplify very slow shaking. At the four plant tones the three breaks pass far less than ordinary steel.' }),
      { h: 'Reading the curve', p: 'Every 20 dB down is ten times less. The four marked frequencies are the plant’s tones. Near its own natural frequency a soft mount makes shaking **worse**, so a machine that ran slowly, near 270 turns a minute (4.5 Hz), would be a poor match for these springs. The ring springs and the seats lose energy inside their own material instead of in an oil damper. Oil dampers stiffen as the hum gets faster, and let more of it past.' },
      { h: 'Each break, one at a time', p: 'From the same formula, with a break that is switched off letting everything through. The ordinary frame has no soft break, and its own 26 Hz sits close to the 29.5 Hz tone.' },
      { table: [['Breaks working', 'At the rack', 'Times the limit'], [['none', []], ['springs', ['springs']], ['springs, head', ['springs', 'head']], ['head, seat', ['head', 'seat']], ['springs, seat', ['springs', 'seat']], ['all three', KEYS]].map(([t, ks]) => { const x = level(ks.map((k) => S[k])); return [t, `${gs(x)} g`, x / limit < 1 ? n(x / limit) : times(x)]; }).concat([['ordinary steel', `${gs(level(Object.values(STEEL)))} g`, times(level(Object.values(STEEL)))]])] },
      { h: 'Why we do not cancel it with anti-noise', p: `Headphones cancel noise by playing an equal and opposite copy. A floor could be driven the same way, but the copy must arrive on time. A copy that is late by τ leaves 2·|sin(π f τ)| of the hum. With a delay of ${L.slow_latency_ms} ms, ${L.tones_amplified_slow} of the 4 tones come out **stronger** than before. At ${L.fast_latency_ms} ms all four get weaker. The three soft breaks already hold the rack at ${Math.round(F.oem_utilization_pct)}% of its limit with no power at all, so the building does not need it.` },
      ui.chart({ title: 'What a late copy leaves behind', x: { min: 1, max: 130, label: 'frequency of the hum, Hz', unit: 'Hz', ticks: [1, 29.5, 49, 60, 120], fmt: String }, y: { min: 0, max: 2, unit: 'of the hum', ticks: [0, 1, 2] }, limit: { y: 1, text: '' }, series: [{ name: `${L.slow_latency_ms} ms late`, kind: 'hot', pts: fs.map((f) => [f, lateCopy(f, L.slow_latency_ms / 1000)]), labelAt: 0.2 }, { name: `${L.fast_latency_ms} ms late`, kind: 'ours', pts: fs.map((f) => [f, lateCopy(f, L.fast_latency_ms / 1000)]) }], alt: 'Above one, the anti-noise makes things worse. Fifteen milliseconds is worse at three of the four tones.' }),
      { table: [['Tone', `Left at ${L.slow_latency_ms} ms`, `Left at ${L.fast_latency_ms} ms`], tones.map((t) => [`${t.tone_Hz} Hz`, `${n(t.residual_slow)} ×`, `${n(t.residual_fast)} ×`])] },
      { h: 'What is drawn and what is computed', p: 'The g figures are computed live from the formula. The dot, the water and the pulses follow them on a scale where each step is ten times more, slowed down so you can see them. The glass is drawn many times life size and the soft layers are drawn thicker than they would be. The order of the breaks along the path does not change the result.' });

    return {
      group: g,
      enter(here, el) {
        building.isolate({ hide: ['trees', 'people', 'plinths', 'pcm', 'yardpipes', 'wells', 'chiller', 'basalt', 'truck'] });
        const go = ui.button('Start the machines', () => { run = !run; sound.play(run ? 'clunk' : 'tick'); if (run && sound.on) sound.roar(-16, 260); else sound.hush(); refresh(); }, { kind: 'main' });
        const t = Object.fromEntries(KEYS.map((k) => [k, ui.toggle({ label: { springs: 'Ring springs under the machines', head: 'Break at the column head', seat: 'Carbon seats under the floor' }[k], value: on[k], onChange: (v) => flip(k, v) })]));
        const wrap = ui.h('div', { role: 'group', 'aria-label': 'The three breaks' }, Object.values(t)), v = ui.verdict();
        const bars = ui.bars({ title: 'Shaking at the rack', max: 5, limit: { value: Math.log10(limit / 1e-5), text: `limit ${limit} g` }, rows: [{ id: 'now', name: 'This building', value: 0, kind: 'ours' }, { id: 'steel', name: 'Ordinary steel', value: 0 }] });
        const kd = ui.choice({ label: 'Which building', options: [['ours', 'Ours'], ['steel', 'Ordinary steel']], value: kind, onChange: (x) => { kind = x; sound.play('clunk'); refresh(); } });
        const sl = ui.slider({ label: 'How rough the machines run', min: 1, max: 10, step: 1, value: rough, format: (x) => (x === 1 ? 'as planned' : `${x} times`), onInput: (x) => { rough = x; refresh(); } });
        U = { go, v, bars, kind: kd, t };
        el.append(go, v, kd, wrap, sl, bars, ui.note('Each fifth of the bar, and each ring on the target, is ten times more shaking. Green is inside the limit. The glass is drawn much larger than life.'));
        tags = { springs: here.tag('', V(41.4, 0.68, FRONT)), head: here.tag('', V(CX + 2.3, 4.3, FRONT), { prio: 1 }), seat: here.tag('', V(CX2 + 2.6, 4.5, FRONT), { prio: 1 }), rack: here.tag('', V(35.2, FLOOR + 3.0, Z), { solid: true, prio: 3 }), mac: here.tag('Generator and pump', V(MX + 1.4, 4.6, Z)) };
        here.onClick(gen, () => go.click()); here.onClick(pump, () => go.click());
        for (const [k, list] of [['springs', [under.on, under.off]], ['head', [head.on, head.off]], ['seat', [seat.on, seat.off]]]) list.forEach((o) => here.onClick(o, () => flip(k)));
        run = false; power = 0; kind = 'ours'; rough = 1; KEYS.forEach((k) => (on[k] = true)); refresh();
      },
      tick(dt) {
        if (calm) return;
        const goal = run ? 1 : 0; if (!goal && power < 0.004) { if (power) { power = 0; draw(); } return; }
        power = goal > power ? Math.min(1, power + dt * 1.1) : Math.max(0, power - dt * 1.4); T += dt; spin.forEach((o) => (o.rotation.x += dt * 13 * power)); draw();
      },
      exit() { run = false; power = 0; U = null; tags = {}; },
    };
  },
};
