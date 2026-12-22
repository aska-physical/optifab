import { CHECKS, B, combined, minors, smallest, lambda, failsAt, elbow } from '../models/workshop.js';
import { Q } from '../models/network.js';
import { chart, fmt } from '../ui.js';

const AT = [-47, 0.2, 6], ISSUES = 'https://github.com/aska-physical/optifab/issues';
const HALF = Q(1, 2), NONE = Q(0), at3 = (t) => Q(Math.round(t * 1000), 1000);
const small = () => innerWidth <= 760;
const look = (t, off, wide = 2) => { const k = small() ? wide : 1; return { pos: [t[0] + off[0] * k, t[1] + off[1] * k, t[2] + off[2] * k], target: t, fov: 30, time: 1.4 }; };
const VIEWS = {
  arm: () => look([AT[0] - (small() ? 3.1 : 2.75), small() ? 2.9 : 2.1, AT[2]], [3.2, 4.4, 15.5], 2.15),
  pair: () => look([AT[0] + (small() ? 4.7 : 5.35), small() ? 2.2 : 1.6, AT[2] + 0.4], [1.6, 2.2, 12.6], 2.15),
  board: () => look([AT[0], 2.35, AT[2] - 2], [1.2, 1.5, 13.2], 2.35),
};

// The curve under "How it works", with a dot at the slider
let dot = null, dotAt = 0.2;
function curve() {
  const line = (eta) => Array.from({ length: 51 }, (_, i) => [i / 50, lambda(Q(i, 50), eta)]);
  return (dot = chart({ title: 'Smallest eigenvalue as the link gets stronger', x: { min: 0, max: 1, label: 'Coupling τ', unit: '', ticks: [0, 0.25, 0.5, 0.75, 1], fmt: (v) => fmt(v, 2) }, y: { min: -0.15, max: 0.25, unit: '', ticks: [-0.1, 0, 0.1, 0.2], fmt: (v) => fmt(v, 2) }, limit: { y: 0, text: '' }, series: [{ name: 'As they are', kind: 'hot', pts: line(NONE), labelAt: 0.96 }, { name: 'Calibrated', kind: 'ours', pts: line(HALF), labelAt: 0.96 }] }).at(dotAt));
}

export default {
  id: 'workshop', zone: 'point', el: ['F1', 'M4', 'N3', 'N4', 'K2'], prio: 6,
  pin: [-47, 7, 6], name: 'Unfinished', hook: 'See what is still missing, and break it',
  title: 'What we have not solved yet',
  lede: 'Every site has a corner for the jobs that are not done. This is ours. It has a robot that is only an idea, a sum that should worry us, and a list of what is still missing.',
  get view() { return VIEWS.arm(); },
  isolate: { hide: ['truck', 'people', 'fab'] },
  value: [
    { big: '4 of 10', label: 'links in the control loop have had their sums checked', was: 'The other six are drawings, ideas or missing' },
    { big: '0.744', label: 'is how strongly the sensor errors may be linked, out of 1, before six good checks fail together', was: 'Checked one at a time, all six still pass' },
  ],
  site: [
    { h: 'What this bay is for', p: 'One day, machines here could make the floor pans for the next building, with every move checked first. Today it is an open shed on the drawing, and the robot is a cartoon of the idea.' },
    { h: 'What a site already knows', p: 'You can check every prop, every tie and every bolt on its own and still lose the scaffold, because they lean on each other. The two missing sensors do the same thing to our checks.' },
    { h: 'What would help most', p: 'A sensor for rack vibration, a sensor for coolant temperature, and a working way to tell computers to slow down. If you build any of those, we would like to hear from you.' },
  ],
  get hood() { return [
    { h: 'Six checks and how they lean on each other', p: 'Each check has a share of room to spare. A holds the four that exist: collar, sensor power, floor bounce and chiller heat. D holds the two sensors that do not. B says how far each sensor’s error reaches each check. The coupling τ scales all of it, from 0 to 1.' },
    { eq: 'S(τ) = A − τ · B · D⁻¹ · Bᵀ\nstands while the smallest eigenvalue of S is above 0' },
    { table: [['Check', 'A: room to spare', 'B: vibration, temperature'], CHECKS.slice(0, 4).map((c, i) => [c.name, `${c.spare} = ${fmt(Q(c.spare).value, 4)}`, `${B[i][0]}, ${B[i][1]}`])] },
    { eq: 'D = | 0.8209  0.1000 |  vibration\n    | 0.1000  0.4884 |  temperature' },
    curve(),
    { h: 'What calibration does', p: 'Calibrating both sensors makes their own room larger: D becomes (1 + η) D. With η = 1/2 the system stands even at full coupling. With η = 1/4 it still falls.' },
    'Whether it stands is decided here with exact fractions, the same way the study does it. The size of the lean is one over the smallest eigenvalue, drawn to a scale we picked. The table, the springs and the way it folds are only a picture of the sums.',
    { h: 'The robot', p: 'Nothing about it is modelled. Its reach, its fence and its speed were chosen for this picture. The idea it stands for is real: a machine asks, the [gate](#gate) checks the move against fixed limits, and the answer can be no.' },
  ]; },
  sure: [
    { h: 'What we are assuming', p: 'If any of this is wrong, the 0.744 moves.' }, { list: ['The four existing margins are the ones this page is pinned to. Newer sums have changed two of them: the [collar](#collar) is too weak when racks fill one side only, and the [airflow sensor](#venturi) makes more power than this.', 'The strengths in B and the 0.1 between the two sensors were **chosen for the study**. Nobody has measured them, because the sensors do not exist.', 'The coupling is one number. Real errors would vary with time and load.', 'Calibrating by a half is enough for the pattern of links shown here. The same study has a harsher pattern, and that one needs the sensors to be more than twice as good.'] },
    { h: 'What the result does and does not say', p: 'Checking margins one at a time can miss a failure. Whether this building would have that fault is not known. To find out, someone has to build the two sensors and measure how their errors move together.' },
    { h: 'Who has checked it', p: 'A program worked the result out in exact fractions, and this page repeats it. No independent person has reviewed it, or the written specification for the gate.' },
  ],
  sources: [['aska-physical/optifab', 'studies/schur-metrology-closure/OPTIFAB_SCHUR_METROLOGY_REPORT.md', 'the two missing sensors'], ['aska-physical/optifab', 'data/unit.json', 'every part and every link, with its status'], ['aska-physical/optifab', 'docs/PROPOSALS.md', 'how each gap could be closed'], ['aska-physical/optifab', 'formal/SPEC.md', 'the specification waiting for a reviewer']],

  setup(ctx) {
    const { kit, ui, sound, facts, done, calm, world } = ctx;
    const { THREE, V, C, mat, own, box, cyl, ball, group, clamp, damp, smooth, slabShape, many, puffs, person, sign } = kit, { h } = ui;
    const g = group(); g.position.set(...AT);

    // ============================================================= the bay, half roofed
    g.add(box(17, 0.2, 13, 'concrete', 0, -0.2), many(new THREE.BoxGeometry(17, 0.006, 0.03), 'concreteDark', 3, (i, d) => d.position.set(0, 0.002, -3.25 + i * 3.25)), many(new THREE.BoxGeometry(0.03, 0.006, 13), 'concreteDark', 4, (i, d) => d.position.set(-5.1 + i * 3.4, 0.002, 0)));
    const shed = group(); g.add(shed);
    const posts = [], corner = group(); shed.add(corner); // this post stands between the camera and the table
    for (const x of [-8.2, 0, 8.2]) for (const z of [-6.2, 6.2]) posts.push([x, z]);
    for (const [x, z] of posts) { if (z > 0 && x === 0) continue; (z > 0 && x > 0 ? corner : shed).add(box(0.22, 5.5, 0.05, 'steel', x, 0, z - 0.1), box(0.22, 5.5, 0.05, 'steel', x, 0, z + 0.1), box(0.05, 5.5, 0.18, 'steel', x, 0, z), box(0.5, 0.04, 0.5, 'galv', x, 0, z)); }
    shed.add(box(17, 0.3, 0.2, 'steel', 0, 5.4, -6.2), box(17, 0.3, 0.2, 'steel', 0, 5.4, 6.2), many(new THREE.BoxGeometry(0.12, 0.26, 12.6), 'steel', 9, (i, d) => d.position.set(-8.2 + i * 2.05, 5.83, 0)));
    // Only the back half has its sheets on
    shed.add(many(new THREE.BoxGeometry(2, 0.05, 3.1), 'galv', 9, (i, d) => { d.position.set(-7.2 + i * 1.8, 5.99 + (i === 8 ? 0.06 : 0), -4.7); d.scale.x = 0.89; d.rotation.y = i === 8 ? 0.05 : 0; }));
    g.add(box(0.9, 0.75, 0.6, 'steel', 7.6, 0, -5.2), box(0.95, 0.05, 0.65, 'galv', 7.6, 0.75, -5.2), box(0.5, 0.25, 0.25, 'hot', 7.6, 0.8, -5.2));

    // ================================================================= 1. the robot
    const arm = group(person(0.9, 0, -1.7, -1.35)); g.add(arm);
    const BX = -5.9, SH = 1.35, LA = 2.7, LB = 2.6, TOOL = 0.62, FENCE = 3.75, HY = 1.24, MAXR = 5.1;
    const joint = (r, w, m) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, w, 28).rotateX(Math.PI / 2), mat(m)); o.castShadow = o.receiveShadow = true; return o; };
    const limb = (L, w0, w1, dz) => { const m = slabShape([[0, -w0], [L, -w1], [L, w1], [0, w0]], 0.26, 'hivis'); m.position.z = dz - 0.13; const inset_ = slabShape([[0.3, -w0 * 0.45], [L - 0.3, -w1 * 0.45], [L - 0.3, w1 * 0.45], [0.3, w0 * 0.45]], 0.29, 'carbon'); inset_.position.z = dz - 0.145; return group(m, inset_, joint(w0 * 1.25, 0.42, 'carbon'), joint(w0 * 0.75, 0.46, 'galv')); };
    const mover = group(); mover.position.set(BX, 0, -0.4); arm.add(mover);
    mover.add(cyl(0.72, 0.14, 'concreteDark', 0, 0, 0, 0.72, 36), cyl(0.52, 0.3, 'carbon', 0, 0.14, 0, 0.5, 36), cyl(0.44, 0.35, 'hivis', 0, 0.44, 0, 0.4, 36), box(0.6, 0.75, 0.16, 'hivis', 0, 0.72, -0.3), box(0.6, 0.75, 0.16, 'hivis', 0, 0.72, 0.3), many(new THREE.CylinderGeometry(0.035, 0.035, 0.06, 6), 'galv', 8, (i, d) => d.position.set(Math.cos(i * 0.785) * 0.62, 0.17, Math.sin(i * 0.785) * 0.62)));
    const up = limb(LA, 0.24, 0.18, 0); up.position.set(0, SH, 0); mover.add(up);
    const fore = limb(LB, 0.2, 0.13, 0); fore.position.set(LA, 0, 0); up.add(fore);
    const hand = group(joint(0.15, 0.34, 'carbon'), cyl(0.07, TOOL - 0.12, 'galv', 0, -TOOL + 0.12), box(0.9, 0.05, 0.08, 'carbon', 0, -TOOL + 0.07, -0.3), box(0.9, 0.05, 0.08, 'carbon', 0, -TOOL + 0.07, 0.3), box(0.08, 0.06, 0.68, 'carbon', 0, -TOOL + 0.07), many(new THREE.CylinderGeometry(0.045, 0.075, 0.07, 14), 'hot', 4, (i, d) => d.position.set(i % 2 ? 0.38 : -0.38, -TOOL + 0.035, i < 2 ? -0.3 : 0.3))); mover.add(hand);
    // Floor pans: a finished stack inside the fence and one on a trolley outside
    const panPts = []; for (let i = 0; i <= 16; i++) { const u = i / 16; panPts.push([(u - 0.5) * 1.5, 0.2 * (1 - (2 * u - 1) ** 2) + 0.03]); } for (let i = 16; i >= 0; i--) { const u = i / 16; panPts.push([(u - 0.5) * 1.5, 0.2 * (1 - (2 * u - 1) ** 2)]); }
    const pan = (x, y, z) => { const s = slabShape(panPts, 1.1, 'concrete'); s.position.set(x, y, z - 0.55); const tie = box(1.5, 0.018, 0.05, 'memory', x, y, z), tie2 = tie.clone(); tie.position.z = z - 0.4; tie2.position.z = z + 0.4; return group(s, tie, tie2, box(0.06, 0.05, 1.12, 'carbon', x - 0.74, y - 0.01, z), box(0.06, 0.05, 1.12, 'carbon', x + 0.74, y - 0.01, z)); };
    const inPans = group(...[0, 1, 2, 3].map((i) => pan(BX + 2.35, 0.86 - i * 0.075, -0.4)), box(1.7, 0.08, 1.2, 'steel', BX + 2.35, 0.52, -0.4), many(new THREE.BoxGeometry(0.08, 0.52, 0.08), 'steel', 4, (i, d) => d.position.set(BX + 2.35 + (i % 2 ? 0.75 : -0.75), 0.26, -0.4 + (i < 2 ? -0.5 : 0.5)))); arm.add(inPans);
    const OUT = MAXR, outPans = group(pan(BX + OUT, 0.9, -0.4), pan(BX + OUT, 0.825, -0.4), box(1.7, 0.08, 1.2, 'galv', BX + OUT, 0.72, -0.4), many(new THREE.BoxGeometry(0.06, 0.6, 0.06), 'galv', 4, (i, d) => d.position.set(BX + OUT + (i % 2 ? 0.78 : -0.78), 0.44, -0.4 + (i < 2 ? -0.55 : 0.55))), many(new THREE.CylinderGeometry(0.08, 0.08, 0.05, 14).rotateX(Math.PI / 2), 'carbon', 4, (i, d) => d.position.set(BX + OUT + (i % 2 ? 0.78 : -0.78), 0.08, -0.4 + (i < 2 ? -0.55 : 0.55)))); arm.add(outPans);
    // The fence. The end panel stands on its own hinge line so it can be knocked flat.
    const FH = 1.7, meshM = mat('carbon');
    const fencePanel = (L) => group(box(L, 0.05, 0.05, 'hot', 0, FH - 0.05), box(L, 0.05, 0.05, 'hot', 0, 0.12), box(0.05, FH, 0.05, 'hot', -L / 2 + 0.02), box(0.05, FH, 0.05, 'hot', L / 2 - 0.02), many(new THREE.BoxGeometry(0.012, FH - 0.2, 0.012), meshM, Math.round(L / 0.12), (i, d) => d.position.set(-L / 2 + 0.06 + i * 0.12, FH / 2 + 0.03, 0)), many(new THREE.BoxGeometry(L - 0.04, 0.012, 0.012), meshM, 9, (i, d) => d.position.set(0, 0.28 + i * 0.16, 0)));
    const zB = -2.9, zF = 2.1, zM = (zB + zF) / 2, xL = BX - 1.3, xR = BX + FENCE;
    for (let i = 0; i < 2; i++) { const L = (xR - xL) / 2, p = fencePanel(L); p.position.set(xL + L * (i + 0.5), 0, zB); arm.add(p); }
    const left = fencePanel(zF - zB); left.rotation.y = Math.PI / 2; left.position.set(xL, 0, zM); arm.add(left);
    const gatePanel = group(); gatePanel.position.set(xR, 0, zM); { const p = fencePanel(zF - zB); p.rotation.y = Math.PI / 2; gatePanel.add(p); } arm.add(gatePanel);
    arm.add(many(new THREE.BoxGeometry(0.28, 0.008, 0.09), 'hivis', 12, (i, d) => { d.position.set(xL + 0.2 + i * 0.43, 0.006, zF); }));
    // The gate's lamp, and a ring where the arm has been told to go
    const lampOK = own(C.good, { glow: 0.9 }), lampNo = own(C.bad, { glow: 0.1 });
    const post = group(box(0.4, 0.06, 0.4, 'galv'), cyl(0.05, 2.1, 'steel'), box(0.36, 0.72, 0.24, 'carbon', 0, 2.05)), l1 = ball(0.12, lampNo, 0, 2.6, 0.12), l2 = ball(0.12, lampOK, 0, 2.24, 0.12); post.add(l1, l2); post.position.set(xR + 0.45, 0, zB + 0.2); arm.add(post);
    const askM = own(C.bad, { basic: true }), ask = new THREE.Mesh(new THREE.TorusGeometry(0.42, 0.035, 10, 40).rotateX(Math.PI / 2), askM), askPin = cyl(0.018, 1.0, askM); ask.add(askPin); askPin.position.y = -0.5; ask.castShadow = askPin.castShadow = false; arm.add(ask);
    const dust = puffs(V(0, 0, 0), { n: 22, rise: 1.1, spread: 1.7, size: 0.32, color: 0xd9d2c4, opacity: 0.45, speed: 2.4 }); dust.amount = 0; g.add(dust);

    let want = 2.35, reach = 1.5, gated = true, fall = 0, down = false;
    function poseArm() {
      const q = elbow(reach, HY + TOOL - SH, LA, LB);
      up.rotation.z = q.shoulder; fore.rotation.z = q.elbow; hand.position.set(reach, HY + TOOL, 0);
      gatePanel.rotation.z = -smooth(fall) * (Math.PI / 2 - 0.02);
    }
    const LIMIT = FENCE - 0.62, refused = () => gated && want > LIMIT;

    // ================================================ 2. six checks that lean on each other
    const pair = group(); pair.position.set(4.5, 0, 0.3); g.add(pair);
    const LEG = 1.75, legAt = [[-1.15, 0.62], [-0.38, -0.62], [0.42, 0.62], [1.15, -0.62]];
    pair.add(box(3.6, 0.07, 2.1, 'carbon', 0, 0), box(3.5, 0.02, 2, 'white', 0, 0.07));
    const greenM = own(C.good, { glow: 0.8 }), sumOK = own(C.good, { glow: 0.9 }), sumBad = own(C.bad, { glow: 0.1 }), springM = own(C.hot, { roughness: 0.5 });
    const legs = legAt.map(([x, z]) => { const l = group(joint(0.08, 0.2, 'galv'), box(0.15, LEG, 0.15, 'white', 0, 0), box(0.17, 0.3, 0.17, 'memory', 0, 0.32), box(0.17, 0.08, 0.17, 'carbon', 0, LEG - 0.12)); const lamp = ball(0.075, greenM, 0, LEG * 0.62, 0.11); lamp.castShadow = false; l.add(lamp); l.position.set(x, 0.13, z); pair.add(l); return l; });
    const top = group(box(2.95, 0.1, 1.75, 'white', 0, 0), box(2.98, 0.05, 1.78, 'hot', 0, 0.025), many(new THREE.CylinderGeometry(0.1, 0.1, 0.14, 18).rotateX(Math.PI / 2), 'galv', 4, (i, d) => d.position.set(legAt[i][0], -0.01, legAt[i][1]))); pair.add(top);
    // Three racks stand on the table
    const rackF = own(0xffffff, { basic: true }), cargo = group();
    const rackG = [-0.72, 0, 0.72].map((x) => { const r = group(box(0.5, 0.98, 0.56, 'rack', 0, 0), box(0.46, 0.94, 0.02, 'carbon', 0, 0.02, 0.28)); const led = many(new THREE.BoxGeometry(0.34, 0.03, 0.012), rackF, 11, (i, d) => d.position.set(0, 0.12 + i * 0.078, 0.297)); led.castShadow = false; const c = new THREE.Color(); for (let i = 0; i < 11; i++) led.setColorAt(i, c.set(i % 4 === 1 ? 0x7cf3ff : 0x37d6a0)); r.add(led); r.position.set(x, 0.1, 0); cargo.add(r); return { r, x }; }); top.add(cargo);
    // The two sensors hang under the table and pull on the legs through springs
    const N3 = V(-0.42, 0.86, 0), N4 = V(0.74, 0.74, 0);
    const pod = (p, m) => { const o = group(box(0.34, 0.26, 0.3, m, 0, -0.13), box(0.36, 0.04, 0.32, 'carbon', 0, 0.1), many(new THREE.CylinderGeometry(0.05, 0.05, 0.02, 18).rotateX(Math.PI / 2), 'white', 1, (i, d) => d.position.set(0, 0, 0.16))); o.position.copy(p); return o; };
    const pods = [pod(N3, 'hivis'), pod(N4, 'cold')]; pair.add(...pods);
    const ropes = [N3, N4].map(() => { const r = cyl(0.012, 1, 'carbon'); pair.add(r); return r; });
    const helix = (() => { const pts = []; for (let i = 0; i <= 150; i++) { const u = i / 150, r = u < 0.06 || u > 0.94 ? 0 : 1; pts.push(V(Math.cos(u * Math.PI * 2 * 9) * r, u, Math.sin(u * Math.PI * 2 * 9) * r)); } return pts; });
    const coilG = (k) => { const p = helix(); p.forEach((q) => { q.x *= 0.055; q.z *= 0.055; }); return new THREE.TubeGeometry(new THREE.CatmullRomCurve3(p), 260, k, 6); };
    // The same reach as matrix B: the vibration sensor pulls three legs, the temperature sensor two, and they pull each other
    const LINKS = [[0, 0, 0.2], [0, 1, 0.25], [0, 2, 0.2], [1, 1, 0.25], [1, 3, 0.5], [0, -1, 0.1]];
    const coils = LINKS.map(([s, l, w]) => { const o = new THREE.Mesh(coilG(0.008 + 0.03 * w), springM); o.castShadow = true; pair.add(o); return { o, s, l }; });
    // The lamp post: six small lamps for the checks alone, one big one for all of them together
    const pole = group(box(0.5, 0.06, 0.4, 'galv'), cyl(0.05, 2.7, 'steel'), box(0.62, 1.5, 0.24, 'carbon', 0, 1.75)); pole.position.set(-2.2, 0, -0.35); pair.add(pole);
    for (let i = 0; i < 6; i++) { const l = ball(0.06, greenM, (i % 3 - 1) * 0.18, 1.92 + Math.floor(i / 3) * 0.19, 0.12); l.castShadow = false; pole.add(l); }
    const big = ball(0.24, sumOK, 0, 2.75, 0.1); big.castShadow = false; pole.add(big);

    let tau = 0.2, eta = NONE, shownTau = 0.2, sway = 0, clockT = 0, foldV = 0, upNow = true, lam = lambda(at3(0.2)), limit = failsAt();
    const LIMITS = new Map([[NONE, limit], [HALF, failsAt(HALF)]]); // where it falls, as the sensors are and calibrated
    const HOT = new THREE.Color(C.hot);
    const lam0 = lambda(NONE);
    const lean = () => (upNow ? clamp(0.018 * lam0 / Math.max(lam, 1e-4), 0, 0.2) : 1.33);
    const y0 = V(0, 1, 0), tmp = V(), tmp2 = V();
    function strut(o, a, b, r = 1) { tmp.copy(b).sub(a); const L = tmp.length(); o.position.copy(a); o.scale.set(r, L, r); o.quaternion.setFromUnitVectors(y0, tmp.normalize()); }
    function poseTable() {
      const a = sway, s = Math.sin(a), c = Math.cos(a); legs.forEach((l) => { l.rotation.z = -a; });
      top.position.set(LEG * s, 0.13 + LEG * c, 0);
      const f = clamp((a - 0.5) / 0.8); rackG.forEach(({ r, x }, i) => { const k = f * f; r.position.set(x + ([-0.75, 0.4, 1.76][i] - x) * f, 0.1 + ([0.36, 0.36, -0.28][i] - 0.1) * k, [0, 0.08, -0.06][i] * f); r.rotation.z = (-k * Math.PI) / 2; });
      pods.forEach((p, i) => { const n = i ? N4 : N3; p.position.set(n.x + LEG * s * 0.55, Math.max(0.24, n.y - (1 - c) * 0.9), i ? 0.05 : 0); p.rotation.z = -a * 0.4; });
      ropes.forEach((r, i) => { tmp2.copy(pods[i].position); tmp2.y += 0.13; const b = V((i ? N4 : N3).x + LEG * s, 0.13 + LEG * c, 0); if (b.y > tmp2.y + 0.05) { r.visible = true; const d = b.sub(tmp2), L = d.length(); r.position.copy(tmp2).addScaledVector(d, 0.5); r.scale.y = L; r.quaternion.setFromUnitVectors(y0, d.normalize()); } else r.visible = false; });
      coils.forEach(({ o, s: k, l }) => { const from = pods[k].position.clone(); let to; if (l < 0) to = pods[1].position.clone(); else { const q = legs[l].position; to = V(q.x + LEG * 0.42 * s, q.y + LEG * 0.42 * c, q.z); } const d = to.clone().sub(from).normalize(); from.addScaledVector(d, 0.17); to.addScaledVector(d, -0.08); strut(o, from, to, 0.55 + 0.9 * shownTau); });
    }
    function lamps() {
      sumOK.emissiveIntensity = 0.9; big.material = upNow ? sumOK : sumBad; sumBad.emissiveIntensity = upNow ? 0.1 : 1;
      springM.color.set(C.cold).lerp(HOT, clamp(shownTau / limit));
    }

    // =============================================================== 3. the notice board
    const board = group(); board.position.set(0, 0, -3.2); g.add(board);
    const U = facts.unit, el_ = (id) => U.elements.find((e) => e.id === id), ln = (id) => U.interfaces.find((e) => e.id === id), collar = facts.since.find((s) => s.id === 'collar_pattern_load');
    const LIST = [
      { t: 'Vibration sensor', s: el_('N3').status, p: 'The design allows the racks to shake by no more than 0.0005 g, and has nothing to measure it with. Someone needs to pick or design a sensor, power it and mount it.' },
      { t: 'Coolant temperature', s: el_('N4').status, p: 'The chiller cannot do its job if the water it dumps heat into gets too warm, above about 41 °C. No sensor for that is designed, so the control room would not know.' },
      { t: 'A way to shed load', s: ln('L5').status, p: 'The gate can refuse a step, and a plan can say “slow down”. No link exists yet that makes the computers do it.' },
      { t: 'Signed commands', s: el_('K2').status, p: 'Before anything may give this plant an order, the order has to prove who sent it. The format is written down. Nothing is connected.' },
      { t: 'A second pair of eyes', s: 'missing', p: 'The gate is proved against a written specification. No independent person has read and approved that specification yet.' },
      { t: 'A stronger collar', s: 'missing', p: collar.plain },
    ];
    board.add(box(8.3, 3.05, 0.12, 'soil1', 0, 1.35, -0.12), person(5.1, 0, 0.7, -0.5), box(8.5, 0.12, 0.2, 'steel', 0, 4.38, -0.12), box(8.5, 0.12, 0.2, 'steel', 0, 1.27, -0.12), box(0.14, 4.5, 0.14, 'steel', -4.25, 0, -0.12), box(0.14, 4.5, 0.14, 'steel', 4.25, 0, -0.12));
    const head = sign('STILL MISSING', { w: 3.2, h: 0.5, bg: '#ffd21f', size: 0.72 }); head.position.set(-2.4, 4.0, -0.04); board.add(head);
    const cards = LIST.map((q, i) => {
      const c = group(), s = sign(wrap(q.t), { w: 2.3, h: 0.92, bg: '#fbfaf6', size: 0.62 }); s.position.set(0, 0, 0.012);
      c.add(s, box(2.34, 0.96, 0.02, 'white', 0, -0.48, -0.006), box(2.34, 0.09, 0.03, own(ctx.STATUS[q.s] ?? 0x9aa5ab), 0, -0.48, 0), ball(0.04, 'hot', 0, 0.41, 0.03)); c.position.set((i % 3 - 1) * 2.65, 3.1 - Math.floor(i / 3) * 1.12, -0.03); c.rotation.z = [0.02, -0.015, 0.012, -0.02, 0.018, -0.01][i]; board.add(c); return c;
    });
    function wrap(t) { const w = t.split(' '); if (w.length < 2) return t; let best = [t, 99]; for (let i = 1; i < w.length; i++) { const a = w.slice(0, i).join(' '), b = w.slice(i).join(' '), m = Math.max(a.length, b.length); if (m < best[1]) best = [`${a}\n${b}`, m]; } return best[0]; }
    // Ten links on a rail, with a weight for each
    const WORDS = ['None', 'One', 'Two', 'Three', 'Four', 'Five', 'Six', 'Seven', 'Eight', 'Nine', 'Ten'], checked = U.interfaces.filter((l) => l.status === 'checked').length;
    const hooks = U.interfaces.map((l, i) => {
      const x = -3.78 + i * 0.84, k = l.status, col = own(ctx.STATUS[k] ?? 0x9aa5ab, { roughness: 0.4 }), solid = k === 'checked', gone = k === 'missing';
      const q = group(); q.position.set(x, 1.27, 0.12); board.add(q);
      const ring = new THREE.Mesh(new THREE.TorusGeometry(0.115, solid ? 0.035 : 0.014, 10, 28), gone ? own(ctx.STATUS.missing, { opacity: 0.35 }) : col); ring.scale.y = 1.5; ring.position.y = -0.24; ring.castShadow = !gone; q.add(ring);
      const n = sign(l.id.slice(1), { w: 0.3, h: 0.2, bg: '#10222b', ink: '#ffffff', size: 0.85 }); n.position.set(0, 0.07, 0.03); q.add(n);
      const w = group(cyl(0.17, 0.3, 'steel', 0, -0.3, 0, 0.13, 20), cyl(0.172, 0.05, col, 0, -0.27, 0, 0.165, 20), new THREE.Mesh(new THREE.TorusGeometry(0.055, 0.014, 8, 20), mat('galv'))); w.position.set(0, -0.43, 0.0); q.add(w);
      return { q, w, solid, gone, x };
    });
    let hung = false, drop = 0;
    function poseHooks() {
      hooks.forEach(({ w, solid, gone, q }, i) => {
        w.visible = hung; if (!hung) return;
        if (solid) { w.position.y = -0.43; w.rotation.set(0, 0, 0); } else if (gone) { const u = clamp(drop * 1.9 - 0.25), y = -0.43 - u * u * 0.66; w.position.set(u * 0.1, y, u * 0.35); w.rotation.set(0, 0, -u * u * 1.45); if (u >= 1) w.position.y = -1.09; } else { w.position.y = -0.43; w.rotation.z = calm ? 0.12 : 0.16 * Math.sin(clockT * 2.1 + i); }
      });
    }

    // ============================================================= the panel, one view at a time
    let view = 'arm', here = null, box_ = null, tags = [], act = {};
    const clearTags = () => { tags.forEach((t) => t.remove()); tags = []; }, tag = (...a) => { const t = here.tag(...a); tags.push(t); return t; };
    const W = (p, x = 0, y = 0, z = 0) => V(AT[0] + p.position.x + x, AT[1] + p.position.y + y, AT[2] + p.position.z + z);

    function armView(el) {
      const v = ui.verdict();
      const go = ui.button('Send it through the fence', () => { if (down) { reset(); return; } if (refused()) { gated = false; watch.set(false); sound.play('clunk'); step(true); return; } want = MAXR; slide.set(want); step(true); }, { kind: 'main' });
      const slide = ui.slider({ label: 'Where you tell the hand to go', min: 1.3, max: MAXR, step: 0.05, value: want, unit: 'm', format: (x) => `${fmt(x, 1)} m`, ends: ['Close in', 'Outside the fence'], onInput: (x) => { want = x; step(); } });
      const watch = ui.toggle({ label: 'Gate checks every move first', value: gated, onChange: (x) => { gated = x; sound.play('clunk'); if (x && down) reset(); step(true); } });
      function reset() { down = false; fall = 0; want = 2.35; gated = true; watch.set(true); slide.set(want); if (calm) reach = want; dust.amount = 0; step(true); }
      let last = '';
      function step(big_) {
        ask.position.set(BX + want, HY - 0.05, -0.4); ask.visible = refused();
        lampNo.emissiveIntensity = refused() || down ? 1 : 0.08; lampOK.emissiveIntensity = refused() || down ? 0.05 : 0.9;
        const s = down ? 'down' : refused() ? 'no' : gated ? 'ok' : 'open';
        if (s === 'down') v.say('bad', 'With nobody checking, the arm did as it was told. The fence is flat.', 'Through the fence');
        else if (s === 'no') v.say('warn', `You asked for ${fmt(want, 1)} m. The fence is in the way, so the gate said no and the arm stopped short.`, 'Refused');
        else if (s === 'open') v.say('warn', 'The gate is off. The arm will go wherever you send it.', 'Nobody is checking');
        else v.say('ok', want > 1.9 && want < 2.8 ? 'The hand is over the finished pans. This move stays inside the fence.' : 'This move stays inside the fence, so the gate lets it through.', 'Allowed');
        if (s !== last && (s === 'no' || big_)) sound.play(s === 'no' ? 'no' : 'tick'); if (s === 'no') done('workshop'); last = s;
        go.label(down ? 'Stand the fence up again' : refused() ? 'Switch the gate off and try' : 'Send it through the fence');
        T_.text(down ? 'Fence down' : refused() ? 'The gate says no' : gated ? 'The gate' : 'Gate switched off'); T_.el.className = `tag ${down || refused() ? 'bad' : gated ? 'ok' : ''}`;
        if (calm) { reach = gated ? Math.min(want, LIMIT) : want; if (!gated && want > LIMIT) { down = true; fall = 1; if (s !== 'down') return step(); } poseArm(); }
      }
      const T_ = tag('The gate', V(AT[0] + post.position.x, 3.1, AT[2] + post.position.z), { prio: 5 });
      tag('Only an idea', V(AT[0] + BX - 0.1, 0.35, AT[2] + 1.5), { cls: 'tag hot', prio: 4 });
      tag('Finished pans', V(AT[0] + BX + 2.6, 0.45, AT[2] + 0.5), { prio: 2 }); tag('Out of bounds', V(AT[0] + BX + OUT, 0.35, AT[2] + 0.6), { prio: 2 });
      let from = 0; const undo = [here.onDrag(mover, V(1, 0, 0), (m, s) => { if (s === 'start') { from = reach; return; } want = clamp(from + m, 1.3, MAXR); slide.set(want); step(); }), here.onClick(inPans, () => { want = 2.35; slide.set(want); step(true); }), here.onClick(outPans, () => { want = MAXR; slide.set(want); step(true); })];
      el.append(go, v, slide, watch, ui.note('**An illustration.** We have no robot, and no machine is modelled here. The idea is that one day a machine could make the building’s own floor pans, and a gate would check each move before it happens. You can drag the arm.'));
      act = { undo, crash() { step(true); done('workshop'); } }; step(true);
    }

    function pairView(el) {
      const v = ui.verdict(), nums = ui.readouts(Object.fromEntries(CHECKS.map((c) => [c.id, [c.name, '%']])));
      nums.set(Object.fromEntries(CHECKS.map((c) => [c.id, fmt(Q(c.spare).value * 100, 1)])));
      const go = ui.button('Link them all the way', () => { if (!upNow && eta === NONE) { cal.set(true); eta = HALF; sound.play('chime'); set(tau); } else if (tau >= 1 && eta !== NONE) { cal.set(false); eta = NONE; tau = 0.2; slide.set(tau); set(tau); } else { slide.set(1); set(1); } }, { kind: 'main' });
      const slide = ui.slider({ label: 'How strongly the errors are linked', min: 0, max: 1, step: 0.001, value: tau, format: (x) => fmt(x, 3), ends: ['Not linked', 'Fully linked'], onInput: (x) => set(x) });
      const cal = ui.toggle({ label: 'Calibrate both sensors', value: eta !== NONE, onChange: (x) => { eta = x ? HALF : NONE; sound.play('clunk'); set(tau); } });
      const T_ = tag('', V(AT[0] + 4.5 - 2.2, 3.35, AT[2] + 0.3 - 0.35), { prio: 6 });
      tag('Vibration sensor', W(pair, N3.x - 0.1, 0.42, 0.75), { prio: 2 }); tag('Temperature sensor', W(pair, N4.x + 0.25, 0.42, 0.9), { prio: 2, cls: 'tag cold' });
      function set(x) {
        tau = x; const S = combined(at3(tau), eta), was = upNow, m = minors(S); upNow = m.length === 4 && m.every((q) => q.n > 0n); lam = smallest(S);
        const lim = limit = LIMITS.get(eta);
        const close = tau > lim * 0.85;
        if (upNow && eta !== NONE) v.say('ok', tau >= 1 ? 'With both sensors calibrated, it stands even when they are fully linked.' : 'Both sensors are calibrated, so there is more room before it falls.', 'Stands');
        else if (upNow) v.say(close ? 'warn' : 'ok', close ? `All six checks pass, and so does the check on all of them together. It is close: the table falls at ${fmt(lim, 3)}.` : 'All six checks pass on their own, and they pass together.', close ? 'Only just stands' : 'Stands');
        else v.say('bad', `Each of the six checks still passes on its own. Together they fail. It gave way at ${fmt(lim, 3)}.`, 'Falls');
        T_.text(upNow ? 'All together: stands' : 'All together: fails'); T_.el.className = `tag ${upNow ? 'ok' : 'bad'}`;
        go.label(!upNow && eta === NONE ? 'Calibrate the sensors' : tau >= 1 && eta !== NONE ? 'Start again' : 'Link them all the way');
        if (was !== upNow) { if (!upNow) { sound.play('crack'); foldV = 0.2; done('workshop'); } else sound.play('thud'); }
        if (calm) { shownTau = tau; sway = lean(); poseTable(); } lamps(); dotAt = tau; dot?.at(tau);
      }
      act = { undo: [here.onClick(pods[0], () => { slide.set(clamp(tau + 0.1)); set(clamp(tau + 0.1)); }), here.onClick(pods[1], () => { slide.set(clamp(tau + 0.1)); set(clamp(tau + 0.1)); })] };
      el.append(go, v, slide, cal, h('div', h('p', { style: 'font-weight:600;margin-bottom:8px' }, 'Room to spare, each checked alone'), nums), ui.note('The sums are done live as you drag. Neither sensor has been designed yet, so how their errors link is a guess. The table is a picture of the sums, and its lean is exaggerated.'));
      set(tau);
    }

    function boardView(el) {
      const items = LIST.map((q, i) => h('details', { style: 'border-bottom:1px solid var(--line);padding:2px 0' }, h('summary', { style: 'display:flex;align-items:center;gap:10px;min-height:44px;cursor:pointer;font-weight:600', onClick: () => glow(i) }, h('span', { style: 'flex:1' }, q.t), ctx.statusChip(q.s)), h('p', { style: 'padding:0 0 10px' }, q.p)));
      const glow = (i) => { cards.forEach((c, k) => { c.position.z = k === i ? 0.22 : -0.03; c.scale.setScalar(k === i ? 1.08 : 1); }); };
      const v = ui.verdict(`${WORDS[checked]} of the ten links have had their sums checked. Hang a weight on each one and see.`, 'idle');
      const go = ui.button('Hang a weight on all ten links', () => {
        hung = !hung; drop = calm ? 1 : 0; go.label(hung ? 'Take the weights off' : 'Hang a weight on all ten links'); poseHooks();
        if (hung) { sound.play('clunk'); here.later(() => sound.play('thud'), 0.6); v.say('bad', `${WORDS[checked]} hold on paper, because a program has checked their sums. Two were never there, so their weights are on the floor. The other four hang on a drawing, a proposal or an idea.`, 'The loop does not close'); done('workshop'); } else v.say('idle', 'Ten links have to hold before a building like this can look after itself.');
      }, { kind: 'main' });
        const chain = h('details', h('summary', { style: 'min-height:44px;display:flex;align-items:center;cursor:pointer;font-weight:600;text-decoration:underline;text-underline-offset:.2em' }, 'See all ten links'), ui.table(['', 'From and to', 'Status'], U.interfaces.map((l) => [l.id.slice(1), `${l.from[0].toUpperCase()}${l.from.slice(1)} to ${l.to}`, h('span', { style: 'font-weight:600' }, l.status === 'checked' ? 'sums checked' : l.status)])));
      act = { undo: cards.map((c, i) => here.onClick(c, () => { items.forEach((d, k) => { d.open = k === i; }); glow(i); sound.play('tick'); items[i].scrollIntoView({ block: 'nearest', behavior: calm ? 'auto' : 'smooth' }); })) };
      el.append(go, v, h('div', items), chain, h('a.btn', { href: ISSUES, target: '_blank', rel: 'noopener' }, 'Pick one and help us'));
    }

    function show(k, first) {
      act.undo?.forEach((f) => f()); act = {}; clearTags(); view = k; box_.replaceChildren();
      arm.visible = k === 'arm'; pair.visible = k === 'pair'; board.visible = k === 'board'; corner.visible = k !== 'pair';
      ({ arm: armView, pair: pairView, board: boardView })[k](box_);
      if (!first) world.flyTo(VIEWS[k]());
    }
    poseArm(); poseTable(); lamps(); poseHooks();
    return {
      group: g,
      enter(h_, el) {
        here = h_; box_ = h('div', { style: 'display:grid;gap:14px' });
        el.append(ui.choice({ options: [['arm', 'The robot'], ['pair', 'Two sensors'], ['board', 'Still missing']], label: '', value: 'arm', onChange: (k) => { sound.play('tick'); show(k); } }), box_);
        show('arm', true);
      },
      tick(dt) {
        clockT += dt; dust.tick(dt); if (dust.amount > 0) dust.amount = Math.max(0, dust.amount - dt * 0.55);
        if (view === 'arm' && !calm) {
          const goal = gated ? Math.min(want, LIMIT) : want, was = reach; reach = damp(reach, goal, 4.5, dt);
          if (!down && reach > LIMIT + 0.12) { down = true; sound.play('crack'); dust.position.set(xR + 0.9, 0.1, zM); dust.amount = 1; act.crash?.(); }
          if (down && fall < 1) { const f = fall; fall = Math.min(1, fall + dt * 1.9); if (fall === 1 && f < 1) sound.play('thud'); }
          if (Math.abs(was - reach) > 1e-5 || fall > 0 || gatePanel.rotation.z) poseArm();
        }
        if (view === 'pair' && !calm) {
          shownTau = damp(shownTau, tau, 5, dt); const L = lean();
          if (!upNow) { const s = sway; foldV += dt * 5.2; sway = Math.min(L, sway + foldV * dt); if (sway === L && s < L) { sound.play('thud'); dust.position.set(4.5 + 2, 0.1, 0.6); dust.amount = 1; } }
          else { // Softer means slower and further, as with any springy thing
            const w = 5.5 * Math.sqrt(Math.max(lam, 0.002) / lam0); sway = damp(sway, L * (1 + 0.55 * Math.sin(clockT * w)), sway > 0.4 ? 3 : 7, dt);
          }
          poseTable(); lamps();
        }
        if (view === 'board' && hung) { drop = Math.min(3, drop + dt); poseHooks(); }
      },
      exit() { act.undo?.forEach((f) => f()); act = {}; tags = []; hung = false; poseHooks(); down = false; fall = 0; gated = true; want = 2.35; reach = 1.5; poseArm(); dust.amount = 0; tau = 0.2; eta = NONE; upNow = true; lam = lambda(at3(tau)); sway = lean(); shownTau = tau; poseTable(); lamps(); },
    };
  },
};
