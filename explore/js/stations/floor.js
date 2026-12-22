import { DUCT, FLOOR, RUPTURE, arch, bareLimit, cassette, energy, firstLoad, judge, shear, thrustLine } from '../models/floor.js';

const L = FLOOR.L, W = FLOOR.w, TOP = 2.3, Z = 31.4, BIG = 3;      // floor top above ground, place in front of the building, how much movement is enlarged
const RIBS = [-1.467, -0.489, 0.489, 1.467], TIE = -0.348;         // m
const GENTLE = bareLimit(), NAKED = bareLimit(-FLOOR.sdl), FIRST = firstLoad();                   // hottest an empty floor can take, °C, and the load it needs before the full warm, kPa
const depth = (x) => 0.115 + 0.265 * Math.min(1, (x / (L / 2 - 0.25)) ** 2);   // rib depth, 115 mm at the middle and 380 mm at the ends

// A phone shows a narrow strip, so the camera stands further back there
const small = () => innerWidth <= 760;
const back = (pos, target, k, up = 0.9) => (small() ? { fov: 30, target: [target[0], target[1] + up, target[2]], pos: pos.map((p, i) => target[i] + (p - target[i]) * k + (i === 1 ? up : 0)) } : { pos, target, fov: 30 });
const VIEW = {
  whole: () => back([4.2, 1.6, 46.7], [0.05, 2.12, Z], 2.35, 1.7),
  layers: () => back([4.6, 3.1, 47.6], [0, 2.75, Z], 2.35),
  pair: () => back([15.6, 4.1, Z + 1.6], [3.6, 1.75, Z - 2], 2.5),
};

export default {
  id: 'floor', zone: 'floor', el: ['S1'], prio: 10, ride: 'floor1',
  pin: [4.5, 5.6, 24], name: 'Arched floor', hook: 'Warm the steel and watch the floor pull itself tight',
  title: 'A floor that tightens itself',
  lede: 'Hidden in this thin floor is a row of shallow arches, like a stone bridge pressed almost flat. Strips of steel that remember being shorter hold the ends together. Warmed up, they pull like a bowstring, so a quarter of the concrete does the job.',
  get view() { return VIEW.whole(); },
  isolate: { hide: ['trees', 'people', 'truck'] },
  value: [
    { big: '76% less', label: 'concrete in each floor piece. The members that join it to the columns are not designed and not counted', was: 'A flat slab for the same racks is 310 mm thick' },
    { big: '280 mm', label: 'less height a storey, if ducts and pipes can go through the ribs. That is not settled', was: 'Slab, ducts and ceiling take 660 mm' },
    { big: '68% less', label: 'carbon from making it', was: '38.8 against 120.6 kg a square metre. With the same concrete mix in both, 41% less' },
  ],
  site: [
    { h: 'What you would install', p: 'A floor piece 9 m long, 3 m wide and 380 mm deep, about 30 ft by 10 ft by 15 in. It starts as a thin pan with the carbon and steel strips already in it. The pan is the formwork, and it stays. The finished piece weighs 5.3 tonnes. The same area of flat slab weighs 20.1. Columns stand 9 m apart, so two of every three pieces end between columns. What carries those ends is not designed yet.' },
    { h: 'What is different on the job', p: `There are no jacks and no stressing crew with a pump. You clip cables to the strips and warm them with a current, in two goes. The first is gentle, once the concrete has hardened: about ${NAKED} °C is the most a bare floor can take, or ${GENTLE} °C with its finishes on. The full 175 °C waits until about ${FIRST} kPa (${Math.round(FIRST / 0.04788)} psf) stands on it, and comes before the last racks go in. Warm it fully while bare and, by our own sum, the top cracks.` },
    { h: 'What an engineer still has to set', p: 'That order is only our reading. How long the concrete hardens first, and whether the pan needs props while it carries wet concrete, are not worked out.' },
    { h: 'Why it matters to the owner', p: 'It is designed for 313 psf, the load of liquid-cooled racks. Lighter floors mean lighter columns and piles below. Small ducts and pipes are meant to pass through the ribs, with the big mains below them, over the aisles. If that can be settled, 12 storeys come out 3.4 m lower.' },
  ],
  sure: [
    { h: 'What we are assuming', list: ['The strips lock in 423 MPa when warmed to 175 °C. That is an upstream formula, which cites published work on this kind of steel. None has been pulled here.', 'The pieces are carried at both ends. Two of every three end between columns, and the member that takes those ends to the columns is not designed. Nor are the solid heads round the columns. Their weight and depth are not in the 76%, the 195 kg a square metre or the 280 mm.', 'The floor acts as one arch with a tie. Joints between pieces, creep and shrinkage are not in this sum.', 'The bounce of the slack floor uses a stiffness chosen for a cracked shell. It is an estimate, and it sets the 2.4%.'] },
    { h: 'What pushing it here showed us', p: `Upstream checks the floor with its racks on. The same sum says an empty floor cracks on top past about ${GENTLE} °C, or ${NAKED} °C before its finishes are on, and needs about ${FIRST} kPa on it, a little over a third of the design load, before it can take the full 175 °C. Set the racks to “None” to try it. No upstream result covers this yet, and an engineer has to set the order.` },
    { h: 'An open question about the duct holes', p: `We draw the 200 mm holes near the ends, where the rib is deep enough. A plain beam sum gives ${Math.round(shear(L / 2 - DUCT))} kN there, more than the 238 kN the carbon frame can take. The slope of the arch should carry a good part of that. Nobody has worked out how much, and the 280 mm depends on it.` },
    { h: 'What would prove us wrong', p: 'One full-size piece on two trestles, loaded with water tanks while the strips are warmed. Measure how far the middle rises. If it is much less than the sum says, the strips are not pulling as hard as we think.' },
  ],
  sources: [['aska-physical/funi-floors', 'results/certificate.json', 'every figure for the finished floor'], ['aska-physical/funi-floors', 'verify.py', 'the formulas run on this page'], ['aska-physical/optifab', 'docs/MODEL.md', 'section 5, the margins']],

  setup({ kit, ui, sound, facts, done, building, world, fly, calm }) {
    const { THREE, V, C, own, mat, box, cyl, group, many, slabShape, person, puffs, sign, heat, clamp, damp, smooth } = kit;
    const F = facts.floors.funicular_cassette_9mx3m_313psf, vib = facts.floors.dg11_vibration_benchmark;
    const slack = vib.passive_cracked_shell_fails.ap_pct_g, firm = vib.active_prestressed_cassette.ap_pct_g, LIMIT = vib.active_prestressed_cassette.office_limit_pct_g;
    const g = group(), at = group(); at.position.set(0, TOP, Z); g.add(at);

    // ------------------------------------------------ everything in the floor bends together, in the vertex shader
    const U = { uSag: { value: 0 }, uAmp: { value: 0 }, uFold: { value: 0 }, uSway: { value: 0 }, uPh: { value: 0 } };
    const bend = (x, z) => { const c = Math.cos((Math.PI * clamp(x, -L / 2, L / 2)) / L), d = Math.hypot(x, z - 0.75); return -U.uSag.value * c + U.uSway.value * Math.sin((2 * Math.PI * clamp(x, -L / 2, L / 2)) / L) - U.uFold.value * (1 - Math.min(1, Math.abs(x) / (L / 2))) + U.uAmp.value * c * Math.exp(-0.35 * d) * Math.cos(2.2 * d - U.uPh.value); };
    const flex = (m) => {
      m.onBeforeCompile = (s) => {
        Object.assign(s.uniforms, U);
        s.vertexShader = s.vertexShader.replace('#include <common>', `#include <common>
          uniform float uSag, uAmp, uFold, uSway, uPh;
          float bendY(vec2 p) { float c = cos(3.14159265 * clamp(p.x, -4.5, 4.5) / 9.0), d = length(vec2(p.x, p.y - ${(Z + 0.75).toFixed(2)})); return -uSag * c + uSway * sin(6.2831853 * clamp(p.x, -4.5, 4.5) / 9.0) - uFold * (1.0 - min(1.0, abs(p.x) / 4.5)) + uAmp * c * exp(-0.35 * d) * cos(2.2 * d - uPh); }`)
          .replace('#include <project_vertex>', `vec4 bent = vec4(transformed, 1.0);
          #ifdef USE_INSTANCING
            bent = instanceMatrix * bent;
          #endif
          bent = modelMatrix * bent; bent.y += bendY(bent.xz);
          vec4 mvPosition = viewMatrix * bent; gl_Position = projectionMatrix * mvPosition;`);
      };
      m.customProgramCacheKey = () => 'floor-flex'; return m;
    };
    const M = { conc: flex(own('concrete')), pan: flex(own(0x5a5556, { side: THREE.DoubleSide, roughness: 0.55 })), carbon: flex(own('carbon', { roughness: 0.4 })), memory: flex(own('memory', { roughness: 0.35, metalness: 0.35 })), galv: flex(own('galv', { roughness: 0.45, metalness: 0.25 })), steel: flex(own('steel', { metalness: 0.3, roughness: 0.5 })), hot: flex(own('hot')), cold: flex(own('cold')), crack: flex(own('bad', { basic: true })), white: flex(own('white')) };
    M.memory.emissive = new THREE.Color(0);
    M.conc.emissive = new THREE.Color(C.concrete); world.onNight((q) => { M.conc.emissiveIntensity = 0.3 * q; });   // site lights after dark

    // ------------------------------------------------------------------------------- the five layers
    const oct = (cx, cy, r) => Array.from({ length: 8 }, (_, i) => { const a = Math.PI / 8 + (i * Math.PI) / 4; return [cx + r * Math.cos(a), cy + r * Math.sin(a)]; });
    const HOLE = DUCT, HY = -0.166, HR = 0.112, N = 72;
    // Ribs are cut into short lengths, so that they can bend and fold
    const cuts = [-L / 2, ...Array.from({ length: N + 1 }, (_, i) => -L / 2 + (i * L) / N).filter((x) => x > -L / 2 && x < L / 2 && Math.abs(Math.abs(x) - HOLE) > 0.17), L / 2];
    const slices = (y0, dy) => cuts.slice(1).map((b, i) => { const a = cuts[i], c = (a + b) / 2, hole = Math.abs(Math.abs(c) - HOLE) < 0.14; return { pts: [[a, y0], [b, y0], [b, -depth(b) - dy], [a, -depth(a) - dy]], holes: hole ? [oct(Math.sign(c) * HOLE, HY, HR)] : [] }; });
    const join = (list) => { const o = new THREE.BufferGeometry(); for (const k of ['position', 'normal']) { const parts = list.map((q) => (q.index ? q.toNonIndexed() : q).attributes[k].array), a = new Float32Array(parts.reduce((n, q) => n + q.length, 0)); let at_ = 0; parts.forEach((q) => { a.set(q, at_); at_ += q.length; }); o.setAttribute(k, new THREE.BufferAttribute(a, 3)); } return o; };
    const ribGeo = join(slices(-0.05, 0).map((q) => slabShape(q.pts, 0.065, 'concrete', q.holes).geometry)).translate(0, 0, -0.0325);
    const plate = new THREE.Mesh(new THREE.BoxGeometry(L, 0.055, W, N, 1, 6), M.conc); plate.position.y = -0.0275;
    const concrete = group(plate, many(ribGeo, M.conc, 4, (i, d) => d.position.set(0, 0, RIBS[i])));
    // The pan: a folded sheet under the plate and round each rib. The front face is left off, so the arch shows. Drawn as a sheet, so its true 3 mm.
    const sheet = (za, zb, ya, yb) => { const G = new THREE.PlaneGeometry(1, 1, N, 1), p = G.attributes.position; for (let i = 0; i < p.count; i++) { const x = p.getX(i) * L, far = p.getY(i) > 0; p.setXYZ(i, x, (far ? yb : ya)(x), far ? zb : za); } G.computeVertexNormals(); const m = new THREE.Mesh(G, M.pan); m.receiveShadow = m.castShadow = true; return m; };
    const pan = group(), under = () => -0.059, foot = (x) => -depth(x) - 0.003, edges = RIBS.flatMap((z) => [z - 0.036, z + 0.036]);
    for (let i = 0; i < edges.length - 1; i++) { const f = i % 2 ? under : foot; pan.add(sheet(edges[i], edges[i + 1], f, f)); }
    const vec = (p) => p.map(([x, y]) => new THREE.Vector2(x, y));
    const skin = join(slices(-0.059, 0.003).map((q) => { const f = new THREE.Shape(vec(q.pts)); q.holes.forEach((o) => f.holes.push(new THREE.Path(vec(o)))); return new THREE.ShapeGeometry(f); }));
    pan.add(many(skin, M.pan, 7, (i, d) => d.position.set(0, 0, RIBS[i >> 1] + (i % 2 ? 0.036 : -0.036))));
    // Carbon octagons: round the duct holes in the ribs, and between the arch and the tie
    const ring = (r, w, dep) => slabShape(oct(0, 0, r + w), dep, 'carbon', [oct(0, 0, r)]).geometry.translate(0, 0, -dep / 2);
    const spots = [-2.55, -1.75, -0.9, 0, 0.9, 1.75, 2.55], gapAt = (x) => 0.322 - depth(x);
    const frames = group(
      many(ring(HR - 0.006, 0.017, 0.095), M.carbon, 8, (i, d) => d.position.set(i % 2 ? HOLE : -HOLE, HY, RIBS[i >> 1])),
      many(ring(0.094, 0.014, 0.05), M.carbon, 28, (i, d) => { const x = spots[i % 7], s = gapAt(x) / 0.2; d.position.set(x, -0.322 + gapAt(x) / 2, RIBS[Math.floor(i / 7)]); d.scale.set(s, s, 1); }),
    );
    const across = (x, y, r, m, len = 4.3) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, len, 22, 1).rotateX(Math.PI / 2), m); o.position.set(x, y, 0.1); o.castShadow = o.receiveShadow = true; return o; };
    const services = group(across(-HOLE, HY, 0.1, M.galv), across(HOLE, HY, 0.1, M.galv), across(-0.9, -0.22, 0.05, M.cold), across(0.9, -0.22, 0.05, M.hot), across(0, -0.205, 0.022, M.white), across(-0.045, -0.235, 0.022, M.carbon), across(0.045, -0.235, 0.022, M.white));
    for (const x of [-HOLE, HOLE]) services.add(many(new THREE.TorusGeometry(0.103, 0.007, 6, 24), M.steel, 6, (i, d) => d.position.set(x, HY, -1.75 + i * 0.77)));
    const strip = new THREE.BoxGeometry(L + 0.24, 0.049, 0.01, N, 1, 1);
    const carbon = group(many(new THREE.BoxGeometry(L + 0.2, 0.045, 0.008, N, 1, 1), M.carbon, 4, (i, d) => d.position.set(0, TIE, RIBS[i])));
    const memory = group(many(strip, M.memory, 8, (i, d) => d.position.set(0, TIE, RIBS[i >> 1] + (i % 2 ? 0.0095 : -0.0095))),
      many(new THREE.BoxGeometry(0.05, 0.14, 0.15), M.steel, 8, (i, d) => d.position.set((i % 2 ? 1 : -1) * (L / 2 + 0.03), TIE + 0.012, RIBS[i >> 1])),
      many(new THREE.CylinderGeometry(0.014, 0.014, 0.03, 6).rotateZ(Math.PI / 2), M.memory, 32, (i, d) => d.position.set((i % 2 ? 1 : -1) * (L / 2 + 0.065), TIE + 0.012 + ((i >> 1) % 2 ? 0.045 : -0.045), RIBS[i >> 3] + ((i >> 2) % 2 ? 0.05 : -0.05))));
    // A soft halo, so the warm strips can be seen from a distance
    const halo = flex(own('hot', { basic: true, opacity: 0.3 })), glow = many(new THREE.BoxGeometry(L * 0.83, 0.11, 0.06, N, 1, 1), halo, 4, (i, d) => d.position.set(0, TIE, RIBS[i])); memory.add(glow);
    const layers = [[memory, 0], [carbon, 0.42], [frames, 0.86], [services, 0.86], [pan, 1.42], [concrete, 2.05]];
    at.add(...layers.map(([o]) => o));

    // A painted site hoarding behind, so the pale concrete stands out from the pale wall
    const fence = group(box(19, 5.6, 0.06, 0x3b5866, 0, 0, 0), many(new THREE.BoxGeometry(0.03, 5.6, 0.02), 0x2c4450, 15, (i, d) => d.position.set(-8.54 + i * 1.22, 2.8, 0.04)), box(19, 0.09, 0.12, 0x2c4450, 0, 5.6, 0), box(19, 0.16, 0.12, 0x2c4450)); fence.position.set(0.4, 0, 26.3); g.add(fence);
    // ------------------------------------------------------------------- trestles, racks, person, power pack
    const trestle = (h, z0 = 0) => { const t = group(); for (const x of [-L / 2 + 0.14, L / 2 - 0.14]) t.add(box(0.2, 0.035, W + 0.1, 'steel', x, h - 0.035, z0), box(0.03, 0.13, W + 0.1, 'steel', x, h - 0.165, z0), box(0.2, 0.035, W + 0.1, 'steel', x, h - 0.2, z0), many(new THREE.BoxGeometry(0.1, h - 0.2, 0.1), 'hivis', 4, (i, d) => { d.position.set(x + (i % 2 ? 0.2 : -0.2), (h - 0.2) / 2, z0 + (i < 2 ? -1.25 : 1.25)); d.rotation.z = (i % 2 ? 1 : -1) * 0.17; }), box(0.75, 0.05, 0.22, 'steel', x, 0, z0 - 1.25), box(0.75, 0.05, 0.22, 'steel', x, 0, z0 + 1.25), box(0.05, 0.05, 2.5, 'hivis', x - 0.12, h * 0.42, z0)); return t; };
    const stand = trestle(TOP - 0.38); stand.position.z = Z; g.add(stand);
    at.add(many(new THREE.BoxGeometry(0.2, 0.025, 0.16), 'carbon', 8, (i, d) => d.position.set((i % 2 ? 1 : -1) * (L / 2 - 0.14), -0.39, RIBS[i >> 1])));
    // The back row holds twelve racks, the front row eight more
    const RX = [...Array.from({ length: 12 }, (_, i) => [-4.02 + i * 0.731, -0.82]), ...Array.from({ length: 8 }, (_, i) => [(i % 2 ? 1 : -1) * (1.75 + Math.floor(i / 2) * 0.731), 0.72])];
    const { face, side } = building.rackMats, racks = new THREE.InstancedMesh(new THREE.BoxGeometry(0.66, 2, 1.06), [side, side, side, side, face, face], RX.length); racks.castShadow = racks.receiveShadow = true; racks.frustumCulled = false; at.add(racks);
    const load = RX.map(() => 1), d = new THREE.Object3D();
    const man = person(0, 0, 0.75, 0.25, 'hot'); at.add(man);
    const dial = sign('20 °C', { w: 0.54, h: 0.28, bg: '#10222b', ink: '#ffa53d', size: 0.72 }); dial.position.set(-0.08, 0.51, 0.293); Object.assign(dial.material, { emissive: new THREE.Color(0xffffff), emissiveMap: dial.material.map, emissiveIntensity: 0.55 });
    const lamp = own('hot', { basic: true }), pack = group(box(0.95, 0.12, 0.6, 'carbon', 0, 0.06), box(0.9, 0.62, 0.55, 'hot', 0, 0.18), box(0.6, 0.34, 0.02, 'carbon', -0.08, 0.34, 0.28), dial, cyl(0.045, 0.04, lamp, 0.32, 0.8, 0, 0.045, 14), box(0.7, 0.04, 0.04, 'steel', 0, 0.98), box(0.04, 0.2, 0.04, 'steel', -0.33, 0.8), box(0.04, 0.2, 0.04, 'steel', 0.33 + 0.02, 0.8, 0.12), many(new THREE.CylinderGeometry(0.09, 0.09, 0.06, 16).rotateX(Math.PI / 2), 'carbon', 4, (i, q) => q.position.set(i % 2 ? 0.34 : -0.34, 0.09, i < 2 ? -0.27 : 0.27)));
    pack.position.set(-1.5, 0, Z + 2.1); pack.rotation.y = 0.2; g.add(pack);
    // Its two cables lie on the ground, then climb to the ends of the front strips
    for (const e of [-1, 1]) {
      const run = new THREE.CatmullRomCurve3([V(-1.5 + e * 0.46, 0.4, Z + 2.1), V(-1.5 + e * 0.75, 0.12, Z + 2.2), V(-1.5 + e * 1.1, 0.03, Z + 2.25), V(e * 2.9, 0.03, Z + 2.02), V(e * (L / 2 - 0.3), 0.03, Z + 1.9), V(e * (L / 2 + 0.2), 0.12, Z + 1.75), V(e * (L / 2 + 0.3), 1, Z + 1.6), V(e * (L / 2 + 0.08), TOP + TIE, Z + 1.467)], false, 'centripetal');
      const lead = new THREE.Mesh(new THREE.TubeGeometry(run, 90, 0.024, 8), mat(e < 0 ? 'carbon' : 'bad')); lead.castShadow = true; g.add(lead);
    }
    // A string pulled tight between the ends, to see the middle rise and fall against
    const string = group(box(L, 0.014, 0.014, own('hivis', { basic: true }), 0, 0.03, W / 2 + 0.03), box(0.03, 0.09, 0.03, 'steel', -L / 2 + 0.02, -0.01, W / 2 + 0.03), box(0.03, 0.09, 0.03, 'steel', L / 2 - 0.02, -0.01, W / 2 + 0.03)); at.add(string);

    // --------------------------------------------------- the line of force, the cracks and the crushed crown
    const NB = 46, bm = own(0xffffff, { basic: true }), beads = new THREE.InstancedMesh(new THREE.CapsuleGeometry(0.017, 0.085, 4, 8).rotateZ(Math.PI / 2), bm, NB); beads.frustumCulled = false; at.add(beads);
    const good = new THREE.Color(C.good), bad = new THREE.Color(C.bad);
    const jag = slabShape([[-0.5, 0], [-0.2, 0.35], [-0.32, 0.6], [0.06, 1], [0.1, 0.62], [0.32, 0.36], [0.5, 0]], 0.078, 'bad').geometry.translate(0, 0, -0.039);
    const CX = [-0.98, -0.52, -0.08, 0.36, 0.86], cracks = new THREE.InstancedMesh(jag, M.crack, 20), top = new THREE.InstancedMesh(new THREE.BoxGeometry(1, 0.004, W, 1, 1, 8), M.crack, 5); cracks.frustumCulled = top.frustumCulled = false; at.add(cracks, top);
    const NC = 46, chips = new THREE.InstancedMesh(new THREE.TetrahedronGeometry(0.05), mat('slab'), NC); chips.castShadow = true; chips.frustumCulled = false; at.add(chips);
    const bit = Array.from({ length: NC }, (_, i) => ({ x: Math.sin(i * 12.9) * 0.75, z: Math.cos(i * 7.7) * 1.35, vx: Math.sin(i * 3.1) * 0.7, vz: Math.cos(i * 5.3) * 0.5, s: 0.5 + ((i * 7) % 10) / 9, t: (i % 9) * 0.05 }));

    // -------------------------------------------------------------------------------- the ordinary floor
    const old = group(box(L, 0.31, W, 'concreteDark', 0, -0.31), many(new THREE.CylinderGeometry(0.008, 0.008, 0.33, 6), 'steel', 16, (i, q) => q.position.set(-3.9 + (i % 8) * 1.11, -0.475, i < 8 ? -0.95 : 1)));
    for (const z of [-0.62, 0.62]) { const p = new THREE.Mesh(new THREE.CylinderGeometry(0.1, 0.1, L + 0.3, 22).rotateZ(Math.PI / 2), mat('galv')); p.position.set(0, -0.46, z); p.castShadow = true; old.add(p); }
    for (const [z, c] of [[-0.16, 'cold'], [0.16, 'hot']]) { const p = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.05, L + 0.3, 16).rotateZ(Math.PI / 2), mat(c)); p.position.set(0, -0.44, z); old.add(p); }
    old.add(box(L - 0.1, 0.02, W - 0.6, 'white', 0, -0.66), many(new THREE.SphereGeometry(0.012, 8, 6), 'steel', 14, (i, q) => q.position.set(L / 2 + 0.002, -0.26, -1.35 + i * 0.207)));
    old.position.set(0, TOP, Z - 4.1); const oldStand = group(many(new THREE.CylinderGeometry(0.045, 0.045, TOP - 0.31, 14), 'hivis', 6, (i, q) => q.position.set((i % 3 - 1) * (L / 2 - 0.3), (TOP - 0.31) / 2, i < 3 ? -1.38 : 1.38)), many(new THREE.BoxGeometry(0.22, 0.02, 0.22), 'steel', 12, (i, q) => q.position.set((i % 3 - 1) * (L / 2 - 0.3), i < 6 ? 0.01 : TOP - 0.32, i % 6 < 3 ? -1.38 : 1.38))); oldStand.position.z = Z - 4.1;
    const dim = (z, h, m) => group(box(0.012, h, 0.012, m, L / 2 + 0.34, -h, z), box(0.012, 0.012, 0.22, m, L / 2 + 0.34, -0.006, z), box(0.012, 0.012, 0.22, m, L / 2 + 0.34, -h - 0.006, z));
    const rulers = group(dim(1.72, 0.38, 'good'), dim(-4.1 + 1.72, 0.66, 'bad')); at.add(rulers);
    const beside = group(old, oldStand); g.add(beside);

    // -------------------------------------------------------------------------------------------- state
    let peak = 20, now = 20, phase = 'cold', racksOn = 'all', look = 'whole', k = 0, sag = 0, hop = -1, crush = 0, warmed = false, stepped = false, used = 0, target = FLOOR.warm, u = 0, ui_ = null;
    const CASE = { none: { live: 0 }, all: { live: FLOOR.live }, half: { live: FLOOR.live, half: true }, many: { live: 35 } };
    const want = (i) => (racksOn === 'none' ? 0 : racksOn === 'all' ? (i < 12 ? 1 : 0) : racksOn === 'half' ? (i < 6 ? 1 : 0) : 1);
    const state = () => judge({ ...CASE[racksOn], T: peak });
    let S = state();
    const tonnes = (kPa) => (kPa * L * W) / FLOOR.g, own_t = (F.dead_mass_kg_m2 * L * W) / 1000, old_t = own_t / (1 - F.dead_mass_reduction_vs_744kg_pt_pct / 100);
    const part = () => phase === 'cool' && peak < FLOOR.warm;         // warmed gently and waiting for its load
    const rose = () => Math.round(cassette({ ...CASE[racksOn], T: 20 }).drop - S.drop);
    function speak() {
      S = state(); if (!ui_) return;
      const { v, nums, main } = ui_, mm = Math.round(Math.abs(S.drop)), up = rose();
      nums.set({ T: ui.fmt(now), E: ui.fmt(used + (phase === 'heat' ? energy(now) : 0), 1), P: ui.fmt(S.P / FLOOR.g) });
      if (phase === 'heat') v.say('warn', 'The strips are trying to shrink back to the length they remember. That pulls the two ends of the arch together.', 'Tightening');
      else if (S.state === 'crushed') v.say('bad', `Nearly ${ui.fmt(tonnes(35) / 10) * 10} tonnes, more than twice the design load. The top of the arch is squeezed to ${ui.fmt(S.squeeze)} MPa and the concrete is rated at ${FLOOR.fc}. This is where our floor breaks.`, 'Crushed');
      else if (S.state === 'cracked') v.say('bad', `The strips are cold and slack. The ends slide apart, the middle sinks ${mm} mm and the concrete cracks underneath.`, 'Cracks');
      else if (S.state === 'tooTight') v.say('bad', `With no racks to push back, the strips lift the middle too hard and the top cracks. Warm an empty floor to about ${GENTLE} °C first, put at least ${FIRST} kPa on it, then warm it fully.`, 'Too tight');
      else if (S.state === 'bends') v.say(warmed ? 'warn' : 'bad', `Racks on one half push the line of force ${ui.fmt(Math.abs(S.quarter.e))} mm off centre. Squeezing alone cannot carry that. The floor needs extra bars there.`, 'Bends');
      else if (!warmed) v.say('idle', `Empty and cold. It holds its own weight. An empty floor can only be warmed gently, to about ${GENTLE} °C.`);
      else if (part()) v.say('warn', racksOn === 'none' ? 'That is as hot as an empty floor can go before its top cracks. Put the racks on, then warm it again.' : `The racks are on and nothing has cracked, but the middle is ${mm} mm down. Now warm the strips fully.`, 'First warm done');
      else if (stepped) v.say('ok', `Warmed in two goes, with the racks put on in between, and nothing cracked on the way. The floor weighs ${ui.fmt(own_t, 1)} tonnes and carries ${ui.fmt(tonnes(FLOOR.live))}. A real order has to come from an engineer.`);
      else v.say('ok', `The strips have pulled tight, and they keep their grip once cool. The middle came up ${up} mm and the cracks closed. The floor weighs ${ui.fmt(own_t, 1)} tonnes and carries ${ui.fmt(tonnes(FLOOR.live))}.`);
      main.label(S.state === 'crushed' && phase !== 'heat' ? 'Clear it and start again' : phase === 'cold' ? (racksOn === 'none' ? 'Warm it gently' : 'Warm the strips') : part() ? 'Warm it fully' : phase === 'heat' ? 'Warming the strips' : 'Start again, cold');
    }
    function warm() {
      if (phase === 'heat') return;
      const broke = S.state === 'crushed';
      if ((phase !== 'cold' && !part()) || broke) { if (broke) { racksOn = 'all'; ui_.racks.set('all'); } phase = 'cold'; peak = now = 20; used = 0; warmed = stepped = false; speak(); tags(); return; }
      if (look === 'layers') show('whole');
      target = phase === 'cold' && racksOn === 'none' ? GENTLE : FLOOR.warm; stepped = part(); now = Math.max(20, now); phase = 'heat'; sound.play('whoosh'); speak(); tags();
      if (calm) { peak = now = target; finish(); }
    }
    function finish() { used += energy(target); phase = 'cool'; warmed = true; sound.play('clunk'); speak(); tags(); done('floor'); }
    function show(x) { look = x; ui_.look.set(x); tags(); fly({ time: 1.4, ...VIEW[x]() }); }
    function jump() {
      if ((hop >= 0 && hop < 0.7) || (S.state === 'crushed' && phase !== 'heat')) return;
      if (look === 'layers') show('whole');
      hop = 0; ui_.bars.hidden = false; if (calm) land();
    }
    function land() {
      const a = warmed ? firm : slack, half = part(); sound.play('thud'); amp = calm ? 0 : 0.2 * (a / slack); U.uPh.value = 0;
      T.jump.text(half ? 'Bounce not worked out half warmed' : warmed ? `${ui.fmt(a, 1)}% g. Steady underfoot` : `${ui.fmt(a, 1)}% g. Like a springy footbridge`); T.jump.el.className = `tag ${half ? '' : warmed ? 'ok' : 'bad'}`; T.jump.visible = true; jumped = 0;
    }
    let amp = 0, jumped = 99, T = {};
    const P = { jump: V(0, TOP + 2.1, Z + 0.75), strip: V(2.6, TOP - 0.34, Z + 1.5), arch: V(-1.7, TOP - 0.03, Z + 1.5), duct: V(-HOLE + 0.1, TOP - 0.05, Z + 2.2), crack: V(0, TOP - 0.02, Z + 1.5), pack: V(-1.5, 1.02, Z + 2.1) };
    const E = [V(2.9, 0, Z + 1.5), V(-2.6, 0, Z + 1.5), V(0.9, 0, Z + 1.5), V(-3, 0, Z + 1.5), V(1.6, 0, Z + 1.5)];
    function tags() {
      if (!T.arch) return;
      const whole = look === 'whole', broke = S.state === 'crushed' && phase !== 'heat', mm = Math.round(Math.abs(S.drop));
      T.ex.forEach((t) => (t.visible = look === 'layers')); T.pair.forEach((t) => (t.visible = look === 'pair'));
      T.strip.visible = whole && !broke; T.duct.visible = whole && !broke && innerWidth > 1000; T.arch.visible = whole && !broke && S.state !== 'bends'; T.pack.visible = whole && !broke && (phase === 'cold' || part());
      const say = phase === 'heat' ? '' : { cracked: `Down ${mm} mm and cracked`, crushed: 'Crushed here', tooTight: `Up ${mm} mm, top cracked`, bends: 'Force leaves the middle', over: `Down ${mm} mm, no cracks`, tight: !warmed ? '' : racksOn === 'none' ? `Up ${mm} mm, no cracks` : stepped ? `Only ${mm} mm down, no cracks` : `Back up ${rose()} mm` }[S.state] ?? '';
      T.crack.visible = whole && !!say; T.crack.text(say); T.crack.el.className = `tag ${{ tight: 'ok', over: '' }[S.state] ?? 'bad'}`; T.crack.at.x = S.state === 'bends' ? -2.25 : 0;
      T.strip.el.className = phase === 'heat' ? 'tag hot' : 'tag';
      T.strip.text(phase === 'heat' ? `${ui.fmt(now)} °C and pulling` : warmed ? `Locked: ${ui.fmt(S.P / FLOOR.g)} tonnes of pull` : 'Memory steel, slack');
      if (!(jumped < 6) || S.state === 'crushed') T.jump.visible = false;
    }

    let read = 20; const showHeat = () => { const n = Math.round(now); if (n !== read) dial.text(`${(read = n)} °C`); };
    function pose(dt, t) {
      showHeat();
      const fast = (a, b, r) => (calm ? b : damp(a, b, r, dt));
      const goal = +(look === 'layers'); k = fast(k, goal, 5); if (Math.abs(k - goal) < 2e-3) k = goal;
      layers.forEach(([o, y]) => { o.position.y = y * k * gap; });
      const near = k < 0.02, broken = near && S.state === 'crushed' && phase !== 'heat'; man.visible = near; beads.visible = near && fold < 0.05; beside.visible = rulers.visible = look === 'pair'; string.visible = near && look === 'whole'; fence.visible = look !== 'pair';
      sag = fast(sag, (S.drop * BIG) / 1000, 7); U.uSag.value = sag * (1 - k); sway = fast(sway, (S.sway * BIG) / 1000, 7); U.uSway.value = sway * (1 - k);
      if (broken && fold === 0) { sound.play('crack'); fall = 0; fold = 0.001; } if (broken) { fall += dt; const f = calm ? 1.35 : 4.6 * fall * fall; if (f >= 1.35 && fold < 1.35) { sound.play('thud'); dust.amount = calm ? 0 : 1; } fold = Math.min(1.35, f); } else fold = fold < 0.002 ? 0 : fast(fold, 0, 6);
      U.uFold.value = fold * (1 - k); dust.visible = dust.amount > 0.02; dust.amount *= calm ? 1 : Math.exp(-dt * 0.6); if (!broken) dust.amount = 0; if (dust.visible) dust.tick(dt);
      // Racks arrive from above and ride on the floor
      load.forEach((q, i) => {
        load[i] = near ? fast(q, want(i), 8) : 0; const e = load[i], [x, z] = RX[i], y = bend(x, z), slope = (bend(x + 0.3, z) - bend(x - 0.3, z)) / 0.6;
        d.position.set(x, y + 1.004 + (calm ? 0 : (1 - e) * 2.2), z); d.rotation.set(0, 0, slope); d.scale.setScalar(e < 0.15 ? 1e-4 : Math.min(1, e * 1.6)); d.updateMatrix(); racks.setMatrixAt(i, d.matrix);
      });
      racks.instanceMatrix.needsUpdate = true;
      // Jumping
      let up = 0, squat = 1;
      if (hop >= 0) { const was = hop; hop += dt; if (calm) hop = -1; else { if (hop < 0.22) squat = 1 - hop * 0.8; else if (hop < 0.78) up = 0.62 * (1 - ((hop - 0.5) / 0.28) ** 2); if (was < 0.78 && hop >= 0.78) land(); if (hop > 0.78) squat = 1 - 0.2 * Math.exp(-(hop - 0.78) * 9); if (hop > 1.6) hop = -1; } }
      man.position.y = bend(0, 0.75) + Math.max(0, up); man.scale.y = squat; P.jump.y = TOP + 2 + bend(0, 0.75); P.crack.y = TOP - 0.02 + bend(P.crack.x, 1.5); P.strip.y = TOP - 0.34 + bend(2.6, 1.5); P.arch.y = TOP - 0.03 + bend(-1.7, 1.5);
      amp *= Math.exp(-dt * (warmed ? 3.2 : 0.8)); U.uAmp.value = amp * (1 - k); U.uPh.value += dt * (warmed ? 26 : 12);
      jumped += dt; if (jumped > 6 && T.jump?.visible) T.jump.visible = false;
      // The line of force, green in the middle third of the arch and red outside it
      u = (u + (calm ? 0 : dt * 0.035)) % (1 / NB); const o = { ...CASE[racksOn], T: peak };
      for (let i = 0; i < NB && near; i++) {
        const half = NB / 2, s = (i % half) / half + u * 2, r = i < half ? 0.5 + (s % 1) * 0.5 : 0.5 - (s % 1) * 0.5, h = 0.004, y = (q) => lineY(q, o), x = (r - 0.5) * L, off = Math.abs(thrustLine(r, o) - arch(r)) * 1000;
        d.scale.setScalar(1); d.position.set(x, y(r) + bend(x, 1.5), 1.5 + 0.022); d.rotation.set(0, 0, Math.atan2(y(Math.min(1, r + h)) - y(Math.max(0, r - h)), 2 * h * L)); d.updateMatrix(); beads.setMatrixAt(i, d.matrix); beads.setColorAt(i, off > S.kern ? bad : good);
      }
      beads.instanceMatrix.needsUpdate = true; beads.instanceColor.needsUpdate = true;
      // Cracks: from below when slack, from above when too tight
      const slackCrack = S.side === 'under' ? clamp((S.tension - RUPTURE) / 10) : 0, tightCrack = S.side === 'top' ? clamp((S.tension - RUPTURE) / 10) : 0;
      gape = fast(gape, near ? slackCrack : 0, 7); gapeTop = fast(gapeTop, near ? tightCrack : 0, 7);
      cracks.visible = gape > 0.01; top.visible = gapeTop > 0.01;
      if (cracks.visible) { for (let i = 0; i < 20; i++) { const x = CX[i % 5]; d.position.set(x, -depth(x) - 0.004, RIBS[Math.floor(i / 5)]); d.rotation.set(0, 0, 0); d.scale.set(0.055 * gape * (1 - Math.abs(x) * 0.4), 0.105 * Math.min(1, gape * 2), 1); d.updateMatrix(); cracks.setMatrixAt(i, d.matrix); } cracks.instanceMatrix.needsUpdate = true; }
      if (top.visible) { for (let i = 0; i < 5; i++) { d.position.set(CX[i], 0.002, 0); d.rotation.set(0, 0, 0); d.scale.set(0.05 * gapeTop, 10, 1.004); d.updateMatrix(); top.setMatrixAt(i, d.matrix); } top.instanceMatrix.needsUpdate = true; }
      // Crushed crown sheds chips
      crush = broken ? (calm ? 9 : crush + dt) : 0; chips.visible = crush > 0;
      if (chips.visible) { bit.forEach((b, i) => { const s = Math.max(0, crush - b.t), y = Math.max(-TOP + 0.03, -0.16 - sag - 4.9 * s * s), f = Math.min(s, Math.sqrt((TOP - 0.2) / 4.9)); d.position.set(b.x + b.vx * f, y, b.z + b.vz * f); d.rotation.set(i + f * 7, i * 2, f * 5); d.scale.setScalar(b.s); d.updateMatrix(); chips.setMatrixAt(i, d.matrix); }); chips.instanceMatrix.needsUpdate = true; }
      // Heat in the strips
      const hot = clamp((now - 20) / (FLOOR.warm - 20)); heat(0.62 + 0.3 * hot, M.memory.emissive); M.memory.emissiveIntensity = hot * 1.3; halo.opacity = 0.42 * hot; glow.visible = hot > 0.02;
      lamp.color.set(phase === 'heat' ? C.warm : phase === 'cool' ? C.good : C.steel);
    }
    let gap = 1, gape = 0, gapeTop = 0, fold = 0, fall = 0, sway = 0;
    const dust = puffs(V(0, 0.1, Z), { n: 26, rise: 1.6, spread: 3, size: 0.55, color: 0xd9d2c4, opacity: 0.4, speed: 2 }); dust.amount = 0; g.add(dust);
    const lineY = (r, o) => { const a = arch(r); return -0.34 + a * (0.2825 / FLOOR.rise) + (thrustLine(r, o) - a) * BIG; };

    return {
      group: g,
      enter(here, el) {
        const v = ui.verdict(), nums = ui.readouts({ T: ['Strips now', '°C'], P: ['Pull locked in', 'tonnes'], E: ['Electricity', 'kWh'] });
        const main = ui.button('Warm the strips', warm, { kind: 'main' });
        const bars = ui.bars({ title: 'How much the floor shakes, % of gravity', max: 2.6, limit: { value: LIMIT, text: `Limit ${LIMIT}` }, rows: [{ id: 'a', name: 'Cold', value: slack, text: ui.fmt(slack, 2) }, { id: 'b', name: 'Warmed', value: firm, text: ui.fmt(firm, 2), kind: 'ours' }] }); bars.hidden = true;
        const see = ui.choice({ label: 'Look at it', options: [['whole', 'Whole'], ['layers', 'In layers'], ['pair', 'Beside an ordinary one']], value: look, onChange: show });
        const racks = ui.choice({ label: 'Racks on top', options: [['none', 'None'], ['half', 'One half'], ['all', 'Full'], ['many', 'Too many']], value: racksOn, onChange: (x) => { racksOn = x; sound.play('thud'); speak(); tags(); } });
        ui_ = { v, nums, main, bars, racks, look: see };
        el.append(ui.row(main, ui.button('Jump on it', jump)), v, nums, bars,
          racks, see, ui.note(`The yellow string marks level. Sag and the force line are drawn ${BIG} times larger, the bounce larger still. The colour shows heat: real steel does not glow at 175 °C.`));
        T = {
          jump: here.tag('', P.jump, { prio: 9 }), strip: here.tag('Memory steel, slack', P.strip, { prio: 7 }), arch: here.tag('Concrete arch', P.arch, { prio: 5 }), duct: here.tag('Small duct', P.duct, { prio: 4 }), crack: here.tag('', P.crack, { prio: 8, cls: 'tag bad' }), pack: here.tag('Press to warm', P.pack, { prio: 6, cls: 'tag hot' }),
          ex: ['Memory steel, 4 pairs of strips', 'Carbon strips', 'Carbon frames hold the holes open', 'Pan, 3 mm thick. It stays', `Concrete, ${ui.fmt(F.equivalent_concrete_thickness_mm)} mm if spread flat`].map((s, i) => here.tag(s, E[i], { prio: 6, solid: true })),
          pair: [here.tag(small() ? 'Ours: 380 mm, small ducts inside' : `Ours: 380 mm with small ducts inside, ${ui.fmt(own_t, 1)} tonnes`, V(L / 2, TOP + (small() ? -1.1 : 0.05), Z + 0.1), { cls: 'tag ok', prio: 9 }), here.tag(small() ? 'Ordinary: 660 mm with ceiling' : `Ordinary: 660 mm with ducts and ceiling, ${ui.fmt(old_t, 1)} tonnes`, V(L / 2, TOP + 0.05, Z - 4.1), { cls: 'tag bad', prio: 9 })],
        };
        gap = small() ? 1.8 : 1; E[1].x = E[3].x = small() ? -1.9 : -2.8; [0, 0.42, 0.86, 1.42, 2.05].forEach((y, i) => (E[i].y = TOP + y * gap + [TIE + 0.03, TIE + 0.03, -0.1, -0.05, 0][i]));
        here.onClick(man, jump); here.onClick(pack, warm); here.onClick(memory, warm);
        speak(); tags(); pose(1, 0);
      },
      tick(dt, t) {
        if (phase === 'heat') { now = Math.min(target, now + dt * (now < 50 ? 90 : 38)); peak = Math.max(peak, now); speak(); T.strip.text(`${ui.fmt(now)} °C and pulling`); if (now >= target) finish(); }
        else if (phase === 'cool' && now > 20 && !calm) { now = Math.max(20, now - dt * 38); ui_?.nums.set({ T: ui.fmt(now) }); }
        pose(dt, t);
      },
      exit() { phase = 'cold'; peak = now = 20; used = 0; warmed = stepped = false; racksOn = 'all'; look = 'whole'; hop = -1; amp = 0; ui_ = null; T = {}; S = state(); },
    };
  },

  hood: [
    { h: 'Why an arch needs so little', p: 'A flat slab bends: the top squeezes, the bottom stretches, and the concrete in between does little. In an arch with the right curve all of it squeezes. For an even load that curve is a parabola, and the bending works out to nothing at every point.' },
    { eq: 'M(x) = w x (L − x)/2\n       − H · 4 f x (L − x)/L² = 0\nH = w L² / (8 f)\nL = 9 m span, f = 0.285 m rise, w = load per metre, H = thrust' },
    { h: 'What the tie does', p: 'The thrust H pushes the ends outward, and the tie holds them. Any tie stretches, and then the arch flattens and bends. Pulling the tie tight beforehand cancels the stretch. With χ the ratio of arch to tie stiffness and P the pull locked in by the strips:' },
    { eq: 'H = (wL²/8f + χP) / (1 + χ)\nP = 4 × 980 mm²\n    × 435 tanh((T − 50)/58) MPa\nat 175 °C: 423.5 MPa, H = 1,895 kN, crown squeeze 13.7 MPa of 22.5 allowed' },
    'With a tie of plain glass fibre the same sum gives 189 MPa of stretch at the crown. Concrete cracks at 4.4.',
    { h: 'How far the middle moves', p: 'The crown drop is our own step from the same model, using the bent shape in funi-floors’ [mechanics note](https://github.com/aska-physical/funi-floors/blob/1b258f4302f5599af3c87ec1cbb111c88ca77f21/MECHANICS.md). If the ends spread by s, the middle falls by v. At full load that is 107 mm with cold strips and 14 mm after warming.' },
    { eq: 'v = 25 L s / (128 f)' },
    'With racks on one half, that half goes down and the other comes up. We treat each half as a beam of its own under half the lopsided load.',
    { h: 'Why a light floor does not bounce', p: 'Light floors usually shake underfoot. The answer is to be stiff enough that nobody’s step can keep time with it. The figures here are for one person walking, the check in AISC Design Guide 11, with 1 kPa of light load on the floor. The jump is only for show, and its ripple is scaled by those figures.' },
    { table: [['', 'Strips cold', 'Warmed', 'Limit'], [['Natural beat', '3.26 Hz', '8.62 Hz', 'at least 8'], ['Shake', '2.415% g', '0.308% g', 'at most 0.5'], ['Damping used', '2.5%', '3%', '']]] },
    { h: 'Holes for the ducts', p: 'A plain 200 mm hole through the ribs leaves 22.5 kN of shear strength. A quarter of the way along the span 186 kN is needed. An eight-sided carbon frame carries the force round the hole along its 45° sides. The strength of that frame was marked down after we pinned our figures. It still passes at that point. The last tab has the result, and what is still open about these holes.' },
    { h: 'Racks on one half', p: 'The green beads show the line of force, by calculation. While it stays in the middle third of the rib, within 19 mm of centre, the rib is squeezed all over. Beyond that the beads turn red, and one edge is stretched.' },
    { h: 'What is drawn and not computed', p: 'The speed of the warming, the number and width of the cracks, the way the ripple spreads, and the fall when the crown is crushed.' },
  ],
};
