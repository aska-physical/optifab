// The campus: one 10 MW, two-storey building on a 50 m square plan, its plant yard and the ground under it.
// Main dimensions come from the funi-frame certificate. Room layout, rack count and colours are choices made
// for this model. Every visible thing belongs to a named part, so a station can show, fade or hide it.
import { THREE, V, C, mat, own, box, cyl, group, pipe, path, slabShape, many, flow, puffs, person, sign, smooth, clamp, lerp } from './kit.js';

export const DIM = {
  half: 25, storey: 5.45, roofBase: 10.9, vault: 1.48, rise: 1.35, span: 24.5, floorDepth: 0.38, grid: [-18, -9, 0, 9, 18],
  ground: 0, level1: 5.45, soil: { x: 66, z: 46, depth: 36 },
};
/** The colours of the evidence view, by status in data/unit.json. */
export const STATUS = {
  checked: 0x12a150, designed: 0x2f7fe0, tested_code: 0x7a5be0, research: 0xb05fd0, specified: 0x5f8fa3,
  in_progress: 0x35b5b0, rule: 0x9aa5ab, idea: 0xffa01f, missing: 0xe02f2f, none: 0xd9dcdd,
};

export function createBuilding(world) {
  const { scene } = world;
  const parts = {};      // name -> { g, el, home }
  const flows = {};      // name -> [flow]
  /** Register a part. `el` is its element in data/unit.json, `build` its slot in the construction sequence. */
  function part(name, el, build, ...kids) {
    const g = group(...kids); g.name = name; scene.add(g);
    parts[name] = { name, g, el, build, home: g.position.clone(), state: 'show' };
    return g;
  }

  // =============================================================== the ground
  const S = DIM.soil;
  const strata = [
    [0, 5, C.soil1, 0.5], [5, 13, C.soil2, 0.9], [13, 21, C.soil3, 1.1], [21, 30, C.aquifer, 0.8], [30, S.depth, C.rock, 0],
  ];
  const wave = (x, z, a, k) => a * (Math.sin(x * 0.07 + k * 2.1) + Math.cos(z * 0.09 + k * 1.3) + 0.5 * Math.sin((x + z) * 0.21 + k)) * 0.5;
  const soilMats = [];
  const soil = strata.map(([y0, y1, color, amp], k) => {
    const pts = [], idx = [], N = 44, M = 32;
    const ring = [];
    for (let i = 0; i <= N; i++) ring.push([lerp(-S.x, S.x, i / N), S.z]);
    for (let i = 1; i <= M; i++) ring.push([S.x, lerp(S.z, -S.z, i / M)]);
    for (let i = 1; i <= N; i++) ring.push([lerp(S.x, -S.x, i / N), -S.z]);
    for (let i = 1; i <= M; i++) ring.push([-S.x, lerp(-S.z, S.z, i / M)]);
    const up = strata[k - 1]?.[3] ?? 0;
    ring.forEach(([x, z]) => pts.push(x, -y0 - (k ? wave(x, z, up, k - 1) : 0.4), z, x, -y1 - wave(x, z, amp, k), z));
    for (let i = 0; i < ring.length - 1; i++) { const a = i * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(pts, 3)); g.setIndex(idx); g.computeVertexNormals();
    const m = own(color, { side: THREE.DoubleSide, roughness: 1 }); soilMats.push(m);
    const o = new THREE.Mesh(g, m); o.receiveShadow = true; return o;
  });
  const topMat = own(C.apron, { roughness: 1 }); soilMats.push(topMat);
  const top = box(S.x * 2, 0.4, S.z * 2, topMat, 0, -0.42);
  top.castShadow = false;
  const yardGround = group(
    top,
    box(S.x * 2, 0.04, 9, own(C.road, { roughness: 1 }), 0, -0.03, 38.5),
    many(new THREE.BoxGeometry(3, 0.02, 0.18), 'white', 18, (i, d) => d.position.set(-62 + i * 7.3, 0.03, 38.5)),
  );
  part('soil', 'G2', [0, 0], ...soil);
  part('site', null, [0, 0], yardGround);

  // 200 thermo-active piles, 25 m long, on a 20 by 10 grid
  const pileMat = own(0xd9d4c8);
  part('piles', 'G2', [0.02, 0.12], many(new THREE.CylinderGeometry(0.3, 0.3, 25, 10), pileMat, 200, (i, d) => {
    d.position.set(-23.75 + (i % 20) * 2.5, -13.4, -22.5 + Math.floor(i / 20) * 5);
  }));
  // Two wells into the water-bearing sand
  const wells = part('wells', 'G2', [0.04, 0.14]);
  [[56, -30, 'hot'], [56, 26, 'cold']].forEach(([x, z, c]) => wells.add(
    cyl(0.28, 27, c, x, -27, z), cyl(0.5, 5, 'steel', x, -28, z), cyl(1.1, 0.5, 'concrete', x, 0, z), cyl(0.45, 1.2, 'galv', x, 0.5, z),
    box(0.9, 0.5, 0.5, c, x, 1.7, z),
  ));

  // ============================================================ ground storey
  const H = DIM.half;
  part('slab', 'S1', [0.1, 0.18], box(50, 0.38, 50, 'slab', 0, -0.38), box(50.8, 0.3, 50.8, 'concreteDark', 0, -0.42));
  const colGrid = DIM.grid.flatMap((x) => DIM.grid.map((z) => [x, z]));
  const colH = DIM.storey - DIM.floorDepth;
  const columns0 = part('columns0', 'S2', [0.16, 0.26],
    many(new THREE.BoxGeometry(0.5, colH, 0.5), 'concrete', 25, (i, d) => d.position.set(colGrid[i][0], colH / 2, colGrid[i][1])));
  part('collars', 'S1', [0.24, 0.3],
    many(new THREE.BoxGeometry(0.74, 0.16, 0.74), 'memory', 25, (i, d) => d.position.set(colGrid[i][0], colH - 0.12, colGrid[i][1])),
    many(new THREE.BoxGeometry(0.66, 0.34, 0.66), 'carbon', 25, (i, d) => d.position.set(colGrid[i][0], colH - 0.42, colGrid[i][1])));

  // ============================================================ the arch floor
  // Ribs run along x between columns. Their underside is an arch; octagonal holes let small ducts and pipes through.
  const oct = (cx, cy, r) => Array.from({ length: 8 }, (_, i) => { const a = Math.PI / 8 + (i * Math.PI) / 4; return [cx + r * Math.cos(a), cy + r * Math.sin(a)]; });
  function ribGeo(L) {
    const n = 28, top_ = [[0, -0.05], [0, -0.38]];
    for (let i = 0; i <= n; i++) { const u = i / n; top_.push([0.25 + u * (L - 0.5), -0.38 + 0.265 * (1 - (2 * u - 1) ** 2)]); }
    top_.push([L, -0.38], [L, -0.05]);
    const m = slabShape(top_, 0.075, 'concrete', [oct(0.72, -0.2, 0.085), oct(L - 0.72, -0.2, 0.085)]);
    return m.geometry;
  }
  const bays = [[-25, 7], [-18, 9], [-9, 9], [0, 9], [9, 9], [18, 7]];
  function archFloor(y) {
    const g = group(box(50, 0.055, 50, 'slab', 0, -0.055), many(new THREE.BoxGeometry(50, 0.006, 0.03), 'concreteDark', 16, (i, d) => d.position.set(0, 0.002, -22.5 + i * 3)));
    for (const L of [7, 9]) {
      const xs = bays.filter((b) => b[1] === L), n = 50;
      g.add(many(ribGeo(L), 'concrete', xs.length * n, (i, d) => d.position.set(xs[i % xs.length][0], 0, -24.98 + Math.floor(i / xs.length) * 1.0)));
    }
    // Carbon chord and bronze memory-steel strip along the bottom of the ribs
    g.add(many(new THREE.BoxGeometry(50, 0.022, 0.05), 'carbon', 50, (i, d) => d.position.set(0, -0.385, -24.95 + i)));
    g.add(many(new THREE.BoxGeometry(50, 0.012, 0.09), 'memory', 50, (i, d) => d.position.set(0, -0.4, -24.85 + i)));
    g.position.y = y; return g;
  }
  part('floor1', 'S1', [0.28, 0.42], archFloor(DIM.level1));
  // Small ducts and pipes threaded through the holes, 140 mm at most. They belong to the floor, so they lift and fade with it.
  const HOLE = -0.2, THREADS = [
    ['galv', 0.072, [-17.28, -8.28, 0.72, 8.28]], ['cold', 0.06, [-9.72, -0.72, 9.72, 24.28]], ['hot', 0.06, [-18.72, 17.28]],
  ];
  const threads = group(...THREADS.map(([m, r, xs]) => many(new THREE.CylinderGeometry(r, r, 49.4, 14).rotateX(Math.PI / 2), m, xs.length, (i, d) => d.position.set(xs[i], DIM.level1 + HOLE, 0))));
  parts.floor1.g.add(threads);

  // =================================================================== racks
  const rackGeo = new THREE.BoxGeometry(1.15, 2.35, 1.2);
  const face = document.createElement('canvas'); face.width = 64; face.height = 128;
  const fg = face.getContext('2d'); fg.fillStyle = '#000'; fg.fillRect(0, 0, 64, 128);
  for (let y = 4; y < 124; y += 5) for (let x = 6; x < 58; x += 5) if ((x * 7 + y * 13) % 11 < 5) { fg.fillStyle = (x + y * 3) % 7 < 2 ? '#7cf3ff' : (x * y) % 5 < 2 ? '#37d67a' : '#1a86e0'; fg.fillRect(x, y, 3, 1.6); }
  const faceTex = new THREE.CanvasTexture(face); faceTex.colorSpace = THREE.SRGBColorSpace;
  const rackFace = new THREE.MeshStandardMaterial({ color: 0x1b2329, roughness: 0.6, emissive: 0xffffff, emissiveMap: faceTex, emissiveIntensity: 1.1 });
  const rackSide = new THREE.MeshStandardMaterial({ color: 0x27313a, roughness: 0.55 });
  const rackMats = [rackSide, rackSide, rackSide, rackSide, rackFace, rackFace];
  const pairs = [-13.5, -4.5, 4.5, 13.5];
  function rackSpots(perRow) {
    const out = [];
    for (const z of pairs) for (const s of [-1, 1]) for (let i = 0; i < perRow; i++) { const bay = i < Math.ceil(perRow / 2) ? -9 : 0; out.push([bay + 1.15 + (i % Math.ceil(perRow / 2)) * 1.32, z + s * 1.75]); }
    return out;
  }
  const hall = {}, lamps = [], ties = [], HOT = 3.6, COLD = 3; // `ties` join a hall to the floor above it. HOT and COLD are the heights of the coolant headers
  const lampMat = own(0xffffff, { roughness: 0.4 }); lampMat.emissive.set(0xfff0d6); lampMat.emissiveIntensity = 0.6;
  function hallParts(k, y, perRow, t0) {
    const spots = rackSpots(perRow);
    const racks = new THREE.InstancedMesh(rackGeo, rackMats, spots.length), d = new THREE.Object3D();
    spots.forEach(([x, z], i) => { d.position.set(x + 0.6, 1.175, z); d.updateMatrix(); racks.setMatrixAt(i, d.matrix); });
    racks.castShadow = racks.receiveShadow = true; racks.computeBoundingSphere();
    const R = part(`racks${k}`, 'H2', [t0, t0 + 0.05], racks); R.position.y = y; parts[`racks${k}`].home.y = y;
    // Power and network cabinets on the left, coolant units on the right
    const power = many(new THREE.BoxGeometry(1, 2.2, 0.9), 'steel', 24, (i, q) => q.position.set(-22.8 + (i % 6) * 1.06, 1.1, [-19, -14, -10.4, -4][Math.floor(i / 6)]));
    const trays = many(new THREE.BoxGeometry(34, 0.12, 0.5), 'galv', 4, (i, q) => q.position.set(-6.5, 3.55, pairs[i]));
    const E = part(`power${k}`, 'H2', [t0, t0 + 0.05], power, trays); E.position.y = y; parts[`power${k}`].home.y = y;
    const P = part(`pipes${k}`, 'H1', [t0 - 0.03, t0 + 0.02]); P.position.y = y; parts[`pipes${k}`].home.y = y;
    flows[`hot${k}`] = []; flows[`cold${k}`] = [];
    const cap = (m, r, x, y, z, turn = 0) => { const o = cyl(r * 1.25, 0.1, m, x, y - 0.05, z, r * 1.25, 18); if (turn) o.rotation[turn === 'x' ? 'z' : 'x'] = Math.PI / 2; return o; };
    for (const z of pairs) {
      P.add(box(1.6, 2.1, 1.1, 'white', 12.6, 0, z), box(1.62, 0.3, 1.12, 'cool', 12.6, 1.5, z));
      const hot = path([[-8, 2.95, z - 0.45], [12.2, 2.95, z - 0.45], [12.2, 2.05, z - 0.45]]);
      const cold = path([[13, 2.05, z + 0.45], [13, 2.75, z + 0.45], [-8, 2.75, z + 0.45]]);
      // On to the headers at high level, so people and racks pass underneath
      const hot2 = path([[13.1, 2.05, z - 0.3], [13.1, HOT, z - 0.3], [20.6, HOT, z - 0.3]]), cold2 = path([[21.4, COLD, z + 0.1], [12.6, COLD, z + 0.1], [12.6, 2.05, z + 0.1]]);
      P.add(pipe(hot, 0.13, 'hot'), pipe(cold, 0.13, 'cold'), pipe(hot2, 0.13, 'hot'), pipe(cold2, 0.13, 'cold'));
      if (z !== 4.5) P.add(cap('hot', 0.13, -8, 2.95, z - 0.45, 'x'), cap('cold', 0.13, -8, 2.75, z + 0.45, 'x'));
      flows[`hot${k}`].push(hot, hot2); flows[`cold${k}`].push(cold2, cold);
    }
    for (const [m, x, h] of [['hot', 20.6, HOT], ['cold', 21.4, COLD]]) {
      P.add(pipe([[x, h, -14.4], [x, h, 14.4]], 0.24, m), cap(m, 0.24, x, h, -14.4, 'z'), cap(m, 0.24, x, h, 14.4, 'z'));
      if (k) P.add(cyl(0.2, DIM.storey, m, x, h - DIM.storey, -12.45)); // the riser from the storey below
    }
    // The first aisle's pipes run on to the air unit
    P.add(pipe([[-8, 2.95, 4.05], [-20.7, 2.95, 4.05], [-20.7, 1.7, 4.05], [-21.6, 1.7, 4.05]], 0.13, 'hot'), pipe([[-8, 2.75, 4.95], [-20.7, 2.75, 4.95], [-20.7, 1.1, 4.95], [-21.6, 1.1, 4.95]], 0.13, 'cold'));
    if (!k) { // branches up to the small pipes in the rib holes
      const up = group(); up.name = 'ties'; ties.push(up); P.add(up);
      for (const z of pairs) for (const x of [-0.72, 9.72]) up.add(cyl(0.05, 2.5, 'cold', x, 2.75, z + 0.45, 0.05, 10));
      up.add(pipe([[20.6, HOT, -11.45], [20.6, 5.25, -11.45], [17.28, 5.25, -11.45]], 0.06, 'hot'), pipe([[21.4, COLD, -10.45], [21.4, 5.25, -10.45], [24.28, 5.25, -10.45]], 0.06, 'cold'));
    }
    // Air: one unit a storey, two mains over the aisles and clear of every column, and 200 mm branches.
    const D = part(`ducts${k}`, 'N1', [t0 - 0.05, t0]), M = 7.5, h = 4.55, end = 16.4;
    D.add(box(2.4, 0.12, 5, 'carbon', -22.8, 0, 6.2), box(2.3, 2.4, 4.9, 'white', -22.8, 0.12, 6.2), many(new THREE.BoxGeometry(2.33, 2.3, 0.03), 'concreteDark', 3, (i, q) => q.position.set(-22.8, 1.32, 4.98 + i * 1.22)),
      many(new THREE.BoxGeometry(0.05, 0.05, 0.98), 'steel', 14, (i, q) => q.position.set(-21.63, 0.6 + i * 0.115, 7.95)), box(0.03, 1.75, 1.04, 'carbon', -21.65, 0.52, 7.95), box(0.04, 0.3, 4.92, 'cool', -21.645, 2.12, 6.2));
    const run = (pts, r) => { // straight lengths, joined by bends
      const p = pts.map((q) => V(...q)), R = r * 1.7; let from = p[0];
      const straight = (a, b) => { const o = new THREE.Mesh(new THREE.CylinderGeometry(r, r, a.distanceTo(b), 20), mat('galv')); o.position.lerpVectors(a, b, 0.5); o.quaternion.setFromUnitVectors(V(0, 1, 0), b.clone().sub(a).normalize()); D.add(o); };
      for (let i = 1; i < p.length; i++) {
        if (i === p.length - 1) { straight(from, p[i]); break; }
        const a = p[i].clone().addScaledVector(p[i - 1].clone().sub(p[i]).normalize(), R), b = p[i].clone().addScaledVector(p[i + 1].clone().sub(p[i]).normalize(), R);
        straight(from, a); D.add(new THREE.Mesh(new THREE.TubeGeometry(new THREE.QuadraticBezierCurve3(a, p[i], b), 8, r, 20), mat('galv'))); from = b;
      }
    };
    const mains = [[[-22.2, 2.5, M], [-22.2, h, M], [end, h, M]], [[-23.7, 2.5, 5.7], [-23.7, h, 5.7], [-23.7, h, -M], [end, h, -M]]];
    mains.forEach((m) => run(m, 0.34)); flows[`air${k}`] = mains.map((m) => path(m));
    D.add(cap('galv', 0.34, end, h, M, 'x'), cap('galv', 0.34, end, h, -M, 'x'), many(new THREE.CylinderGeometry(0.365, 0.365, 0.05, 20).rotateZ(Math.PI / 2), 'steel', 24, (i, q) => q.position.set(-20 + (i % 12) * 3.1, h, i < 12 ? M : -M)));
    for (const x of [-15, -4.5, 4.5, 15]) for (const s of [-1, 1]) {
      const b = path([[x, h, s * M], [x, h, s * 14.6], [x, 3.9, s * 14.6]]), o = pipe(b, 0.1, 'galv', 14); D.add(o, box(0.7, 0.08, 0.7, 'white', x, 3.82, s * 14.6));
      flows[`air${k}`].push(b); if (x === 4.5 && s === 1) o.name = 'sensorDuct'; // the tour opens this one up
    }
    if (!k) { const up = group(); up.name = 'ties'; ties.push(up); D.add(up); for (const x of [-17.28, -8.28, 0.72, 8.28]) for (const s of [-1, 1]) up.add(cyl(0.07, 0.72, 'galv', x, h, s * M, 0.07, 14)); }
    // Rods that carry the trays, pipes and mains from the floor or roof above
    const above = (x) => (k ? DIM.storey + 1.35 * (1 - (2 * ((x + 24.75) % 25) / 24.5 - 1) ** 2) - 0.2 : 5.36), rods = [];
    for (const z of pairs) for (const x of [-21, -13, -5, 3, 9.2]) rods.push([x, 3.6, z - 0.2], [x, 3.6, z + 0.2]);
    for (const z of [-13, -2, 2, 13]) rods.push([20.6, HOT + 0.2, z], [21.4, COLD + 0.2, z]);
    for (const s of [-1, 1]) for (const x of [-16.9, -7.6, 1.7, 11]) rods.push([x, h + 0.3, s * M - 0.3], [x, h + 0.3, s * M + 0.3]);
    const rod = many(new THREE.CylinderGeometry(0.014, 0.014, 1, 6), 'steel', rods.length, (i, q) => { const [x, y, z] = rods[i], t = above(x); q.position.set(x, (y + t) / 2, z); q.scale.y = t - y; });
    E.add(rod); ties.push(Object.assign(rod, { above: k }));
    D.position.y = y; parts[`ducts${k}`].home.y = y;
    // Two lamps a storey that come on at night. The strips they stand for hang from the floor and roof above.
    const L = part(`lights${k}`, null, [t0 - 0.05, t0]);
    for (const x of [-13, 9]) { const p = new THREE.PointLight(0xffe2b8, 0, 34, 1.4); p.position.set(x, 4.2, 3); L.add(p); lamps.push(p); }
    L.position.y = y; parts[`lights${k}`].home.y = y;
    hall[k] = { racks, spots };
  }
  hallParts(0, 0, 8, 0.72);
  hallParts(1, DIM.level1, 7, 0.78);

  // ============================================================ upper storey
  const upH = DIM.roofBase - DIM.level1;
  part('columns1', 'S2', [0.4, 0.48], many(new THREE.BoxGeometry(0.5, upH, 0.5), 'concrete', 5, (i, d) => d.position.set(0, DIM.level1 + upH / 2, DIM.grid[i])),
    box(0.4, 0.5, 50, 'concrete', 0, DIM.roofBase - 0.5));
  // Control room: glass box in the front left corner of the upper hall
  const screenMat = own(0x0d2a3a, { roughness: 0.4 }); screenMat.emissive.set(0x1f9fd6); screenMat.emissiveIntensity = 0.5;
  const control = part('control', 'R1', [0.84, 0.88],
    box(10.5, 0.12, 9.5, 'white', 0, 3.2, 0), box(0.06, 3.2, 9.5, 'glass', 5.2, 0, 0), box(10.5, 3.2, 0.06, 'glass', 0, 0, -4.7),
    box(5.6, 2.1, 0.12, screenMat, -0.2, 0.9, -4.3),
    box(1.8, 0.75, 0.8, 'white', -2.2, 0, 1.2), box(1.8, 0.75, 0.8, 'white', 1, 0, 1.2),
    box(0.7, 0.42, 0.04, screenMat, -2.2, 0.78, 1), box(0.7, 0.42, 0.04, screenMat, 1, 0.78, 1),
    person(-2.2, 0, 2, Math.PI), person(1.6, 0, 2.1, Math.PI + 0.3));
  control.position.set(-18.6, DIM.level1, 19.2); parts.control.home.copy(control.position);

  // =================================================================== walls
  const wallMat = own(0xfbfaf6), glassMat = mat('glass', { opacity: 0.35, roughness: 0.1 });
  const arc = (u) => DIM.rise * (1 - (2 * u - 1) ** 2);
  function wall(name, turn, panels) {
    const g = part(name, 'S2', [0.5, 0.6]);
    const solid = [], glass = [];
    for (let i = 0; i < 17; i++) { const x = -24 + i * 3; (panels(x, i) ? glass : solid).push(x); }
    g.add(many(new THREE.BoxGeometry(2.94, 10.9, 0.26), wallMat, solid.length, (i, d) => d.position.set(solid[i], 5.45, 0)),
      many(new THREE.BoxGeometry(3.02, 10.86, 0.18), 'concreteDark', solid.length, (i, d) => d.position.set(solid[i], 5.45, 0)));
    if (glass.length) g.add(
      many(new THREE.BoxGeometry(2.94, 4.6, 0.12), glassMat, glass.length * 2, (i, d) => d.position.set(glass[i % glass.length], i < glass.length ? 2.6 : 8.05, 0)),
      many(new THREE.BoxGeometry(2.94, 0.85, 0.26), wallMat, glass.length, (i, d) => d.position.set(glass[i], 5.33, 0)),
      many(new THREE.BoxGeometry(2.94, 0.55, 0.26), wallMat, glass.length, (i, d) => d.position.set(glass[i], 10.62, 0)));
    g.add(box(50.5, 0.5, 0.32, 'hot', 0, 0, 0.0));
    if (name === 'wallFront' || name === 'wallBack') { // the gable closes the two arched roof ends
      const top = [[-25, -0.05]];
      for (const x0 of [-24.75, 0.25]) for (let i = 0; i <= 24; i++) top.push([x0 + (i / 24) * DIM.span, arc(i / 24)]);
      top.push([25, -0.05]);
      const gable = slabShape(top, 0.24, wallMat); gable.position.set(0, DIM.roofBase, -0.12); g.add(gable);
    }
    g.rotation.y = turn; const p = V(0, 0, H + 0.13).applyAxisAngle(V(0, 1, 0), turn); g.position.copy(p); parts[name].home.copy(p);
    return g;
  }
  const front = wall('wallFront', 0, (x) => x < -11 || Math.abs(x - 6) < 0.1 || Math.abs(x - 3) < 0.1);
  const name = sign('OPTIFAB', { w: 9, h: 2, bg: '#fbfaf6', ink: '#10222b', size: 0.8 }); name.position.set(16.5, 8.6, 0.15); front.add(name);
  wall('wallRight', Math.PI / 2, () => false); wall('wallBack', Math.PI, () => false); wall('wallLeft', -Math.PI / 2, (x, i) => i % 4 === 2);

  // ==================================================================== roof
  const roof = part('roof', 'S2', [0.6, 0.72]);
  function vault() {
    const n = 40, L = DIM.span, out = [];
    for (let i = 0; i <= n; i++) out.push([(i / n) * L, arc(i / n)]);
    for (let i = n; i >= 0; i--) out.push([(i / n) * L, arc(i / n) - 0.22]);
    return out;
  }
  function vaultRib() {
    const n = 32, L = DIM.span, out = [];
    for (let i = 0; i <= n; i++) out.push([(i / n) * L, arc(i / n) - 0.2]);
    for (let i = n; i >= 0; i--) out.push([(i / n) * L, Math.max(arc(i / n) - 0.5, -0.24)]);
    return out;
  }
  const emitter = own(0xdcf1f8, { roughness: 0.18, metalness: 0.35 });
  for (const x0 of [-24.75, 0.25]) {
    const shell = slabShape(vault(), 49.6, 'white'); shell.position.set(x0, 0, -24.8);
    const ribs = many(slabShape(vaultRib(), 0.09, 'concrete').geometry, 'concrete', 33, (i, d) => d.position.set(x0, 0, -24.4 + i * 1.5));
    const ties = many(new THREE.CylinderGeometry(0.05, 0.05, DIM.span, 8).rotateZ(Math.PI / 2), 'carbon', 17, (i, d) => d.position.set(x0 + DIM.span / 2, -0.12, -24 + i * 3));
    const strips = many(new THREE.BoxGeometry(DIM.span, 0.03, 0.16), 'memory', 17, (i, d) => d.position.set(x0 + DIM.span / 2, -0.2, -24 + i * 3));
    const cols = 11;
    const tiles = many(new THREE.BoxGeometry(2.05, 0.05, 2.8), emitter, cols * 16, (i, d) => {
      const u = ((i % cols) + 0.5) / cols; d.position.set(x0 + u * DIM.span, arc(u) + 0.06, -22.5 + Math.floor(i / cols) * 3);
      d.rotation.z = Math.atan((-4 * DIM.rise * (2 * u - 1)) / DIM.span);
    });
    roof.add(shell, ribs, ties, strips, tiles);
  }
  roof.position.y = DIM.roofBase; parts.roof.home.y = DIM.roofBase;

  const strips = (y) => many(new THREE.BoxGeometry(5.4, 0.05, 0.14), lampMat, 30, (i, d) => d.position.set(-20 + (i % 5) * 9, y, -22.5 + Math.floor(i / 5) * 9));
  parts.floor1.g.add(strips(-0.5)); roof.add(strips(-0.45));

  // ============================================================== plant yard
  const chiller = part('chiller', 'H1', [0.86, 0.9],
    box(7.5, 0.3, 4.2, 'concrete'),
  );
  // Two sorbent beds side by side over an evaporator and a condenser
  for (const [z, c] of [[-0.95, 'warm'], [0.95, 'cool']]) {
    const bed = new THREE.Mesh(new THREE.CylinderGeometry(0.85, 0.85, 5.8, 28).rotateZ(Math.PI / 2), mat('white')); bed.position.set(0, 2.55, z); bed.castShadow = bed.receiveShadow = true;
    chiller.add(bed, box(0.5, 1.75, 0.5, c, -3.05, 1.7, z), box(0.5, 1.75, 0.5, c, 3.05, 1.7, z));
  }
  chiller.add(box(5.6, 1.1, 1.5, 'cold', 0, 0.35, -0.95), box(5.6, 1.1, 1.5, 'hot', 0, 0.35, 0.95));
  chiller.position.set(36, 0, -6); parts.chiller.home.copy(chiller.position);

  const pcm = part('pcm', 'G1', [0.86, 0.9]);
  for (let i = 0; i < 3; i++) pcm.add(cyl(1.63, 3.33, 'white', 0, 0.25, i * 4.1 - 4.1, 1.63, 36), cyl(1.68, 0.18, 'cold', 0, 0.8, i * 4.1 - 4.1, 1.68, 36), cyl(1.68, 0.18, 'cold', 0, 3, i * 4.1 - 4.1, 1.68, 36), cyl(1.75, 0.25, 'concrete', 0, 0, i * 4.1 - 4.1, 1.75, 36));
  pcm.position.set(36, 0, 9); parts.pcm.home.copy(pcm.position);

  const basalt = part('basalt', 'G3', [0.86, 0.9]);
  for (const x of [-2.6, 2.6]) basalt.add(cyl(2.1, 0.3, 'concrete', x, 0, 0, 2.1, 36), cyl(1.95, 4.2, 'steel', x, 0.3, 0, 1.95, 36), cyl(1.5, 0.6, 'steel', x, 4.5, 0, 0.6, 36), many(new THREE.TorusGeometry(1.97, 0.05, 6, 40).rotateX(Math.PI / 2), 'galv', 4, (i, d) => d.position.set(x, 0.9 + i * 1.05, 0)));
  const idea = sign('AN IDEA. NOT CONNECTED.', { w: 3.4, h: 0.5, size: 0.62 }); idea.position.set(0, 1.62, 2.4);
  basalt.add(idea, box(3.5, 0.58, 0.06, 'carbon', 0, 1.33, 2.36), many(new THREE.CylinderGeometry(0.03, 0.03, 1.4, 8), 'steel', 2, (i, d) => d.position.set(i * 2.6 - 1.3, 0.7, 2.36)));
  basalt.position.set(50, 0, -18); parts.basalt.home.copy(basalt.position);

  // Pumps and generators on spring plinths
  const plinths = part('plinths', 'S2', [0.86, 0.9]);
  for (const [x, z, k] of [[0, 0, 0], [0, 4.6, 0], [0, 9.2, 1], [0, 14.4, 1]]) {
    const m = group(box(k ? 6.4 : 3.6, 0.35, k ? 2.8 : 2, 'concrete', 0, 0.28), many(new THREE.CylinderGeometry(0.14, 0.14, 0.28, 14), 'memory', 6, (i, d) => d.position.set((i % 3 - 1) * (k ? 2.7 : 1.4), 0.14, (i < 3 ? -1 : 1) * (k ? 1.1 : 0.75))));
    if (k) m.add(box(5.6, 2.3, 2.1, 'white', 0, 0.63), box(5.62, 0.5, 2.12, 'hot', 0, 0.9), cyl(0.2, 1.1, 'steel', 2, 2.9, 0));
    else m.add(box(1.3, 1, 1, 'cold', -0.6, 0.63), box(1.1, 0.8, 0.8, 'steel', 0.7, 0.7));
    m.position.set(x, 0, z); plinths.add(m);
  }
  plinths.position.set(48, 0, 0); parts.plinths.home.copy(plinths.position);

  // Yard pipework: building to chiller, stores and wells
  const yard = part('yardpipes', 'H1', [0.88, 0.92]);
  const Y = {
    hotOut: path([[20.6, HOT, -6.8], [27.2, HOT, -6.8], [27.2, 1.6, -6.8], [32.8, 1.6, -6.8], [32.8, 2.9, -6.8]]),
    coldBack: path([[32.4, 1.1, -5], [27.2, 1.1, -5], [27.2, COLD, -5], [21.4, COLD, -5]]),
    toStore: path([[31, 1.1, -5], [31, 1.1, 9], [34.2, 1.1, 9]]),
    toWell: path([[39.4, 1.9, -6], [43, 1.9, -6], [43, -0.9, -8.6], [43, -0.9, -30], [55.6, -0.9, -30], [55.6, 1.5, -30]]),
    fromWell: path([[55.6, 1.9, 26], [43.8, 1.9, 26], [43.8, 1.9, -4], [39.4, 1.9, -4]]),
  };
  yard.add(pipe(Y.hotOut, 0.24, 'hot'), pipe(Y.coldBack, 0.24, 'cold'), pipe(Y.toStore, 0.2, 'cold'), pipe(Y.toWell, 0.24, 'warm'), pipe(Y.fromWell, 0.24, 'cool'));
  yard.add(many(new THREE.BoxGeometry(0.16, 1.6, 0.6), 'steel', 5, (i, d) => d.position.set(43.8, 0.8, -1 + i * 6)));
  Object.assign(flows, { yard: Y });

  part('substation', 'H2', [0.7, 0.74],
    box(3, 2.6, 2, 'steel', -34, 0.2, -30), box(3, 2.6, 2, 'steel', -40, 0.2, -30), box(14, 0.2, 9, 'concrete', -37, 0, -30),
    many(new THREE.CylinderGeometry(0.12, 0.18, 1.5, 10), 'memory', 6, (i, d) => d.position.set((i < 3 ? -34 : -40) + (i % 3 - 1) * 0.8, 3.5, -30)),
    box(0.12, 9, 0.12, 'steel', -45, 0, -34), box(0.12, 9, 0.12, 'steel', -29, 0, -34), box(16.1, 0.16, 0.16, 'steel', -37, 8.8, -34));

  // ========================================================= fabrication bay
  const fab = part('fab', 'F1', [0.9, 0.94],
    box(17, 0.2, 13, 'concrete'), box(17.6, 0.18, 13.6, 'white', 0, 5.6), many(new THREE.BoxGeometry(0.25, 5.4, 0.25), 'steel', 6, (i, d) => d.position.set((i % 3 - 1) * 8.2, 2.9, i < 3 ? -6.2 : 6.2)));
  fab.position.set(-47, 0, 6); parts.fab.home.copy(fab.position);

  // =================================================== people, truck and trees
  const truck = group(box(12.6, 0.3, 2.5, 'steel', 0, 1.05), many(new THREE.CylinderGeometry(0.5, 0.5, 0.35, 18).rotateX(Math.PI / 2), 'carbon', 10, (i, d) => d.position.set([-5, -3.8, 3.2, 4.4, 7.4][i % 5], 0.5, i < 5 ? -1.05 : 1.05)), box(2.3, 2.5, 2.4, 'hot', 7.6, 0.75), box(0.1, 0.9, 2.1, 'glass', 8.76, 2));
  // Nested floor pans, stacked for the road
  truck.add(many(new THREE.BoxGeometry(9, 0.05, 3), 'carbon', 25, (i, d) => d.position.set(-1.2, 1.4 + i * 0.075, 0)));
  truck.position.set(-30, 0, 38.4);
  part('truck', null, null, truck);
  const crowd = [[-6, 0, 21, 0.4], [-4.8, 0, 21.4, -1], [10.4, 0, 20.6, 2.6], [30, 0, 2, -1.2], [40.5, 0, 14.5, 2.2], [-38, 0, 14.5, 0.3], [-40, 0, 14, 1.2], [3, 0, 29, 3], [12, 5.45, 21, 2.4], [-3, 5.45, 19.4, 0.5], [31.2, 0, -10, 1.5]];
  part('people', null, null, ...crowd.map(([x, y, z, r], i) => person(x, y, z, r, i % 3 ? 'hivis' : 'hot')));
  const trees = [];
  for (const [x, z, s] of [[-28, -38, 1.2], [-52, -38, 0.9], [-60, -8, 1.3], [-57, -18, 1], [-20, 32, 0.9], [22, 31, 1], [30, 32, 1.25], [58, 38 - 8, 0.9], [-60, -36, 1.1], [18, -36, 1.2], [6, -38, 1], [-10, -37, 1.3]]) trees.push(group(cyl(0.18 * s, 2.4 * s, 'trunk', x, 0, z), many(new THREE.IcosahedronGeometry(1.5 * s, 1), 'leaf', 3, (i, d) => { d.position.set(x + (i - 1) * 0.8 * s, (3 + (i % 2) * 0.9) * s, z + (i === 1 ? 0.7 : -0.3) * s); })));
  part('trees', null, null, ...trees);

  // Fixed fittings that share a material become one mesh each, which spares a phone a few hundred draw calls.
  function fuse(root, keep = () => false) {
    root.updateMatrixWorld(true);
    const sets = new Map(), inv = root.matrixWorld.clone().invert();
    root.traverse((o) => { if (o.isMesh && !Array.isArray(o.material) && !o.material.transparent && !keep(o)) sets.set(o.material, [...(sets.get(o.material) ?? []), o]); });
    for (const [m, list] of sets) {
      if (list.length < 2) continue;
      const pos = [], nor = [], idx = [], v = V(), M = new THREE.Matrix4(), I = new THREE.Matrix4(), T = new THREE.Matrix3();
      for (const o of list) {
        const { attributes: { position: p, normal: q }, index } = o.geometry;
        for (let i = 0; i < (o.isInstancedMesh ? o.count : 1); i++) {
          M.multiplyMatrices(inv, o.matrixWorld); if (o.isInstancedMesh) { o.getMatrixAt(i, I); M.multiply(I); }
          T.getNormalMatrix(M); const from = pos.length / 3;
          for (let j = 0; j < p.count; j++) { v.fromBufferAttribute(p, j).applyMatrix4(M); pos.push(v.x, v.y, v.z); v.fromBufferAttribute(q, j).applyNormalMatrix(T); nor.push(v.x, v.y, v.z); }
          for (let j = 0; j < (index ?? p).count; j++) idx.push(from + (index ? index.getX(j) : j));
        }
        o.removeFromParent();
      }
      const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3)); g.setIndex(idx);
      const o = new THREE.Mesh(g, m); o.castShadow = o.receiveShadow = true; root.add(o);
    }
  }
  for (const n of ['pipes0', 'pipes1', 'ducts0', 'ducts1', 'wells', 'plinths', 'chiller', 'pcm', 'trees', 'truck', 'substation']) fuse(parts[n].g, (o) => (n === 'truck' && o.count === 25) || o.name === 'sensorDuct' || o.parent.name === 'ties'); // the stack of pans shrinks in the build
  parts.people.g.children.forEach((p) => fuse(p));

  // ================================================= states: open, fade, build
  const ghostMat = own(0x9fc4d6, { opacity: 0.13, roughness: 1, side: THREE.DoubleSide });
  const swap = (p, pick) => p.g.traverse((o) => {
    if (!o.isMesh || o.userData.keep) return;
    o.userData.home ??= { m: o.material, cast: o.castShadow };
    const m = pick(o); o.material = m ?? o.userData.home.m; o.castShadow = m ? !m.transparent : o.userData.home.cast;
  });
  const statusMats = Object.fromEntries(Object.entries(STATUS).map(([k, c]) => [k, own(c)]));
  let open = 0, build = null, lens = null, focus = { hide: [], ghost: [] };
  const upper = ['floor1', 'racks1', 'power1', 'pipes1', 'ducts1', 'lights1', 'columns1', 'control'];
  const extra = { up: 0, roof: 0 };

  function paint() {
    for (const p of Object.values(parts)) {
      const s = focus.hide.includes(p.name) ? 'hide' : focus.ghost.includes(p.name) ? 'ghost' : lens ? 'lens' : 'show';
      if (s !== p.state || s === 'lens') { swap(p, () => (s === 'ghost' ? ghostMat : s === 'lens' ? (p.name === 'soil' || p.name === 'site' ? null : statusMats[lens(p.el)] ?? statusMats.none) : null)); p.state = s; }
    }
    pose();
  }
  /** 0 to 1 progress of one part in the construction sequence. */
  const built = (p) => (build === null || !p.build || p.build[1] === 0 ? 1 : clamp((build - p.build[0]) / Math.max(p.build[1] - p.build[0], 1e-3)));
  function pose() {
    const k = smooth(open);
    for (const p of Object.values(parts)) {
      const g = p.g; g.position.copy(p.home); g.scale.set(1, 1, 1);
      let vis = p.state !== 'hide';
      if (upper.includes(p.name)) g.position.y += k * 8;
      if (p.name === 'roof') g.position.y += k * 17;
      if (p.name === 'people') g.visible = true;
      if (p.name === 'wallFront' || p.name === 'wallRight') { const s = 1 - smooth(open * 1.8); g.scale.y = Math.max(s, 0.001); if (s < 0.01) vis = false; }
      const b = built(p);
      if (b <= 0 && p.build && p.build[1] > 0) vis = false;
      else if (b < 1) {
        const e = smooth(b);
        if (p.name === 'piles' || p.name === 'wells') g.position.y += (1 - e) * 27;
        else if (/^(columns|wall)/.test(p.name)) g.scale.y *= Math.max(e, 0.01);
        else g.position.y += (1 - e) * 22;
      }
      if (build !== null && build < 1 && (p.name === 'people' || p.name === 'truck')) vis = vis && p.name === 'truck' ? true : vis;
      g.visible = vis;
    }
    ties.forEach((o) => { o.visible = k < 0.01 && parts[o.above ? 'roof' : 'floor1'].g.visible; }); // nothing to join once the lid is off
    threads.visible = build === null || build >= 0.72; // threaded in a step of their own while the building goes up
    // Upstairs people ride with the upper floor
    parts.people.g.children.forEach((c, i) => { const up = crowd[i][1] > 0; c.position.y = crowd[i][1] + (up ? k * 8 : 0); c.visible = !(up && build !== null && build < 0.45) && !(up && !parts.floor1.g.visible); });
    const f = lerp(1, 0.22, smooth((open - 0.55) / 0.45)) * (extra.soil ?? 1);
    soilMats.forEach((m) => { const t = f < 0.995; if (m.transparent !== t) { m.transparent = t; m.needsUpdate = true; } m.opacity = f; m.depthWrite = !t; });
  }
  paint();

  const night = (k) => { rackFace.emissiveIntensity = lerp(1.1, 2.6, k); screenMat.emissiveIntensity = lerp(0.5, 1.6, k); glassMat.emissive.set(0xffd9a0); glassMat.emissiveIntensity = k * 0.5; lampMat.emissiveIntensity = lerp(0.6, 2.2, k); lamps.forEach((p) => { p.intensity = k * 60; }); };
  world.onNight(night);

  return {
    parts, flows, hall, DIM, crowd,
    /** Lift the roof and upper floor and lower two walls. 0 closed, 1 open. */
    setOpen(k) { open = clamp(k); pose(); }, get open() { return open; },
    /** Show the site part-way through construction. 0 bare ground, 1 finished, null for the normal state. */
    setBuild(k) { build = k; pose(); },
    /** Fade or remove parts by name. `soil` is the opacity of the ground. Call with nothing to restore. */
    isolate({ hide = [], ghost = [], soil: s = 1 } = {}) { focus = { hide, ghost }; extra.soil = s; paint(); },
    /** Colour every part by the status of its element. `fn(elementId) -> status`, or null to stop. */
    setLens(fn) { lens = fn; for (const p of Object.values(parts)) p.state = '?'; paint(); },
    names: () => Object.keys(parts),
    rackMats: { face: rackFace, side: rackSide }, lampMat,
  };
}
