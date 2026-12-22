// Drawing kit: one material palette and a few shape helpers, so every station
// looks like part of the same model. Units are metres, y is up.
import * as THREE from 'three';
export { THREE };

export const V = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);
export const clamp = (x, a = 0, b = 1) => Math.min(b, Math.max(a, x));
export const lerp = (a, b, t) => a + (b - a) * t;
export const smooth = (t) => { t = clamp(t); return t * t * (3 - 2 * t); };
export const damp = (a, b, rate, dt) => lerp(a, b, 1 - Math.exp(-rate * dt));

// ------------------------------------------------------------------ colours
export const C = {
  concrete: 0xf1efe9, concreteDark: 0xbdbab2, slab: 0xdfddd6, white: 0xfafaf7,
  carbon: 0x23282d, steel: 0x8f9ba3, galv: 0xb9c4ca, basalt: 0x4d4a4b, memory: 0xb8894f,
  rack: 0x1b2329, glass: 0xbfe6f2,
  hot: 0xff5a1f, warm: 0xffa53d, cold: 0x1a86e0, cool: 0x7cc9f0, air: 0xffffff,
  hivis: 0xffd21f, good: 0x12a150, bad: 0xd92b2b,
  soil1: 0xc98d55, soil2: 0xa9683d, soil3: 0x7d4a30, aquifer: 0x4b7f9e, rock: 0x56393a,
  leaf: 0x5b9a4a, trunk: 0x6b4a33, apron: 0xd5d0c4, road: 0x6e7377, skin: 0xd9a273, denim: 0x2f4a66,
};

const cache = new Map();
/** A shared material. Same arguments give the same object, so never change its fields: use `own` for that. */
export function mat(color, o = {}) {
  const c = typeof color === 'string' ? C[color] : color;
  const key = c + JSON.stringify(o);
  if (!cache.has(key)) cache.set(key, own(c, o));
  return cache.get(key);
}
/** A material of your own, safe to animate. */
export function own(color, o = {}) {
  const { glow = 0, basic = false, ...rest } = o;
  const c = typeof color === 'string' ? C[color] : color;
  if (rest.opacity !== undefined && rest.opacity < 1) { rest.transparent = true; rest.depthWrite ??= false; }
  // A see-through double-sided material would otherwise be drawn twice and rebuilt every frame.
  if (rest.side === THREE.DoubleSide) rest.forceSinglePass = true;
  if (basic) return new THREE.MeshBasicMaterial({ color: c, toneMapped: false, ...rest });
  const m = new THREE.MeshStandardMaterial({ color: c, roughness: 0.82, metalness: 0, ...rest });
  if (glow) { m.emissive = new THREE.Color(c); m.emissiveIntensity = glow; }
  return m;
}

/** Cold-to-hot colour, t from 0 to 1. For heat shown on surfaces. */
const RAMP = [0x1a3f8f, 0x1a86e0, 0x7cc9f0, 0xf4efe0, 0xffc04d, 0xff5a1f, 0xb3130b].map((h) => new THREE.Color(h));
export function heat(t, out = new THREE.Color()) {
  const x = clamp(t) * (RAMP.length - 1), i = Math.min(RAMP.length - 2, Math.floor(x));
  return out.copy(RAMP[i]).lerp(RAMP[i + 1], x - i);
}

// ------------------------------------------------------------------- shapes
function asMat(m) { return m?.isMaterial || Array.isArray(m) ? m : mat(m); }
function mesh(g, m, x, y, z, shadow = true) {
  const o = new THREE.Mesh(g, asMat(m));
  o.position.set(x, y, z);
  o.castShadow = shadow && !(o.material.transparent);
  o.receiveShadow = true;
  return o;
}
/** Box centred on x and z, standing on y. */
export const box = (w, h, d, m, x = 0, y = 0, z = 0) => mesh(new THREE.BoxGeometry(w, h, d), m, x, y + h / 2, z);
/** Upright cylinder standing on y. */
export const cyl = (r, h, m, x = 0, y = 0, z = 0, r2 = r, seg = 24) => mesh(new THREE.CylinderGeometry(r2, r, h, seg), m, x, y + h / 2, z);
export const ball = (r, m, x = 0, y = 0, z = 0) => mesh(new THREE.SphereGeometry(r, 24, 16), m, x, y, z);
export function group(...kids) { const g = new THREE.Group(), k = kids.flat(); if (k.length) g.add(...k); return g; }

/** A smooth curve through points, with near-square corners when `tight` is true. */
export function path(points, tight = true) {
  const p = points.map((q) => (q.isVector3 ? q : V(...q)));
  if (!tight) return new THREE.CatmullRomCurve3(p);
  const c = new THREE.CurvePath();
  const r = 0.35;
  let prev = p[0];
  for (let i = 1; i < p.length - 1; i++) {
    const a = p[i].clone().sub(p[i - 1]), b = p[i + 1].clone().sub(p[i]);
    const k = Math.min(r, a.length() / 2, b.length() / 2);
    const s = p[i].clone().addScaledVector(a.normalize(), -k), e = p[i].clone().addScaledVector(b.normalize(), k);
    if (prev.distanceTo(s) > 1e-4) c.add(new THREE.LineCurve3(prev, s));
    c.add(new THREE.QuadraticBezierCurve3(s, p[i], e));
    prev = e;
  }
  c.add(new THREE.LineCurve3(prev, p[p.length - 1]));
  return c;
}
/** A pipe along a path or a list of points. */
export function pipe(points, r, m, seg = 10) {
  const c = points.getPoint ? points : path(points);
  const n = Math.max(8, Math.min(240, Math.round(c.getLength() * 3)));
  return mesh(new THREE.TubeGeometry(c, n, r, seg), m, 0, 0, 0);
}
/** An extruded outline. `pts` are [x, y] pairs, `holes` lists of the same. Depth runs along +z. */
export function slabShape(pts, depth, m, holes = []) {
  const s = new THREE.Shape(pts.map(([x, y]) => new THREE.Vector2(x, y)));
  for (const h of holes) s.holes.push(new THREE.Path(h.map(([x, y]) => new THREE.Vector2(x, y))));
  return mesh(new THREE.ExtrudeGeometry(s, { depth, bevelEnabled: false, curveSegments: 16 }), m, 0, 0, 0);
}
/** An arrow from one point to another. Call `.set(a, b)` to move it. */
export function arrow(a, b, m = 'hot', r = 0.08) {
  const g = new THREE.Group(), M = asMat(m);
  const shaft = new THREE.Mesh(new THREE.CylinderGeometry(r, r, 1, 12), M);
  const head = new THREE.Mesh(new THREE.ConeGeometry(r * 2.6, r * 6, 16), M);
  g.add(shaft, head);
  g.set = (p, q) => {
    const d = q.clone().sub(p), L = Math.max(d.length(), 1e-3), hl = Math.min(r * 6, L * 0.6);
    head.scale.setScalar(hl / (r * 6));
    shaft.scale.set(1, Math.max(L - hl, 1e-3), 1); shaft.position.y = (L - hl) / 2; head.position.y = L - hl / 2;
    g.position.copy(p); g.quaternion.setFromUnitVectors(V(0, 1, 0), d.normalize());
    return g;
  };
  return g.set(a.isVector3 ? a : V(...a), b.isVector3 ? b : V(...b));
}
/** Many copies of one shape. `place(i, dummy)` sets the position of copy i. */
export function many(geo, m, n, place) {
  const o = new THREE.InstancedMesh(geo, asMat(m), n), d = new THREE.Object3D();
  for (let i = 0; i < n; i++) { d.position.set(0, 0, 0); d.rotation.set(0, 0, 0); d.scale.set(1, 1, 1); place(i, d); d.updateMatrix(); o.setMatrixAt(i, d.matrix); }
  o.castShadow = Array.isArray(o.material) || !o.material.transparent; o.receiveShadow = true;
  o.computeBoundingSphere();
  return o;
}
/**
 * Beads that travel along a path: water, heat, air, force. Returns an object with
 * `.speed` (m/s), `.amount` (0 to 1), `.color(hex | (u) => THREE.Color)` and `.tick(dt)`.
 */
export function flow(points, { color = 'hot', size = 0.12, gap = 1.1, speed = 3, stretch = 1.6, lit = false } = {}) {
  const c = points.getPoint ? points : path(points);
  const L = c.getLength(), n = Math.max(2, Math.min(400, Math.round(L / gap)));
  const M = lit ? own(0xffffff) : own(0xffffff, { basic: true });
  const o = new THREE.InstancedMesh(new THREE.SphereGeometry(size, 10, 8), M, n), d = new THREE.Object3D(), k = new THREE.Color();
  o.frustumCulled = false; o.castShadow = false;
  // Sampling a long path every frame is slow, so positions and headings are read once.
  const S = 512, P = [], T = [];
  for (let i = 0; i <= S; i++) { P.push(c.getPointAt(i / S)); T.push(c.getTangentAt(i / S)); }
  o.speed = speed; o.amount = 1;
  let u0 = 0, tint = null;
  o.color = (v) => { tint = typeof v === 'function' ? v : null; if (!tint) { k.set(typeof v === 'string' ? C[v] : v); for (let i = 0; i < n; i++) o.setColorAt(i, k); o.instanceColor.needsUpdate = true; } return o; };
  o.tick = (dt) => {
    u0 = (u0 + (o.speed * dt) / L) % 1; if (u0 < 0) u0 += 1;
    for (let i = 0; i < n; i++) {
      const u = (u0 + i / n) % 1, j = Math.min(S - 1, Math.floor(u * S)), f = u * S - j;
      d.position.lerpVectors(P[j], P[j + 1], f);
      d.quaternion.setFromUnitVectors(V(0, 0, 1), T[j]);
      const on = i / n < o.amount ? 1 : 0;
      d.scale.set(on, on, on * stretch); d.updateMatrix(); o.setMatrixAt(i, d.matrix);
      if (tint) o.setColorAt(i, tint(u));
    }
    o.instanceMatrix.needsUpdate = true; if (tint) o.instanceColor.needsUpdate = true;
  };
  o.color(color); o.tick(0);
  return o;
}
/** Soft puffs that rise and fade: steam, smoke, dust. `.amount` 0 to 1, `.tick(dt)`. */
export function puffs(origin, { n = 24, rise = 6, spread = 1.4, size = 0.8, color = 0xffffff, opacity = 0.35, speed = 1 } = {}) {
  const M = own(color, { opacity, roughness: 1 });
  const o = new THREE.InstancedMesh(new THREE.IcosahedronGeometry(size, 1), M, n), d = new THREE.Object3D();
  o.frustumCulled = false; o.amount = 1;
  const seed = Array.from({ length: n }, (_, i) => ({ p: i / n, a: i * 2.4, w: 0.6 + ((i * 37) % 10) / 14 }));
  let t = 0;
  o.tick = (dt) => {
    t += dt * speed * 0.22;
    seed.forEach((s, i) => {
      const u = (t + s.p) % 1, k = Math.sin(Math.PI * u) * s.w * o.amount;
      d.position.set(origin.x + Math.cos(s.a) * spread * u + u * u * 1.2, origin.y + u * rise, origin.z + Math.sin(s.a) * spread * u);
      d.scale.setScalar(Math.max(k * (0.5 + u), 1e-4)); d.updateMatrix(); o.setMatrixAt(i, d.matrix);
    });
    o.instanceMatrix.needsUpdate = true;
  };
  o.tick(0);
  return o;
}
/** A person in a hard hat, 1.75 m tall, for scale. Faces +z. */
export function person(x = 0, y = 0, z = 0, turn = 0, vest = 'hivis') {
  const g = group(
    box(0.13, 0.82, 0.16, 'denim', -0.09), box(0.13, 0.82, 0.16, 'denim', 0.09),
    cyl(0.17, 0.62, vest, 0, 0.8, 0, 0.2, 12),
    cyl(0.055, 0.6, vest, -0.25, 0.8, 0, 0.06, 8), cyl(0.055, 0.6, vest, 0.25, 0.8, 0, 0.06, 8),
    ball(0.115, 'skin', 0, 1.56), cyl(0.17, 0.02, 'white', 0, 1.6, 0.02, 0.17, 16),
  );
  const hat = new THREE.Mesh(new THREE.SphereGeometry(0.135, 16, 8, 0, Math.PI * 2, 0, Math.PI / 2), mat('white'));
  hat.position.y = 1.61; hat.castShadow = true; g.add(hat);
  g.position.set(x, y, z); g.rotation.y = turn;
  return g;
}
/** Text painted on a flat plate, for signs in the world. Width in metres. */
export function sign(text, { w = 4, h = 1, bg = '#ffd21f', ink = '#10222b', size = 0.6 } = {}) {
  const c = document.createElement('canvas'); c.width = 1024; c.height = Math.round((1024 * h) / w);
  const g = c.getContext('2d');
  let last = text;
  const paint = (s) => {
    last = s; g.fillStyle = bg; g.fillRect(0, 0, c.width, c.height); g.fillStyle = ink; g.textAlign = 'center'; g.textBaseline = 'middle';
    const lines = String(s).split('\n'); let px = (c.height * size) / lines.length;
    g.font = `700 ${px}px "Barlow Semi Condensed", "Arial Narrow", sans-serif`;
    const widest = Math.max(...lines.map((l) => g.measureText(l).width));
    if (widest > c.width * 0.92) { px *= (c.width * 0.92) / widest; g.font = `700 ${px}px "Barlow Semi Condensed", "Arial Narrow", sans-serif`; }
    lines.forEach((l, i) => g.fillText(l, c.width / 2, c.height / 2 + (i - (lines.length - 1) / 2) * px * 1.1));
    tex.needsUpdate = true;
  };
  const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = 4;
  paint(text);
  const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshStandardMaterial({ map: tex, roughness: 0.9 }));
  m.text = paint; document.fonts?.ready.then(() => paint(last));
  return m;
}
/** Free the GPU memory of a group you built. Shared materials are left alone. */
export function dispose(root) {
  root.traverse((o) => { o.geometry?.dispose(); });
  root.removeFromParent();
}
