// Walk in: go round the building at eye height. Press the floor to walk there, drag to look, or use the keys.
import { offerReturn, bands } from './tour.js';

// ------------------------------------------------------- what is solid, and how to get round it
// Boxes seen from above: { x0, x1, z0, z1, top }. Kept apart from the drawing so it can be tested.
const R = (x, z, w, d, top = 3) => ({ x0: x - w / 2, x1: x + w / 2, z0: z - d / 2, z1: z + d / 2, top });
export const LIFT = { x: 13.6, z: 21.6, w: 2.3 }, DOORS = { front: { x: 4.5, w: 5.9 }, yard: { z: 21, w: 2.94 }, control: { z: 19.6, w: 1.7 } };
export const TREES = [[-28, -38], [-52, -38], [-60, -8], [-57, -18], [-20, 32], [22, 31], [30, 32], [58, 30], [-60, -36], [18, -36], [6, -38], [-10, -37]];
const PAIRS = [-13.5, -4.5, 4.5, 13.5];
export function solids(level, { spots, grid, crowd = [] }) {
  const s = spots.map(([x, z]) => R(x + 0.6, z, 1.32, 1.2, 2.35)), y = level ? 5.45 : 0;
  for (const z of [-19, -14, -10.4, -4]) s.push(R(-20.15, z, 6.4, 0.9, 2.2));
  for (const z of PAIRS) s.push(R(12.6, z, 1.6, 1.1, 2.1));
  s.push(R(-22.8, 6.2, 2.5, 5, 2.6), R(-21.1, 4.5, 1.2, 1.2, 2.9)); // the air unit and the pipes down to it
  const L = LIFT, h = L.w / 2; s.push(R(L.x + h, L.z, 0.14, L.w, 5), R(L.x, L.z - h, L.w, 0.14, 5), R(L.x, L.z + h, L.w, 0.14, 5), R(L.x - h, L.z - 0.98, 0.14, 0.4, 5), R(L.x - h, L.z + 0.98, 0.14, 0.4, 5));
  for (const [x, py, z] of crowd) if (py === y) s.push(R(x, z, 0.5, 0.5, 1.75));
  s.push(R(0, -25.13, 50.6, 0.4, 5), R(-25.13, 0, 0.4, 50.6, 5));
  // The boards. `board` keeps them off the plan and out of the pointer test, which has its own.
  for (const [l, x, z, turn] of Object.values(SIGNS)) if (l === level) for (const k of [-0.6, 0, 0.6]) s.push({ ...R(x + k * Math.cos(turn), z - k * Math.sin(turn), 0.3, 0.3, 1.8), board: true });
  if (level) {
    for (const z of grid) s.push(R(0, z, 0.5, 0.5, 5));
    s.push(R(0, 25.13, 50.6, 0.4, 5), R(25.13, 0, 0.4, 50.6, 5));
    const c = DOORS.control, a = c.z - c.w / 2, b = c.z + c.w / 2; s.push({ x0: -13.5, x1: -13.3, z0: 14.4, z1: a, top: 3.2 }, { x0: -13.5, x1: -13.3, z0: b, z1: 25, top: 3.2 }, R(-18.6, 14.65, 10.6, 0.6, 3.2));
    s.push(R(-20.8, 20.4, 1.8, 0.8, 1.2), R(-17.6, 20.4, 1.8, 0.8, 1.2), R(-20.8, 21.2, 0.5, 0.5, 1.75), R(-17, 21.3, 0.5, 0.5, 1.75));
    return s;
  }
  for (const x of grid) for (const z of grid) s.push(R(x, z, 0.5, 0.5, 5));
  const f = DOORS.front, yd = DOORS.yard, wall = (o) => s.push({ top: 11, ...o });
  wall({ x0: -25.3, x1: f.x - f.w / 2, z0: 24.95, z1: 25.3 }); wall({ x0: f.x + f.w / 2, x1: 25.3, z0: 24.95, z1: 25.3 });
  wall({ x0: 24.95, x1: 25.3, z0: -25.3, z1: yd.z - yd.w / 2 }); wall({ x0: 24.95, x1: 25.3, z0: yd.z + yd.w / 2, z1: 25.3 });
  for (const k of [-1, 1]) s.push(R(f.x + k * 2.2, 25.25, 1.55, 0.3, 3.05), R(f.x + k * 3.45, 27.6, 0.2, 0.2, 3.2)); // glass beside the door, posts of the canopy
  // The yard
  s.push(R(36, -6, 7.7, 4.4, 3.4), R(36, 9, 3.6, 11.8, 3.6), R(31, 2, 0.5, 14.4, 1.3), R(32.6, 9, 3.4, 0.5, 1.3), R(29.9, -5.9, 6, 2.5, 1.9), R(50, -18, 9.5, 5, 5), R(48, 0, 3.8, 2.2, 1.7), R(48, 4.6, 3.8, 2.2, 1.7), R(48, 9.2, 6.6, 3, 3), R(48, 14.4, 6.6, 3, 3), R(56, -30, 2.2, 2.2, 2.2), R(56, 26, 2.2, 2.2, 2.2));
  for (let i = 0; i < 5; i++) s.push(R(43, -28 + i * 5, 0.3, 0.7, 1.7), R(43.8, -1 + i * 6, 0.3, 0.7, 1.7));
  s.push(R(-37, -30, 17, 9.5, 4), R(-28.8, 38.4, 15.6, 2.8, 3.4));
  for (const x of [-55.2, -47, -38.8]) for (const z of [-0.2, 12.2]) s.push(R(x, z, 0.4, 0.4, 5));
  for (const [x, z] of TREES) s.push(R(x, z, 3, 2.4, 4)); // the leaves come down to head height
  return s;
}
/** Finds the way round the boxes on a half-metre grid. `reach` is how close to a wall a person gets. */
export function navigator(boxes, { x0, x1, z0, z1 }, reach = 0.34, cell = 0.5) {
  const nx = Math.round((x1 - x0) / cell) + 1, nz = Math.round((z1 - z0) / cell) + 1;
  const B = new Float64Array(boxes.flatMap((b) => [b.x0 - reach, b.x1 + reach, b.z0 - reach, b.z1 + reach]));
  const hits = (x, z) => { if (x < x0 || x > x1 || z < z0 || z > z1) return true; for (let i = 0; i < B.length; i += 4) if (x > B[i] && x < B[i + 1] && z > B[i + 2] && z < B[i + 3]) return true; return false; };
  const shut = new Uint8Array(nx * nz); for (let j = 0; j < nz; j++) for (let i = 0; i < nx; i++) shut[j * nx + i] = hits(x0 + i * cell, z0 + j * cell) ? 1 : 0;
  const at = (x, z) => Math.min(nz - 1, Math.max(0, Math.round((z - z0) / cell))) * nx + Math.min(nx - 1, Math.max(0, Math.round((x - x0) / cell))), xy = (k) => [x0 + (k % nx) * cell, z0 + Math.floor(k / nx) * cell];
  // Which open cells join up
  const isle = new Int32Array(nx * nz); let isles = 0;
  for (let k = 0; k < shut.length; k++) if (!shut[k] && !isle[k]) { isles++; const q = [k]; isle[k] = isles; while (q.length) { const c = q.pop(), i = c % nx; for (const n of [i > 0 ? c - 1 : -1, i < nx - 1 ? c + 1 : -1, c - nx, c + nx]) if (n >= 0 && n < shut.length && !shut[n] && !isle[n]) { isle[n] = isles; q.push(n); } } }
  /** Closest open spot to a point, joined to `home` when that is given. */
  function near(x, z, home) {
    if (!hits(x, z) && (!home || isle[at(x, z)] === home)) return [x, z];
    let best = null, bd = 1e9; for (let k = 0; k < shut.length; k++) if (!shut[k] && (!home || isle[k] === home)) { const [a, b] = xy(k), d = (a - x) ** 2 + (b - z) ** 2; if (d < bd) { bd = d; best = [a, b]; } }
    return best;
  }
  const clear = (a, b) => { const d = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.ceil(d / 0.2); for (let i = 1; i < n; i++) if (hits(a[0] + ((b[0] - a[0]) * i) / n, a[1] + ((b[1] - a[1]) * i) / n)) return false; return true; };
  function path(from, to) {
    const s0 = near(...from), s = at(...near(...xy(at(...s0)))), home = isle[s], goal = near(...to, home); if (!goal) return [];
    if (clear(from, goal)) return [goal];
    const e = at(...near(...xy(at(...goal)), home)), g = new Float64Array(nx * nz).fill(1e9), came = new Int32Array(nx * nz).fill(-1), heap = [[0, s]], [ex, ez] = xy(e); g[s] = 0;
    const push = (v) => { heap.push(v); let i = heap.length - 1; while (i && heap[(i - 1) >> 1][0] > heap[i][0]) { const p = (i - 1) >> 1; [heap[i], heap[p]] = [heap[p], heap[i]]; i = p; } };
    const pop = () => { const top = heap[0], last = heap.pop(); if (heap.length) { heap[0] = last; let i = 0; for (;;) { let c = 2 * i + 1; if (c >= heap.length) break; if (c + 1 < heap.length && heap[c + 1][0] < heap[c][0]) c++; if (heap[i][0] <= heap[c][0]) break; [heap[i], heap[c]] = [heap[c], heap[i]]; i = c; } } return top; };
    while (heap.length) {
      const [, k] = pop(); if (k === e) break; const i = k % nx, j = Math.floor(k / nx);
      for (let dj = -1; dj <= 1; dj++) for (let di = -1; di <= 1; di++) {
        if ((!di && !dj) || i + di < 0 || i + di >= nx || j + dj < 0 || j + dj >= nz) continue; const n = k + di + dj * nx;
        if (shut[n] || (di && dj && (shut[k + di] || shut[k + dj * nx]))) continue;
        const c = g[k] + Math.hypot(di, dj); if (c < g[n] - 1e-9) { g[n] = c; came[n] = k; const [a, b] = xy(n); push([c + Math.hypot(a - ex, b - ez) / cell, n]); }
      }
    }
    const raw = [goal]; for (let k = e, was = 0; k !== -1; k = came[k]) { const turn = k - came[k]; if (turn !== was || came[k] === -1) raw.push(xy(k)); was = turn; } raw.push(from); raw.reverse(); // corners only
    const out = []; let i = 0; while (i < raw.length - 1) { let j = raw.length - 1; while (j > i + 1 && !clear(raw[i], raw[j])) j--; out.push(raw[j]); i = j; }
    return out;
  }
  return { hits, near, path, clear, isle: (x, z) => isle[at(x, z)] };
}

// Where to stand for each exhibit: level, board position, the way the board faces (0 looks to +z)
export const SIGNS = {
  floor: [0, 7.6, 18.6, 0.2], collar: [0, -1.6, 19.4, 0.3], fire: [0, -9.4, 16.2, 0.6], racks: [0, 7.9, 9.6, 0.7], venturi: [0, -10.6, 10.2, 0.4], leak: [0, 11.2, 17.4, -0.3], wall: [0, 23.7, 17.4, -1.1], frame: [0, -16.4, 20.6, 0.5],
  roof: [1, 3.2, 19.4, 0.2], gate: [1, -12.3, 17.3, 1.1], loop: [1, -14.6, 23, 1.2],
  network: [0, 13.6, 28.8, 0], cooling: [0, 39.2, -2.6, 0.2], store: [0, 34.2, 17, 0.1], sinks: [0, 53.6, 28.6, 0.1], basalt: [0, 46.4, -13.4, 0.1], vibration: [0, 45.6, 18.4, 0.1], workshop: [0, -36.4, 9.4, 0.7],
};
const PIPES = [[39.4, -6, 43, -6], [43, -30, 43, -6], [43, -30, 55.6, -30], [43.8, 26, 55.6, 26], [43.8, -4, 43.8, 26], [39.4, -4, 43.8, -4]]; // 1.66 m of headroom
const underPipe = (x, z) => PIPES.some(([a, b, c, d]) => x > Math.min(a, c) - 0.9 && x < Math.max(a, c) + 0.9 && z > Math.min(b, d) - 0.9 && z < Math.max(b, d) + 0.9);
const START = { x: 4.5, z: 32.5, level: 0, yaw: 0, pitch: 0.05 };

const css = `
.wk-map{position:fixed;right:16px;top:74px;width:236px;padding:8px;border-radius:12px;background:var(--paper);box-shadow:var(--shadow);display:grid;gap:6px}
.wk-map svg{display:block;width:100%;border-radius:7px;background:var(--paper-2);cursor:crosshair;touch-action:manipulation}
.wk-tabs{display:flex;flex-wrap:wrap;gap:3px;padding:3px;border-radius:9px;background:var(--line)}
.wk-tabs button{flex:1 1 auto;min-height:38px;padding:2px 6px;border:0;border-radius:7px;background:none;font-weight:600;font-size:14px}
.wk-tabs [aria-pressed=true]{background:var(--paper);box-shadow:0 1px 3px #10222b44}
.wk-map .solid{fill:var(--other)}.wk-map .rack{fill:var(--ink)}.wk-map .wallb{fill:none;stroke:var(--ink);stroke-width:.7}.wk-map .door{stroke:var(--paper-2);stroke-width:1.1}
.wk-map .wet{fill:none;stroke-width:.5}.wk-map .st{fill:var(--hivis);stroke:#10222b;stroke-width:.35;cursor:pointer}.wk-map .lift{fill:var(--cold)}.wk-map text{font:700 2.7px Barlow,sans-serif;fill:var(--ink);pointer-events:none}
.wk-map .me{fill:var(--act);stroke:var(--paper);stroke-width:.5}.wk-map .cone{fill:var(--act);opacity:.32}
.wk-sign{pointer-events:auto;translate:-50% calc(-100% - 8px);display:grid;gap:1px;justify-items:start;max-width:250px;padding:8px 14px 9px;border:0;border-radius:10px;background:var(--hivis);color:#10222b;text-align:left;box-shadow:0 2px 0 #10222b55,0 6px 16px #10222b38;font-size:15px;line-height:1.25}
.wk-sign b{font:700 21px/1.1 var(--cond)}.wk-sign:hover{background:#fff}.wk-sign.small{opacity:0;pointer-events:none}
.wk-say{position:fixed;left:50%;translate:-50% 0;bottom:104px;padding:10px 18px;border-radius:9px;background:var(--ink);color:var(--paper);font-weight:600;text-align:center;width:max-content;box-shadow:var(--shadow);transition:opacity .4s;pointer-events:none;max-width:calc(100vw - 32px)}
.wk-say.off{opacity:0}
.wk-stick{position:fixed;left:22px;bottom:92px;width:122px;height:122px;border-radius:50%;background:#10222b59;border:2px solid #ffffffb0;touch-action:none}
.wk-stick i{position:absolute;left:50%;top:50%;width:54px;height:54px;margin:-27px;border-radius:50%;background:#fff;box-shadow:0 2px 8px #10222b66}
.wk-left{font-size:13.5px;line-height:1.3;color:var(--ink-2);padding:0 3px 1px}
@media (min-width:761px){.wk-fold{display:none}}
@media (max-width:760px){.wk-map{top:auto;bottom:92px;right:12px;width:min(236px,calc(100vw - 172px));padding:5px;gap:5px}.wk-map svg,.wk-left{order:-1}.wk-map.folded svg,.wk-map.folded .wk-left{display:none}.wk-tabs button{padding:2px;min-height:44px}.wk-tabs .wk-fold{flex-basis:100%}.wk-tabs [aria-expanded=true]{background:var(--paper)}.wk-say{bottom:228px;font-size:15px}}`;

let live = null;
const me = { ...START, been: false };

export default {
  id: 'walk', name: 'Walk in', hook: 'Go inside and look round at eye height',
  enter(here, ctx) {
    const { world, building, ui, kit, sound, calm } = ctx, { h, icon } = ui, { V, THREE, clamp, damp, lerp } = kit, { camera, canvas } = world;
    ctx.closeSheet(); live ??= make(ctx); const L = live; L.show();
    const crowd = building.crowd, sets = [0, 1].map((k) => solids(k, { spots: building.hall[k].spots, grid: building.DIM.grid, crowd }));
    L.nav ??= [navigator(sets[0], { x0: -64, x1: 64, z0: -44, z1: 44 }), navigator(sets[1], { x0: -24.5, x1: 24.5, z0: -24.5, z1: 24.5 })];
    const nav = L.nav, floorY = () => (me.level ? building.DIM.level1 : 0), inside = () => Math.abs(me.x) < 25 && Math.abs(me.z) < 25;
    if (!me.been) Object.assign(me, START); me.been = true;
    world.locked = true; world.controls.enabled = false; building.setOpen(0);

    // ------------------------------------------------------------- on screen
    const style = h('style', css), say = h('p.wk-say', { role: 'status' }), touch = matchMedia('(pointer: coarse)').matches || innerWidth <= 760, stick = h('div.wk-stick', { 'aria-hidden': 'true' }, h('i')), map = plan(ctx, sets, jump);
    document.body.append(style, say, map.el, stick); stick.hidden = !touch; map.el.tabIndex = -1;
    say.textContent = touch ? 'Walk to a yellow sign. Tap the floor to go there, drag to look round.' : 'Walk to a yellow sign. Press the floor to go there, drag to look round. W A S D and the arrow keys work too.';
    here.leave(() => { style.remove(); say.remove(); map.el.remove(); stick.remove(); });
    let hinted = false; const hint = () => { if (!hinted) { hinted = true; here.later(() => say.classList.add('off'), 1.2); } };

    // Signs that come up beside an exhibit
    const signs = ctx.stations.filter((s) => SIGNS[s.id]).map((s) => {
      const [level, x, z] = SIGNS[s.id], t = here.tag(h('div', { style: 'display:contents' }, h('b', s.name), h('span', s.hook)), V(x, (level ? building.DIM.level1 : 0) + 2.02, z), { cls: 'wk-sign', on: () => visit(s.id), prio: 5 }); t.visible = false; return { id: s.id, level, x, z, t };
    });
    function visit(id) { offerReturn(ctx, 'walk', 'Back to walking'); ctx.go(id); }

    // ------------------------------------------------------------- moving
    let route = [], keys = new Set(), push = { x: 0, y: 0 }, step = 0, eye = 1.62, ride = null, rode = false, goal = null, intro = calm ? 1 : 0, bob = 0, humT = 0, turnTo = null;
    const from = { p: camera.position.clone(), q: camera.quaternion.clone(), f: camera.fov }, fwd = V(), sun = V(58, 92, 66).normalize(), pos = V(), eul = new THREE.Euler(0, 0, 0, 'YXZ'), quat = new THREE.Quaternion();
    camera.near = 0.12;
    function send(x, z) {
      hint(); const p = nav[me.level].path([me.x, me.z], [x, z]); if (!p.length) return; const end = p.at(-1); L.mark(end[0], floorY(), end[1]);
      if (calm) { const a = p.at(-2) ?? [me.x, me.z]; me.yaw = Math.atan2(a[0] - end[0], a[1] - end[1]); me.x = end[0]; me.z = end[1]; route = []; } else { route = p; turnTo = null; }
    }
    /** Put the visitor somewhere at once. Used by the plan. */
    function jump(level, x, z, id, look) {
      if (ride) return; hint(); route = []; const s = id && SIGNS[id]; if (s) { level = s[0]; x = s[1] + Math.sin(s[3]) * 3.1; z = s[2] + Math.cos(s[3]) * 3.1; }
      const p = nav[level].near(x, z, nav[level].isle(level ? 8 : 4.5, level ? 21 : 29)); me.level = level; [me.x, me.z] = p; rode = inLift(); if (s) { me.yaw = Math.atan2(me.x - s[1], me.z - s[2]); me.pitch = 0; } else if (look) { me.yaw = Math.atan2(me.x - look[0], me.z - look[1]); me.pitch = 0; } sound.play('tick');
    }
    const inLift = () => Math.abs(me.x - LIFT.x) < 0.95 && Math.abs(me.z - LIFT.z) < 0.95;
    function lift(dt) {
      const r = ride; r.t += dt; const a = clamp(r.t / 0.9), b = clamp((r.t - 2.7) / 0.9);
      me.x = damp(me.x, LIFT.x + 0.25, 4, dt); me.z = damp(me.z, LIFT.z, 4, dt); let d = Math.PI / 2 - me.yaw; d = Math.atan2(Math.sin(d), Math.cos(d)); me.yaw += d * (1 - Math.exp(-5 * dt)); me.pitch = damp(me.pitch, 0.05, 4, dt);
      L.doors(me.level, r.t < 2.7 ? 1 - a : b); if (r.t > 1.7 && !r.moved) { r.moved = true; L.doors(me.level, 1); me.level = 1 - me.level; L.doors(me.level, 0); sound.play('clunk'); }
      if (a === 1 && r.t < 2.7) L.slide(me.level, r.t * 2.2, r.up);
      if (r.t > 2.7 && !r.rung) { r.rung = true; sound.play('chime'); }
      if (b === 1) { ride = null; rode = true; route = [[LIFT.x - 3.4, LIFT.z]]; }
    }
    function walkBy(dx, dz) { const n = nav[me.level]; let moved = 0; if (!n.hits(me.x + dx, me.z)) { me.x += dx; moved += dx * dx; } if (!n.hits(me.x, me.z + dz)) { me.z += dz; moved += dz * dz; } if (!moved && n.hits(me.x, me.z)) [me.x, me.z] = n.near(me.x, me.z); return Math.sqrt(moved); }

    here.every((dt, t) => {
      let gone = 0;
      if (ride) lift(dt);
      else {
        const run = keys.has('shift') ? 2 : 1, f = (keys.has('w') || keys.has('arrowup') ? 1 : 0) - (keys.has('s') || keys.has('arrowdown') ? 1 : 0) - push.y, s = (keys.has('d') ? 1 : 0) - (keys.has('a') ? 1 : 0) + push.x;
        me.yaw += ((keys.has('arrowleft') || keys.has('q') ? 1 : 0) - (keys.has('arrowright') || keys.has('e') ? 1 : 0)) * 1.7 * dt;
        if (Math.abs(f) + Math.abs(s) > 0.05) { route = []; hint(); const k = (3.2 * run * dt) / Math.max(1, Math.hypot(f, s)); gone = walkBy((-Math.sin(me.yaw) * f + Math.cos(me.yaw) * s) * k, (-Math.cos(me.yaw) * f - Math.sin(me.yaw) * s) * k); }
        else if (route.length) {
          let left = 0, p = [me.x, me.z]; for (const q of route) { left += Math.hypot(q[0] - p[0], q[1] - p[1]); p = q; }
          let go = Math.min(left, clamp(left * 1.1, 1.2, 6.5) * dt); gone = go;
          while (go > 1e-6 && route.length) { const [x, z] = route[0], d = Math.hypot(x - me.x, z - me.z); if (d <= go) { me.x = x; me.z = z; go -= d; route.shift(); } else { me.x += ((x - me.x) / d) * go; me.z += ((z - me.z) / d) * go; go = 0; } }
          if (route.length && !drag) { const [x, z] = route[0]; if (Math.hypot(x - me.x, z - me.z) > 0.5) { let d = Math.atan2(me.x - x, me.z - z) - me.yaw; d = Math.atan2(Math.sin(d), Math.cos(d)); me.yaw += d * (1 - Math.exp(-3 * dt)); } }
        }
        if (inLift()) { if (!rode) { route = []; if (calm) { me.level = 1 - me.level; me.x = LIFT.x - 2.6; me.yaw = Math.PI / 2; rode = false; } else { ride = { t: 0, up: !me.level }; sound.play('chime'); } } } else rode = false;
      }
      step += gone; if (step > 0.8) { step = 0; sound.play('step'); }
      bob = calm ? 0 : damp(bob, gone > 0 ? 1 : 0, 6, dt); eye = damp(eye, !me.level && underPipe(me.x, me.z) ? 1.22 : 1.62, calm ? 99 : 6, dt);
      // camera
      pos.set(me.x, floorY() + eye + Math.abs(Math.sin((step / 0.8) * Math.PI)) * 0.035 * bob, me.z); eul.set(me.pitch, me.yaw, 0); quat.setFromEuler(eul); const fov = innerWidth < innerHeight ? 74 : 62;
      if (intro < 1) { intro = Math.min(1, intro + dt / 2.2); const e = kit.smooth(intro); camera.position.lerpVectors(from.p, pos, e); camera.quaternion.slerpQuaternions(from.q, quat, Math.min(1, e * 1.15)); camera.fov = lerp(from.f, fov, e); } else { camera.position.copy(pos); camera.quaternion.copy(quat); camera.fov = fov; }
      // The shadow follows the target point, so it is put on the line from here to the sun
      world.controls.target.copy(camera.position).addScaledVector(sun, 66); const indoors = inside();
      if (world.renderer) world.renderer.toneMappingExposure = damp(world.renderer.toneMappingExposure, indoors ? 1.3 : 1, calm ? 99 : 2.5, dt); L.light(world.isNight());
      L.tick(calm ? 0 : dt, t); map.set(me, indoors);
      let best = null, bd = 6.2; for (const s of signs) { const d = s.level === me.level ? Math.hypot(s.x - me.x, s.z - me.z) : 99; s.t.visible = false; if (d < bd && intro > 0.9 && !ride) { fwd.set(s.x - me.x, 0, s.z - me.z).normalize(); if (fwd.x * -Math.sin(me.yaw) + fwd.z * -Math.cos(me.yaw) > (innerWidth < innerHeight ? 0.94 : 0.84)) { bd = d; best = s; } } } if (best) best.t.visible = true;
      if ((humT -= dt) < 0) { humT = 0.2; if (sound.on) { let d = 99; for (const [x, z] of building.hall[me.level].spots) d = Math.min(d, Math.hypot(x + 0.6 - me.x, z - me.z)); sound.roar(indoors ? -13 - 15 * Math.log10(Math.max(1, d / 1.1)) : -36, indoors ? 1100 : 260); } }
    });

    // ------------------------------------------------------------- looking and pressing
    let drag = null; const ray = new THREE.Raycaster(), ndc = new THREE.Vector2(), box3 = new THREE.Box3(), hitP = V();
    /** What the pointer is over: a board, the lift, a solid thing or the floor. */
    function under(e) {
      const r = canvas.getBoundingClientRect(); ndc.set(((e.clientX - r.left) / r.width) * 2 - 1, -((e.clientY - r.top) / r.height) * 2 + 1); ray.setFromCamera(ndc, camera);
      const y = floorY(), o = ray.ray.origin; let d = 60, p = null;
      if (ray.ray.direction.y < -0.02) { const k = (y - o.y) / ray.ray.direction.y; if (k < 60) { d = k; p = V().copy(o).addScaledVector(ray.ray.direction, k); } }
      let solid = false; for (const b of sets[me.level]) { if (b.board) continue; box3.min.set(b.x0, y, b.z0); box3.max.set(b.x1, y + b.top, b.z1); if (ray.ray.intersectBox(box3, hitP)) { const k = hitP.distanceTo(o); if (k < d) { d = k; p = hitP.clone(); solid = true; } } }
      const board = ray.intersectObjects(L.boards.filter((q) => q.visible && q.userData.level === me.level), true)[0]; if (board && board.distance < d) { let q = board.object; while (!q.userData.id) q = q.parent; return { id: q.userData.id, p: board.point, d: board.distance }; }
      return p && { p, d, solid };
    }
    const down = (e) => { if (e.button > 0) return; drag = { id: e.pointerId, x: e.clientX, y: e.clientY, sx: e.clientX, sy: e.clientY, far: 0 }; try { canvas.setPointerCapture(e.pointerId); } catch { /* a made-up event */ } };
    const move = (e) => {
      if (drag && drag.id === e.pointerId) { const k = 0.0046; me.yaw += (e.clientX - drag.x) * k; me.pitch = clamp(me.pitch + (e.clientY - drag.y) * k, -1.25, 1.25); drag.far = Math.max(drag.far, Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy)); drag.x = e.clientX; drag.y = e.clientY; return; }
      if (e.pointerType === 'mouse' && !ride) { const u = under(e); canvas.style.cursor = u?.id ? 'pointer' : u && !u.solid ? 'pointer' : ''; L.ghost(u && !u.id && !u.solid && !nav[me.level].hits(u.p.x, u.p.z) ? u.p : null, floorY()); }
    };
    const up = (e) => {
      if (!drag || drag.id !== e.pointerId) return; const tap = drag.far < 8 && e.type === 'pointerup'; drag = null; if (!tap || ride) return;
      const u = under(e); if (!u) return; sound.play('tick'); if (u.id) { if (u.d < 7) visit(u.id); else { const s = SIGNS[u.id]; send(s[1] + Math.sin(s[3]) * 2.2, s[2] + Math.cos(s[3]) * 2.2); } } else send(u.p.x, u.p.z);
    };
    const KEYS = new Set(['w', 'a', 's', 'd', 'q', 'e', 'arrowup', 'arrowdown', 'arrowleft', 'arrowright', 'shift']);
    const kd = (e) => { const k = e.key.toLowerCase(); if (e.ctrlKey || e.metaKey || e.altKey || !KEYS.has(k) || document.querySelector('dialog[open]')) return; keys.add(k); if (k.startsWith('arrow')) e.preventDefault(); }, ku = (e) => keys.delete(e.key.toLowerCase()), blur = () => keys.clear();
    canvas.addEventListener('pointerdown', down); canvas.addEventListener('pointermove', move); canvas.addEventListener('pointerup', up); canvas.addEventListener('pointercancel', up); addEventListener('keydown', kd); addEventListener('keyup', ku); addEventListener('blur', blur);
    // The stick
    let sid = null; const knob = stick.firstChild, tilt = (e) => { const r = stick.getBoundingClientRect(); let x = (e.clientX - r.left - r.width / 2) / 44, y = (e.clientY - r.top - r.height / 2) / 44; const m = Math.max(1, Math.hypot(x, y)); push = { x: x / m, y: y / m }; knob.style.transform = `translate(${push.x * 40}px,${push.y * 40}px)`; }, rest = () => { sid = null; push = { x: 0, y: 0 }; knob.style.transform = ''; };
    stick.addEventListener('pointerdown', (e) => { sid = e.pointerId; stick.setPointerCapture(sid); tilt(e); }); stick.addEventListener('pointermove', (e) => e.pointerId === sid && tilt(e)); stick.addEventListener('pointerup', rest); stick.addEventListener('pointercancel', rest);

    here.leave(() => {
      canvas.removeEventListener('pointerdown', down); canvas.removeEventListener('pointermove', move); canvas.removeEventListener('pointerup', up); canvas.removeEventListener('pointercancel', up); removeEventListener('keydown', kd); removeEventListener('keyup', ku); removeEventListener('blur', blur); canvas.style.cursor = '';
      L.hide(); if (ride) { me.x = LIFT.x - 3; } camera.near = 0.3; if (world.renderer) world.renderer.toneMappingExposure = 1;
      camera.getWorldDirection(fwd); world.controls.target.copy(camera.position).addScaledVector(fwd, 8); // so the next flight starts by looking where we were looking
    });
    if (new URLSearchParams(location.search).has('debug')) ctx.walk = { me, send, jump, nav };
  },
  exit() {},
};

// ------------------------------------------------------------------------------- the floor plan
function plan({ ui, building, stations, facts }, sets, jump) {
  const { h } = ui, NS = 'http://www.w3.org/2000/svg', s = (n, a = {}, ...k) => { const e = document.createElementNS(NS, n); for (const [q, v] of Object.entries(a)) e.setAttribute(q, v); e.append(...k); return e; };
  const rect = (b, c) => s('rect', { x: b.x0.toFixed(2), y: b.z0.toFixed(2), width: (b.x1 - b.x0).toFixed(2), height: (b.z1 - b.z0).toFixed(2), class: c }), svg = s('svg', { role: 'img', 'aria-label': 'Plan of the building. Press a place to go there.' }), Y = building.flows.yard;
  // name, level, what the plan shows, where to stand, and what to look at
  const PLACES = { in: ['Ground', 0, '-27 -27 54 54', [11.2, 11.9], [6.9, 9.4]], up: ['Upstairs', 1, '-27 -27 54 54', [6.8, 23.6], [3.4, 18.6]], out: ['Yard', 0, '-63 -43 126 86', [32.4, 22], [35, 14]] };
  let shown = null; const cone = s('path', { d: 'M0,0L-3.4,-7.5A8.2,8.2 0 0 1 3.4,-7.5Z', class: 'cone' }), dot = s('circle', { r: 1.25, class: 'me' }), who = s('g', {}, cone, dot);
  function draw(k) {
    shown = k; const [, lv, vb] = PLACES[k], out = k === 'out'; svg.replaceChildren(); svg.setAttribute('viewBox', vb);
    if (out) { svg.append(s('rect', { x: -63, y: 34, width: 126, height: 9, fill: 'var(--other)', opacity: 0.5 })); for (const [q, c] of [['hotOut', 'hot'], ['coldBack', 'cold'], ['toStore', 'cold'], ['toWell', 'hot'], ['fromWell', 'cold']]) { const p = Array.from({ length: 24 }, (_, i) => Y[q].getPoint(i / 23)); svg.append(s('path', { d: 'M' + p.map((v) => `${v.x.toFixed(1)},${v.z.toFixed(1)}`).join('L'), class: 'wet', stroke: `var(--${c})` })); } }
    svg.append(s('rect', { x: -25, y: -25, width: 50, height: 50, class: 'wallb' }));
    if (!lv) svg.append(s('line', { x1: 1.7, x2: 7.3, y1: 25, y2: 25, class: 'door' }), s('line', { x1: 25, x2: 25, y1: 19.6, y2: 22.4, class: 'door' }));
    const n = building.hall[lv].spots.length; sets[lv].forEach((b, i) => { if (b.board || b.x1 - b.x0 > 40 || b.z1 - b.z0 > 40 || (!out && (Math.abs(b.x0) > 26 || b.z0 > 24.6)) || b.top === 1.75 || b.top === 11) return; svg.append(rect(b, i < n ? 'rack' : 'solid')); });
    svg.append(s('rect', { x: LIFT.x - 1.2, y: LIFT.z - 1.2, width: 2.4, height: 2.4, class: 'lift' }));
    for (const st of stations) { const q = SIGNS[st.id]; if (!q || q[0] !== lv || (!out && (Math.abs(q[1]) > 25 || q[2] > 25))) continue; const t = s('title'); t.textContent = st.name; svg.append(s('circle', { cx: q[1], cy: q[2], r: out ? 2 : 1.35, class: 'st', 'data-go': st.id }, t)); }
    dot.setAttribute('r', out ? 2.2 : 1.25); cone.setAttribute('transform', out ? 'scale(1.9)' : ''); svg.append(who); for (const b of tabs.children) if (b.dataset.k) b.setAttribute('aria-pressed', String(b.dataset.k === k));
  }
  svg.addEventListener('click', (e) => { const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM().inverse()); jump(PLACES[shown][1], p.x, p.y, e.target.dataset?.go ?? e.target.getAttribute?.('data-go')); setFold(true); });
  const tabs = h('div.wk-tabs', { role: 'group', 'aria-label': 'Go to' }, Object.entries(PLACES).map(([k, [name, lv, , at, look]]) => h('button', { type: 'button', 'data-k': k, onClick: () => jump(lv, ...at, null, look) }, name)));
  // On a phone the plan stays folded away until it is asked for
  const el = h('div.wk-map.folded', tabs, svg, h('p.wk-left', 'Not drawn: stairs, fire exits, sprinklers, battery room, toilets, drains.')), fold = h('button.wk-fold', { type: 'button', onClick: () => setFold(!el.classList.contains('folded')) });
  function setFold(on) { el.classList.toggle('folded', on); fold.textContent = on ? 'Show the plan' : 'Hide the plan'; fold.setAttribute('aria-expanded', String(!on)); }
  tabs.append(fold); setFold(true);
  draw('out');
  return { el, set(me, indoors) { const k = me.level ? 'up' : indoors ? 'in' : 'out'; if (k !== shown) draw(k); who.setAttribute('transform', `translate(${me.x.toFixed(2)},${me.z.toFixed(2)}) rotate(${((-me.yaw * 180) / Math.PI).toFixed(1)})`); } };
}

// ------------------------------------------------------------ doors, the lift and the boards
function make(ctx) {
  const { world, building, kit, stations } = ctx, { THREE, V, own, mat, box, cyl, group, sign, flow } = kit, g = group(), P = building.parts, m4 = new THREE.Matrix4(), v = V(), zero = new THREE.Matrix4().makeScale(0, 0, 0); g.name = 'walk'; world.scene.add(g);
  const glass = mat('glass', { opacity: 0.3, roughness: 0.1 }), cover = [];
  /** Take wall panels out while people walk through: `pick(position)` says which. */
  function gap(part, pick) { part.g.traverse((o) => { if (!o.isInstancedMesh) return; for (let i = 0; i < o.count; i++) { o.getMatrixAt(i, m4); v.setFromMatrixPosition(m4); if (pick(v, o)) cover.push([o, i, m4.clone()]); } }); }
  gap(P.wallFront, (p, o) => o.geometry.parameters.height === 4.6 && p.y < 4 && Math.abs(p.x - 4.5) < 2); gap(P.wallRight, (p) => Math.abs(p.x + 21) < 0.2);
  const hidden = [P.wallFront, P.wallRight].map((q) => q.g.children.find((o) => o.geometry?.parameters?.width === 50.5)).concat(P.control.g.children.find((o) => o.geometry?.parameters?.depth === 9.5 && o.geometry.parameters.width < 0.1)).filter(Boolean);
  const F = DOORS.front, YD = DOORS.yard, CD = DOORS.control, y1 = building.DIM.level1;
  // front door: frame, glass over it, a canopy and a mat
  const l = F.x - F.w / 2, r = F.x + F.w / 2;
  g.add(box(l + 25.25, 0.5, 0.32, 'hot', (l - 25.25) / 2, 0, 25.13), box(25.25 - r, 0.5, 0.32, 'hot', (r + 25.25) / 2, 0, 25.13), box(0.16, 4.9, 0.3, 'carbon', l + 0.02, 0, 25.13), box(0.16, 4.9, 0.3, 'carbon', r - 0.02, 0, 25.13), box(F.w, 0.16, 0.34, 'carbon', F.x, 3.05, 25.13), box(F.w - 0.2, 1.7, 0.08, glass, F.x, 3.2, 25.13),
    box(1.45, 3.05, 0.06, glass, l + 0.8, 0, 25.28), box(1.45, 3.05, 0.06, glass, r - 0.8, 0, 25.28), box(F.w + 1.4, 0.14, 2.6, 'white', F.x, 3.24, 26.5), box(0.12, 3.24, 0.12, 'steel', l - 0.5, 0, 27.6), box(0.12, 3.24, 0.12, 'steel', r + 0.5, 0, 27.6), box(3.4, 0.03, 1.7, 'carbon', F.x, 0, 26.6));
  const way = sign('WAY IN', { w: 2.6, h: 0.5, bg: '#ff5a1f', ink: '#10222b', size: 0.8 }); way.position.set(F.x, 3.56, 27.81); g.add(way, box(2.7, 0.56, 0.06, 'carbon', F.x, 3.28, 27.77));
  // yard door in the right wall
  const a = YD.z - YD.w / 2, b = YD.z + YD.w / 2;
  g.add(box(0.32, 0.5, a + 25.25, 'hot', 25.13, 0, (a - 25.25) / 2), box(0.32, 0.5, 25.25 - b, 'hot', 25.13, 0, (b + 25.25) / 2), box(0.26, 7.8, YD.w, own(0xfbfaf6), 25.13, 3.1, YD.z), box(0.34, 3.1, 0.14, 'carbon', 25.13, 0, a + 0.05), box(0.34, 3.1, 0.14, 'carbon', 25.13, 0, b - 0.05), box(0.36, 0.14, YD.w, 'carbon', 25.13, 3.05, YD.z));
  const yard = sign('YARD', { w: 1.7, h: 0.5, size: 0.8 }); yard.position.set(24.93, 3.55, YD.z); yard.rotation.y = -Math.PI / 2; const inn = sign('WAY IN', { w: 1.9, h: 0.5, bg: '#ff5a1f', size: 0.8 }); inn.position.set(25.33, 3.55, YD.z); inn.rotation.y = Math.PI / 2; g.add(yard, inn);
  // control room door: the glass in two pieces
  const c0 = 14.45, c1 = 23.95, ca = CD.z - CD.w / 2, cb = CD.z + CD.w / 2;
  g.add(box(0.06, 3.2, ca - c0, glass, -13.4, y1, (c0 + ca) / 2), box(0.06, 3.2, c1 - cb, glass, -13.4, y1, (cb + c1) / 2), box(0.12, 3.2, 0.1, 'carbon', -13.4, y1, ca), box(0.12, 3.2, 0.1, 'carbon', -13.4, y1, cb), box(0.12, 0.12, CD.w, 'carbon', -13.4, y1 + 2.5, CD.z), box(0.06, 0.6, CD.w, glass, -13.4, y1 + 2.6, CD.z));
  const ctl = sign('CONTROL ROOM', { w: 1.7, h: 0.34, size: 0.72 }); ctl.position.set(-13.35, y1 + 2.9, CD.z); ctl.rotation.y = Math.PI / 2; g.add(ctl);
  // the lift: one car on each floor, swapped behind closed doors
  const W = LIFT.w, H = W / 2, wallM = own(0xe9ece9, { roughness: 0.7 }), lampOn = own(0xffffff, { basic: true }), cars = [0, 1].map((k) => {
    const car = group(box(W, 0.02, W, 'carbon', 0, 0.005, 0), box(0.1, 2.75, W, wallM, H, 0, 0), box(W, 2.75, 0.1, wallM, 0, 0, -H), box(W, 2.75, 0.1, wallM, 0, 0, H), box(0.1, 2.75, 0.42, wallM, -H, 0, -0.96), box(0.1, 2.75, 0.42, wallM, -H, 0, 0.96), box(0.1, 0.45, W, wallM, -H, 2.3, 0), box(W, 0.08, W, 'white', 0, 2.75, 0), box(1.3, 0.03, 0.16, lampOn, 0, 2.71, 0), box(0.05, 0.05, W - 0.3, 'galv', H - 0.12, 0.95, 0), box(1.7, 0.05, 0.05, 'galv', 0.1, 0.95, -H + 0.12), box(1.7, 0.05, 0.05, 'galv', 0.1, 0.95, H - 0.12), box(W + 0.12, k ? 0.5 : 2, W + 0.12, 'galv', 0, 2.84, 0));
    const doors = [-1, 1].map((s) => { const d = box(0.05, 2.3, 0.8, 'steel', -H + 0.08, 0, s * 0.39); const e = box(0.02, 2.3, 0.012, 'carbon', -H + 0.115, 0, s * 0.012); car.add(d, e); return { d, e, s }; });
    // a slot of light that slides past while the car moves
    const slot = box(0.02, 1.5, 0.16, 'carbon', -H + 0.115, 0.7, -0.4), glow = box(0.03, 0.3, 0.12, lampOn, -H + 0.12, 0, -0.4); glow.visible = false; slot.visible = false; car.add(slot, glow); doors.slot = slot; doors.glow = glow;
    const out = sign(k ? 'LIFT  ▼ GROUND' : 'LIFT  ▲ UPSTAIRS', { w: 2, h: 0.36, bg: '#1467b3', ink: '#ffffff', size: 0.68 }); out.position.set(-H - 0.07, 2.55, 0); out.rotation.y = -Math.PI / 2; const num = sign(k ? '1' : 'G', { w: 0.5, h: 0.32, bg: '#10222b', ink: '#ffd21f', size: 0.9 }); num.position.set(-H + 0.06, 2.5, 0); num.rotation.y = Math.PI / 2; car.add(out, num);
    car.position.set(LIFT.x, k ? y1 : 0, LIFT.z); g.add(car); return doors;
  });
  // boards, like site notices, two-sided
  const boards = Object.entries(SIGNS).filter(([id]) => stations.some((s) => s.id === id)).map(([id, [level, x, z, turn]]) => {
    const name = stations.find((s) => s.id === id).name, o = { w: 1.55, h: 0.5, size: 0.62 }, A = sign(name, o), B = sign(name, o); A.position.set(0, 1.5, 0.045); B.position.set(0, 1.5, -0.045); B.rotation.y = Math.PI;
    const q = group(cyl(0.34, 0.05, 'carbon', 0, 0, 0, 0.3, 28), cyl(0.035, 1.3, 'steel', 0, 0.05, 0, 0.035, 12), box(1.65, 0.6, 0.07, 'carbon', 0, 1.2, 0), A, B); q.position.set(x, level ? y1 : 0, z); q.rotation.y = turn; q.userData = { id, level }; g.add(q); return q;
  });
  const ringG = new THREE.RingGeometry(0.3, 0.4, 40).rotateX(-Math.PI / 2), spot = new THREE.Mesh(ringG, own(0xff5a1f, { basic: true, opacity: 0.95 })), dim = new THREE.Mesh(ringG, own(0xffffff, { basic: true, opacity: 0.75 })); spot.visible = dim.visible = false; g.add(spot, dim);
  // Water moving in the pipes overhead
  const beads = [0, 1].flatMap((k) => [['hot', 0xffe0c2], ['cold', 0xcfeaff]].flatMap(([n, color]) => building.flows[n + k].map((p) => { const f = flow(p, { color, size: 0.14, gap: 2.1, speed: 2.2, stretch: 1 }); bands(kit, f, 0.145, 0.34); f.position.y = k ? y1 : 0; g.add(f); return f; })));
  const lampMat = building.lampMat, lamps = [P.lights0, P.lights1].flatMap((p) => p.g.children);
  // The signs glow a little at night, as lit signs do
  const faces = []; g.traverse((o) => { if (o.material?.map) { faces.push(o.material); o.material.emissive.set(0xffffff); o.material.emissiveMap = o.material.map; } });
  let fade = 0;
  return {
    boards,
    show() { g.visible = true; for (const [o, i] of cover) { o.setMatrixAt(i, zero); o.instanceMatrix.needsUpdate = true; } hidden.forEach((o) => { o.visible = false; }); this.doors(0, 1); this.doors(1, 1); },
    hide() { g.visible = false; for (const [o, i, m] of cover) { o.setMatrixAt(i, m); o.instanceMatrix.needsUpdate = true; } hidden.forEach((o) => { o.visible = true; }); const n = world.isNight(); lamps.forEach((p) => { p.intensity = n ? 60 : 0; }); lampMat.emissiveIntensity = n ? 2.2 : 0.6; },
    light(night) { faces.forEach((m) => { m.emissiveIntensity = night ? 0.5 : 0; }); if (night) return; lamps.forEach((p) => { p.intensity = 34; }); lampMat.emissiveIntensity = 1.6; },
    doors(k, open) { cars[k].forEach(({ d, e, s }) => { d.position.z = s * (0.39 + open * 0.56); d.scale.z = 1 - open * 0.5; e.position.z = s * (0.012 + open * 0.75); }); cars[k].slot.visible = open < 0.05; if (open >= 0.05) cars[k].glow.visible = false; },
    slide(k, u, up) { const c = cars[k].glow, v = up ? 1 - (u % 1) : u % 1; c.visible = true; c.position.y = 0.72 + v * 1.16 + 0.15; },
    mark(x, y, z) { spot.position.set(x, y + 0.03, z); spot.visible = true; fade = 1; }, ghost(p, y) { dim.visible = !!p; if (p) dim.position.set(p.x, y + 0.025, p.z); },
    tick(dt) { beads.forEach((f) => dt && f.tick(dt)); if (fade > 0) { fade -= dt * 0.55; spot.material.opacity = Math.max(0, fade); spot.scale.setScalar(1 + (1 - fade) * 0.35); if (fade <= 0) spot.visible = false; } },
  };
}
