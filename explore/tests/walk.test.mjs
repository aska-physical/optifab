import test from 'node:test';
import assert from 'node:assert/strict';
import { solids, navigator, SIGNS, LIFT } from '../js/modes/walk.js';

// The same rack layout as building.js
const grid = [-18, -9, 0, 9, 18], racks = (perRow) => [-13.5, -4.5, 4.5, 13.5].flatMap((z) => [-1, 1].flatMap((s) => Array.from({ length: perRow }, (_, i) => { const half = Math.ceil(perRow / 2); return [(i < half ? -9 : 0) + 1.15 + (i % half) * 1.32, z + s * 1.75]; })));
const nav = [navigator(solids(0, { spots: racks(8), grid }), { x0: -64, x1: 64, z0: -44, z1: 44 }), navigator(solids(1, { spots: racks(7), grid }), { x0: -24.5, x1: 24.5, z0: -24.5, z1: 24.5 })];
const HOME = [[4.5, 32.5], [8, 21]];

test('every open spot joins up, so nobody can be shut in', () => {
  for (const [k, half] of [[0, [64, 44]], [1, [24.5, 24.5]]]) { const home = nav[k].isle(...HOME[k]); for (let x = -half[0]; x <= half[0]; x += 0.5) for (let z = -half[1]; z <= half[1]; z += 0.5) if (!nav[k].hits(x, z)) assert.equal(nav[k].isle(x, z), home, `shut in at ${x}, ${z} on level ${k}`); }
});
test('the way to every board, and from it to the lift, meets nothing solid', () => {
  for (const [id, [k, x, z, turn]] of Object.entries(SIGNS)) {
    const at = [x + Math.sin(turn) * 2.2, z + Math.cos(turn) * 2.2];
    for (const [a, b] of [[HOME[k], at], [nav[k].near(...at), [LIFT.x, LIFT.z]]]) {
      const p = [a, ...nav[k].path(a, b)]; assert.ok(p.length > 1, id);
      for (let i = 1; i < p.length; i++) assert.ok(nav[k].clear(p[i - 1], p[i]), `${id}: walks through something near ${p[i]}`);
      const end = p.at(-1); assert.ok(Math.hypot(end[0] - b[0], end[1] - b[1]) < 0.9, `${id}: stops short at ${end}`);
    }
  }
});
test('solid things stop you: door glass, a wall, a board, the lift walls', () => {
  assert.ok(nav[0].hits(2.3, 25.2) && nav[0].hits(15, 25.1) && nav[0].hits(-22.8, 6) && nav[1].hits(LIFT.x + 1.1, LIFT.z));
  assert.ok(!nav[0].hits(4.5, 25.2) && !nav[0].hits(25.1, 21) && !nav[1].hits(-13.4, 19.6));
  for (const n of nav) assert.ok(!n.hits(17.5, -4.5) && !n.hits(21, 0) && !n.hits(23.4, -6), 'the coolant headers run overhead, so the way is clear');
  for (const [k, x, z] of Object.values(SIGNS)) assert.ok(nav[k].hits(x, z));
});
