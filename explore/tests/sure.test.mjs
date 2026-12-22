import test from 'node:test';
import assert from 'node:assert/strict';
import F from '../data/facts.js';
import { core, tally, restsOn, layout, neighbours, isLineage } from '../js/modes/sure.js';
import { WORD } from '../js/words.js';
import { solids, navigator, SIGNS, LIFT } from '../js/modes/walk.js';

test('every element has one status and every status is defined', () => {
  const t = tally(F.unit); assert.equal(t.reduce((n, g) => n + g.list.length, 0), F.unit.elements.length);
  for (const e of F.unit.elements) { assert.ok(F.unit.statuses[e.status], e.id); assert.ok(F.unit.organs.includes(e.organ), e.id); }
});
test('the physical work: the counts printed in docs/CONVERGENCE.md', () => {
  const b = restsOn(F.graph, 'aska-physical/optifab'), n = (e) => b.filter((q) => q.evidence === e).length;
  assert.equal(b.length, 13); assert.equal(n('claimed'), 10); assert.equal(n('preprint'), 1); assert.equal(n(null), 2);
});
test('the few that hold up the building are the ones its sums are read from', () => {
  assert.deepEqual(core(F.graph).map((id) => id.split('/')[1]).sort(), ['funi-floors', 'funi-frame', 'optifab', 'venturi-collars', 'weft']);
});
test('the loop has ten links, four checked and two missing', () => {
  const n = (s) => F.unit.interfaces.filter((q) => q.status === s).length; assert.equal(F.unit.interfaces.length, 10); assert.equal(n('checked'), 4); assert.equal(n('missing'), 2);
});
test('the map places every repository once and every link joins two of them', () => {
  const p = layout(F.graph), rows = Object.keys(F.graph.layers); assert.equal(Object.keys(p).length, F.graph.nodes.length);
  assert.equal(new Set(Object.values(p).map((q) => `${q.row}/${q.i}`)).size, F.graph.nodes.length);
  for (const n of F.graph.nodes) assert.equal(rows[p[n.id].row], n.layer);
  for (const e of F.graph.edges) assert.ok(p[e.src] && p[e.dst]);
  const deg = F.graph.nodes.reduce((s, n) => { const q = neighbours(F.graph, n.id); return s + q.from.length + q.to.length; }, 0); assert.equal(deg, 2 * F.graph.edges.length);
  assert.ok(F.graph.edges.some(isLineage) && !F.graph.edges.every(isLineage));
});

test('no status is worded as if the building had been tested', () => {
  for (const k of [...Object.keys(F.unit.statuses), ...F.unit.interfaces.map((q) => q.status)]) assert.equal(WORD[k]?.length, 3, k);
  assert.match(WORD.checked[0], /sums/i); assert.match(WORD.checked[1], /Nobody has built it or tested it, and no outside engineer has reviewed it/);
});

const grid = [-18, -9, 0, 9, 18], spots = (n) => [-13.5, -4.5, 4.5, 13.5].flatMap((z) => [-1, 1].flatMap((s) => Array.from({ length: n }, (_, i) => { const c = Math.ceil(n / 2); return [(i < c ? -9 : 0) + 1.15 + (i % c) * 1.32, z + s * 1.75]; })));
const nav = [navigator(solids(0, { spots: spots(8), grid }), { x0: -64, x1: 64, z0: -44, z1: 44 }), navigator(solids(1, { spots: spots(7), grid }), { x0: -24.5, x1: 24.5, z0: -24.5, z1: 24.5 })];
test('walking: every sign and the lift can be reached, and no path goes through a wall', () => {
  const start = [[4.5, 32.5], [9.6, 20.6]], goals = Object.values(SIGNS).map(([l, x, z, a]) => [l, x + Math.sin(a) * 3.1, z + Math.cos(a) * 3.1]).concat([[0, LIFT.x, LIFT.z], [1, LIFT.x, LIFT.z]]);
  for (const [l, x, z] of goals) {
    const p = nav[l].path(start[l], [x, z]); assert.ok(p.length, `${l} ${x} ${z}`); const e = p.at(-1); assert.ok(Math.hypot(e[0] - x, e[1] - z) < 0.7, `stops short of ${x}, ${z}`);
    let a = start[l]; for (const b of p) { assert.ok(nav[l].clear(a, b) || Math.hypot(a[0] - b[0], a[1] - b[1]) < 1, `through a wall near ${b}`); a = b; }
  }
});
test('walking: walls stop you and doors do not', () => {
  assert.ok(nav[0].hits(-5, 25.1)); assert.ok(!nav[0].hits(4.5, 25.1)); assert.ok(!nav[0].hits(25.1, 21)); assert.ok(nav[0].hits(9, 9)); assert.ok(nav[1].hits(4.5, 25.1));
});
