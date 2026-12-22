// Two sensors that do not exist yet, and how their errors leak into four checks that do.
// Blocks A, B and D are those of studies/schur-metrology-closure. The verdict is exact; the eigenvalue is not.
import { Q } from './network.js';

/** Spare share of each check on its own. The first four are certified, the last two belong to the missing sensors. */
export const CHECKS = [
  { id: 'floor_punching_collar', name: 'Column collar', spare: '27419/137820' },
  { id: 'sensor_power_at_airflow_turndown', name: 'Sensor power', spare: '692/3003' },
  { id: 'floor_walking_vibration', name: 'Floor bounce', spare: '48/125' },
  { id: 'sorption_drive_heat', name: 'Chiller heat', spare: '6081/8500' },
  { id: 'N3', name: 'Vibration sensor', spare: '8209/10000' },
  { id: 'N4', name: 'Temperature sensor', spare: '474037/970500' },
];
export const A = CHECKS.slice(0, 4).map((c) => Q(c.spare));
/** How much each sensor's error reaches each check: rows are checks, columns are vibration and temperature. */
export const B = [['1/5', '0'], ['1/4', '1/4'], ['1/5', '0'], ['0', '1/2']].map((r) => r.map((x) => Q(x)));
export const D = [[Q(CHECKS[4].spare), Q('1/10')], [Q('1/10'), Q(CHECKS[5].spare)]];
/** The coupling at which the combined check fails lies between these two. */
export const BRACKET = ['186073/250000', '744293/1000000'];

/** What is left of the four checks once the sensors' errors are counted: S = A − τ B ((1 + η) D)⁻¹ Bᵀ, exactly. */
export function combined(tau, eta = Q(0)) {
  const [[a, b], [c, d]] = D, det = a.mul(d).sub(b.mul(c)), inv = [[d.div(det), Q(0).sub(b).div(det)], [Q(0).sub(c).div(det), a.div(det)]];
  const k = Q(tau).div(Q(1).add(eta));
  return A.map((ai, i) => A.map((_, j) => {
    let s = Q(0); for (let p = 0; p < 2; p++) for (let q = 0; q < 2; q++) s = s.add(B[i][p].mul(inv[p][q]).mul(B[j][q]));
    return (i === j ? ai : Q(0)).sub(k.mul(s));
  }));
}
/** The leading minors of a symmetric matrix, exactly. All above zero means it stands. */
export function minors(M) {
  const m = M.map((r) => r.slice()), n = m.length, out = []; let det = Q(1);
  for (let k = 0; k < n; k++) {
    det = det.mul(m[k][k]); out.push(det);
    if (m[k][k].n === 0n) break;
    for (let i = k + 1; i < n; i++) { const f = m[i][k].div(m[k][k]); for (let j = k; j < n; j++) m[i][j] = m[i][j].sub(f.mul(m[k][j])); }
  }
  return out;
}
export const stands = (tau, eta) => { const m = minors(combined(tau, eta)); return m.length === 4 && m.every((x) => x.n > 0n); };

/** Smallest eigenvalue of a symmetric matrix of numbers, by Jacobi rotations. */
export function smallest(M) {
  const a = M.map((r) => r.map((x) => (typeof x === 'number' ? x : x.value))), n = a.length;
  for (let sweep = 0; sweep < 30; sweep++) {
    let off = 0;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
      off += a[p][q] ** 2; if (Math.abs(a[p][q]) < 1e-18) continue;
      const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++) { const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; }
      for (let k = 0; k < n; k++) { const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; }
    }
    if (off < 1e-24) break;
  }
  return Math.min(...a.map((r, i) => r[i]));
}
/** Smallest eigenvalue of the combined check. */
export const lambda = (tau, eta) => smallest(combined(tau, eta));
/** The coupling at which it reaches zero, for a given calibration. */
export function failsAt(eta = Q(0)) {
  let lo = 0, hi = 8; for (let i = 0; i < 40; i++) { const m = (lo + hi) / 2; if (stands(Q(Math.round(m * 1e9), 1e9), eta)) lo = m; else hi = m; }
  return hi;
}

/** Joint angles of a two-part arm. (x, y) is measured from the shoulder. Drawn, with lengths chosen for the picture. */
export function elbow(x, y, a, b) {
  const d = Math.min(Math.hypot(x, y), a + b - 1e-6), up = Math.atan2(y, x);
  const s = up + Math.acos((a * a + d * d - b * b) / (2 * a * d)), e = Math.acos((a * a + b * b - d * d) / (2 * a * b)) - Math.PI;
  return { shoulder: s, elbow: e };
}
