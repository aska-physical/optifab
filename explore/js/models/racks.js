// Where the power of one fixed grid connection goes. From funi-frame/verify.py and docs/MODEL.md, section 1.
// Pure functions, checked against the certificates in explore/tests. Powers are in MW.

export const IT = 10, RACKS = 120, LOOP_COP = 28, OTHER = 0.2;
export const RACK_MW = IT / RACKS;
const PASSIVE = 200 * 25 * 50e-6 + 0.55 * 2500 * 93e-6; // heat the piles and the roof take for nothing

/** Electricity the cooling takes at the design load. */
export const coolingOrdinary = IT / 3 + 0.27, coolingOurs = (IT - PASSIVE) / LOOP_COP + 0.195;
/** Power drawn in all for each unit that reaches a server (PUE). */
export const PUE = { ordinary: (IT + coolingOrdinary + OTHER) / IT, ours: (IT + coolingOurs + OTHER) / IT };
/** The one grid connection both are given. */
export const GRID = IT * PUE.ordinary;
export const FREED = coolingOrdinary - coolingOurs;

/** Power for cooling and the building, for a server load. `grow` 'all': every overhead grows with the load. 'loop': only the water loop does. */
export function overhead(it, kind, grow = 'all') {
  const share = PUE[kind] - 1;
  return kind === 'ours' && grow === 'loop' ? IT * share + (it - IT) / LOOP_COP : it * share;
}
export const draw = (it, kind, grow) => it + overhead(it, kind, grow);
/** The most server load the connection carries. */
export const most = (kind, grow = 'all') => (kind === 'ours' && grow === 'loop' ? IT + FREED / (1 + 1 / LOOP_COP) : GRID / PUE[kind]);
/** Does this load fit? 'yes', 'no', or 'maybe' when it depends on how the overhead grows. */
export function fits(it, kind) {
  const e = 1e-9;
  if (it <= most(kind, 'all') + e) return 'yes';
  return it <= most(kind, 'loop') + e ? 'maybe' : 'no';
}
/** Drinking water evaporated by ordinary cooling, million litres a year, at the upstream 1.8 litres per kWh. */
export const water = (it) => it * 8.76 * 1.8;
