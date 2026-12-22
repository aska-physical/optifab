// Where the power of one fixed grid connection goes. From funi-frame/verify.py and docs/MODEL.md, section 1.
// Pure functions, checked against the certificates in explore/tests. Powers are in MW.

export const IT = 10, RACKS = 120, LOOP_COP = 28, OTHER = 0.2;
export const RACK_MW = IT / RACKS;
const PASSIVE = 200 * 25 * 50e-6 + 0.55 * 2500 * 93e-6; // heat the piles and the roof take for nothing

/** Electricity the cooling takes at the design load. `cop` is the heat an ordinary chiller moves per unit of it. The source uses 3. */
export const ordinaryAt = (cop = 3) => IT / cop + 0.27;
export const coolingOrdinary = ordinaryAt(), coolingOurs = (IT - PASSIVE) / LOOP_COP + 0.195;
/** Power drawn in all for each unit that reaches a server (PUE). */
export const PUE = { ordinary: (IT + coolingOrdinary + OTHER) / IT, ours: (IT + coolingOurs + OTHER) / IT };
const pueOf = (kind, cop) => (kind === 'ours' ? PUE.ours : (IT + ordinaryAt(cop) + OTHER) / IT);
/** The one grid connection both are given. It is what the ordinary site needs at a COP of 3. */
export const GRID = IT * PUE.ordinary;
export const FREED = coolingOrdinary - coolingOurs;

/** Power for cooling and the building, for a server load. `grow` 'all': every overhead grows with the load. 'loop': only the water loop does. */
export function overhead(it, kind, grow = 'all', cop = 3) {
  const share = pueOf(kind, cop) - 1;
  return kind === 'ours' && grow === 'loop' ? IT * share + (it - IT) / LOOP_COP : it * share;
}
export const draw = (it, kind, grow, cop) => it + overhead(it, kind, grow, cop);
/** The most server load the connection carries. */
export const most = (kind, grow = 'all', cop = 3) => (kind === 'ours' && grow === 'loop' ? IT + FREED / (1 + 1 / LOOP_COP) : GRID / pueOf(kind, cop));
/** The same in whole racks. */
export const mostRacks = (kind, grow, cop) => Math.floor((most(kind, grow, cop) + 1e-9) / RACK_MW);
/** Does this load fit? 'yes', 'no', or 'maybe' when it depends on how the overhead grows. */
export function fits(it, kind, cop = 3) {
  const e = 1e-9;
  if (it <= most(kind, 'all', cop) + e) return 'yes';
  return it <= most(kind, 'loop', cop) + e ? 'maybe' : 'no';
}
/** Drinking water evaporated by ordinary cooling, million litres a year, at the upstream 1.8 litres per kWh. */
export const water = (it) => it * 8.76 * 1.8;
