// The cold store and the wall liner. Pure functions, checked against the certificates in explore/tests.

export const PCM_KWH = 2500, WATER_KWH_M3 = 11.5, PCM_KWH_M3 = 30, WATER_RISE = 10; // the 11.5 kWh is a rise of about 10 °C
/** Cold in a cubic metre of plain water that may warm by `rise` degrees. */
export const waterCold = (rise) => (WATER_KWH_M3 * rise) / WATER_RISE;

/** Minutes the store lasts with cooling off. `fixed_MW` is heat that stays when racks are shed. */
export function rideThrough(kwh, it_MW, shed, fixed_MW = 0) {
  const load = it_MW * (1 - shed) + fixed_MW;
  return load <= 0 ? Infinity : (kwh / 1000 / load) * 60;
}
/** Share of the load to shed so the store bridges an outage. */
export const shedNeeded = (kwh, it_MW, minutes) => Math.max(0, 1 - kwh / 1000 / (it_MW * (minutes / 60)));
/** Volume in cubic metres that holds the same cold. */
export const volume = (kwh, perM3) => kwh / perM3;
