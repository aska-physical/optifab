/-
Athermalized Tolerance Stackup, Correlated Thermal-Drift Failure of RSS,
and CNC Toolpath Offset Clearance — exact integer certificates.

Pure Lean 4 core (`Init` only): zero Mathlib, zero `sorry`, zero custom
axioms, zero `native_decide`, zero `propext`, zero `Quot.sound`, and zero
`Classical.choice`. Every theorem below reports empty axiom dependencies
(`does not depend on any axioms`).
-/
import AthermalTolerance.IntCore
import AthermalTolerance.Defs
import AthermalTolerance.Arith
import AthermalTolerance.Interval
import AthermalTolerance.Athermal
import AthermalTolerance.RSS
import AthermalTolerance.CNC
import AthermalTolerance.Scaling

open Athermal

-- Family 0: definitions and structural lemmas
#print axioms Athermal.sign_sq
#print axioms Athermal.valid_append
#print axioms Athermal.withinTol_length
#print axioms Athermal.devSum_zero
#print axioms Athermal.devSum_minCorner
#print axioms Athermal.devSum_maxCorner
#print axioms Athermal.withinTol_minCorner
#print axioms Athermal.withinTol_maxCorner
#print axioms Athermal.minCornerTemp_valid
#print axioms Athermal.maxCornerTemp_valid
#print axioms Athermal.sth_append
#print axioms Athermal.tolHalfWidth_append
#print axioms Athermal.sth_eq_pos_sub_neg
#print axioms Athermal.clearance_minCorner
#print axioms Athermal.clearance_maxCorner

-- Arithmetic helpers
#print axioms Athermal.sq_nonneg
#print axioms Athermal.sq_add
#print axioms Athermal.sq_sub
#print axioms Athermal.two_mul_le_add_sq
#print axioms Athermal.mul_neg_iff
#print axioms Athermal.absI_nonneg
#print axioms Athermal.absI_ge_self
#print axioms Athermal.absI_of_nonneg
#print axioms Athermal.absI_of_neg
#print axioms Athermal.pos_mul_iff
#print axioms Athermal.nonneg_mul_iff
#print axioms Athermal.neg_mul_iff
#print axioms Athermal.rat_order_scale_iff
#print axioms Athermal.rat_order_trans
#print axioms Athermal.pow2_pos

-- Family 1: exact worst-case interval enclosure and tight corner witnesses
#print axioms Athermal.devSum_ge_neg_tolHalfWidth
#print axioms Athermal.devSum_le_tolHalfWidth
#print axioms Athermal.thermal_ge_minThermal
#print axioms Athermal.thermal_le_maxThermal
#print axioms Athermal.clearance_ge_worstCaseMin
#print axioms Athermal.clearance_le_worstCaseMax
#print axioms Athermal.minCorner_achieves
#print axioms Athermal.maxCorner_achieves
#print axioms Athermal.worstCase_width
#print axioms Athermal.positive_clearance_iff

-- Family 2: exact athermalization hyperplane
#print axioms Athermal.athermal_iff_endpoints
#print axioms Athermal.athermal_iff_all
#print axioms Athermal.two_material_ratio
#print axioms Athermal.balance_law
#print axioms Athermal.thermal_width_collapse_min
#print axioms Athermal.thermal_width_collapse_max
#print axioms Athermal.unbounded_drift
#print axioms Athermal.optical_bench_athermal_witness

-- Family 3: Cauchy-Schwarz tightness and RSS under-certification
#print axioms Athermal.l1Norm_nonneg
#print axioms Athermal.l2NormSq_le_l1Norm_sq
#print axioms Athermal.cauchy_schwarz_aux
#print axioms Athermal.cauchy_schwarz
#print axioms Athermal.l1Norm_repInt
#print axioms Athermal.l2NormSq_repInt
#print axioms Athermal.uniform_tightness
#print axioms Athermal.uniform_strict
#print axioms Athermal.correlated_thermal_ge
#print axioms Athermal.correlated_thermal_strict
#print axioms Athermal.thermalShifts_l1
#print axioms Athermal.clearance_minCorner_eq_loss
#print axioms Athermal.rss_under_certification
#print axioms Athermal.spindle_rss_failure_witness

-- Family 4: CNC toolpath offset clearance and Minkowski serial additivity
#print axioms Athermal.effRadius_mono
#print axioms Athermal.no_overcut_iff
#print axioms Athermal.overcut_witness
#print axioms Athermal.slot_clearance_iff
#print axioms Athermal.slot_halfwidth
#print axioms Athermal.minkowski_min
#print axioms Athermal.minkowski_max
#print axioms Athermal.cancellation_tightening_min
#print axioms Athermal.cancellation_tightening_max
#print axioms Athermal.serial_same_sign_witness
#print axioms Athermal.serial_cancellation_witness
#print axioms Athermal.cnc_pass_witness
#print axioms Athermal.cnc_overcut_witness

-- Family 5: fixed-point scaling and rational order invariance
#print axioms Athermal.sth_scale
#print axioms Athermal.tolHalfWidth_scale
#print axioms Athermal.devSum_scale
#print axioms Athermal.clearance_scale
#print axioms Athermal.valid_scale
#print axioms Athermal.withinTol_scale
#print axioms Athermal.worstCaseMin_scale
#print axioms Athermal.worstCaseMax_scale
#print axioms Athermal.clearance_pos_iff
#print axioms Athermal.clearance_nonneg_iff
#print axioms Athermal.clearance_neg_iff
#print axioms Athermal.sth_zero_iff
#print axioms Athermal.exact_float_boundary_negative
#print axioms Athermal.binary64_sign_flip_exact
