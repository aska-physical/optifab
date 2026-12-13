/-
Family 1: exact worst-case interval enclosure, tight corner witnesses,
box width, and soundness/completeness of positive-clearance certification,
100% axiom-free over `IntCore`.
-/
import AthermalTolerance.Defs
import AthermalTolerance.Arith

namespace Athermal
open Int (ofNat negSucc)

theorem devSum_ge_neg_tolHalfWidth {cs : List Component} {deltas : List Int}
    (hv : Valid cs) (hw : WithinTol cs deltas) :
    -tolHalfWidth cs ≤ devSum cs deltas := by
  induction cs generalizing deltas with
  | nil =>
    cases deltas with
    | nil => exact leRefl 0
    | cons _ _ => exact False.elim hw
  | cons c cs ih =>
    cases deltas with
    | nil => exact False.elim hw
    | cons d ds =>
      change -(c.halfTol + tolHalfWidth cs) ≤ c.sign * d + devSum cs ds
      rw [negAdd]
      have h1 : -c.halfTol ≤ c.sign * d := by
        rcases hv.1.1 with hs | hs
        · rw [hs, oneMul]; exact hw.1
        · rw [hs, negMul, oneMul]; exact negLeNeg hw.2.1
      exact leAdd h1 (ih hv.2 hw.2.2)

theorem devSum_le_tolHalfWidth {cs : List Component} {deltas : List Int}
    (hv : Valid cs) (hw : WithinTol cs deltas) :
    devSum cs deltas ≤ tolHalfWidth cs := by
  induction cs generalizing deltas with
  | nil =>
    cases deltas with
    | nil => exact leRefl 0
    | cons _ _ => exact False.elim hw
  | cons c cs ih =>
    cases deltas with
    | nil => exact False.elim hw
    | cons d ds =>
      change c.sign * d + devSum cs ds ≤ c.halfTol + tolHalfWidth cs
      have h1 : c.sign * d ≤ c.halfTol := by
        rcases hv.1.1 with hs | hs
        · rw [hs, oneMul]; exact hw.2.1
        · rw [hs, negMul, oneMul]
          have h2 := negLeNeg hw.1
          rw [negNeg] at h2
          exact h2
      exact leAdd h1 (ih hv.2 hw.2.2)

theorem thermal_ge_minThermal (cs : List Component) {dTmin dT dTmax : Int}
    (hlo : dTmin ≤ dT) (hhi : dT ≤ dTmax) :
    minThermal cs dTmin dTmax ≤ Sth cs * dT := by
  unfold minThermal
  cases hS : Sth cs with
  | ofNat n =>
    exact mulLeMulOfNonnegLeft hlo (zeroLeOfOfNat n)
  | negSucc n =>
    exact mulLeMulOfNonposLeft hhi (leOfLt (negSuccLtZero n))

theorem thermal_le_maxThermal (cs : List Component) {dTmin dT dTmax : Int}
    (hlo : dTmin ≤ dT) (hhi : dT ≤ dTmax) :
    Sth cs * dT ≤ maxThermal cs dTmin dTmax := by
  unfold maxThermal
  cases hS : Sth cs with
  | ofNat n =>
    exact mulLeMulOfNonnegLeft hhi (zeroLeOfOfNat n)
  | negSucc n =>
    exact mulLeMulOfNonposLeft hlo (leOfLt (negSuccLtZero n))

theorem clearance_ge_worstCaseMin (c0 : Int) {cs : List Component} {deltas : List Int}
    {dTmin dT dTmax : Int}
    (hv : Valid cs) (hw : WithinTol cs deltas) (hlo : dTmin ≤ dT) (hhi : dT ≤ dTmax) :
    worstCaseMin c0 cs dTmin dTmax ≤ clearance c0 cs dT deltas := by
  unfold worstCaseMin clearance
  rw [subDef]
  exact leAdd (leAddLeft (thermal_ge_minThermal cs hlo hhi) c0)
    (devSum_ge_neg_tolHalfWidth hv hw)

theorem clearance_le_worstCaseMax (c0 : Int) {cs : List Component} {deltas : List Int}
    {dTmin dT dTmax : Int}
    (hv : Valid cs) (hw : WithinTol cs deltas) (hlo : dTmin ≤ dT) (hhi : dT ≤ dTmax) :
    clearance c0 cs dT deltas ≤ worstCaseMax c0 cs dTmin dTmax := by
  unfold worstCaseMax clearance
  exact leAdd (leAddLeft (thermal_le_maxThermal cs hlo hhi) c0)
    (devSum_le_tolHalfWidth hv hw)

theorem minCorner_achieves (c0 dTmin dTmax : Int) {cs : List Component} (hv : Valid cs) :
    clearance c0 cs (minCornerTemp cs dTmin dTmax) (minCornerDeltas cs) =
      worstCaseMin c0 cs dTmin dTmax := by
  rw [clearance_minCorner c0 _ hv]
  unfold worstCaseMin minThermal minCornerTemp
  cases Sth cs <;> rfl

theorem maxCorner_achieves (c0 dTmin dTmax : Int) {cs : List Component} (hv : Valid cs) :
    clearance c0 cs (maxCornerTemp cs dTmin dTmax) (maxCornerDeltas cs) =
      worstCaseMax c0 cs dTmin dTmax := by
  rw [clearance_maxCorner c0 _ hv]
  unfold worstCaseMax maxThermal maxCornerTemp
  cases Sth cs <;> rfl

theorem worstCase_width (c0 dTmin dTmax : Int) (cs : List Component) :
    worstCaseMax c0 cs dTmin dTmax - worstCaseMin c0 cs dTmin dTmax =
      absI (Sth cs) * (dTmax - dTmin) + 2 * tolHalfWidth cs := by
  have h2t : tolHalfWidth cs + tolHalfWidth cs = 2 * tolHalfWidth cs := by
    change tolHalfWidth cs + tolHalfWidth cs = (1 + 1) * tolHalfWidth cs
    rw [addMul, oneMul]
  have hbase (a b : Int) :
      (c0 + a + tolHalfWidth cs) - (c0 + b - tolHalfWidth cs) =
        (a - b) + 2 * tolHalfWidth cs := by
    rw [← h2t, subDef, subDef, negAdd, negNeg, negAdd, subDef]
    rw [addRightComm c0 a (tolHalfWidth cs)]
    rw [addAssoc (c0 + tolHalfWidth cs) a]
    rw [addAssoc (-c0) (-b) (tolHalfWidth cs)]
    rw [addLeftComm (c0 + tolHalfWidth cs) a]
    rw [← addAssoc (c0 + tolHalfWidth cs) (-c0) (-b + tolHalfWidth cs)]
    rw [addRightComm c0 (tolHalfWidth cs) (-c0), addNegCancel, zeroAdd]
    rw [addLeftComm (tolHalfWidth cs) (-b) (tolHalfWidth cs)]
    rw [← addAssoc a (-b) (tolHalfWidth cs + tolHalfWidth cs)]
  unfold worstCaseMax worstCaseMin maxThermal minThermal
  cases hS : Sth cs with
  | ofNat n =>
    rw [hbase]
    change (ofNat n * dTmax - ofNat n * dTmin) + 2 * tolHalfWidth cs =
      ofNat n * (dTmax - dTmin) + 2 * tolHalfWidth cs
    rw [mulSub]
  | negSucc n =>
    rw [hbase]
    change (negSucc n * dTmin - negSucc n * dTmax) + 2 * tolHalfWidth cs =
      -(negSucc n) * (dTmax - dTmin) + 2 * tolHalfWidth cs
    rw [negMul, mulSub, negSub]

theorem positive_clearance_iff (c0 dTmin dTmax : Int) {cs : List Component}
    (hv : Valid cs) (hT : dTmin ≤ dTmax) :
    (∀ dT deltas, dTmin ≤ dT → dT ≤ dTmax → WithinTol cs deltas →
      0 < clearance c0 cs dT deltas) ↔ 0 < worstCaseMin c0 cs dTmin dTmax := by
  constructor
  · intro h
    have ht := minCornerTemp_valid cs hT
    have hp := h (minCornerTemp cs dTmin dTmax) (minCornerDeltas cs) ht.1 ht.2
      (withinTol_minCorner hv)
    rw [minCorner_achieves c0 dTmin dTmax hv] at hp
    exact hp
  · intro h dT deltas hlo hhi hw
    exact ltOfLtOfLe h (clearance_ge_worstCaseMin c0 hv hw hlo hhi)

end Athermal
