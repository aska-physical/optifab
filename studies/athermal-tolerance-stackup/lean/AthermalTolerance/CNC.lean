/-
Family 4: exact CNC corner-fillet / toolpath offset clearance and
Minkowski serial additivity with strict thermal-cancellation tightening,
100% axiom-free over `IntCore`.
-/
import AthermalTolerance.Defs
import AthermalTolerance.Arith

namespace Athermal
open Int (ofNat negSucc)

def effRadius (rTool eRunout eDefl rToolAlpha dT : Int) : Int :=
  rTool + eRunout + eDefl + rToolAlpha * dT

theorem effRadius_mono (rTool eRunout eDefl : Int) {rToolAlpha dT1 dT2 : Int}
    (hα : 0 ≤ rToolAlpha) (h : dT1 ≤ dT2) :
    effRadius rTool eRunout eDefl rToolAlpha dT1 ≤
      effRadius rTool eRunout eDefl rToolAlpha dT2 :=
  leAddLeft (mulLeMulOfNonnegLeft h hα) (rTool + eRunout + eDefl)

theorem no_overcut_iff (rTool eRunout eDefl rFillet : Int) {rToolAlpha dTmin dTmax : Int}
    (hα : 0 ≤ rToolAlpha) (hT : dTmin ≤ dTmax) :
    (∀ dT, dTmin ≤ dT ∧ dT ≤ dTmax →
      effRadius rTool eRunout eDefl rToolAlpha dT ≤ rFillet) ↔
    effRadius rTool eRunout eDefl rToolAlpha dTmax ≤ rFillet := by
  constructor
  · intro h
    exact h dTmax ⟨hT, leRefl dTmax⟩
  · intro h dT hdT
    exact leTrans (effRadius_mono rTool eRunout eDefl hα hdT.2) h

theorem overcut_witness (rTool eRunout eDefl rToolAlpha rFillet : Int) {dTmin dTmax : Int}
    (hT : dTmin ≤ dTmax) (h : rFillet < effRadius rTool eRunout eDefl rToolAlpha dTmax) :
    ∃ dT, dTmin ≤ dT ∧ dT ≤ dTmax ∧
      rFillet < effRadius rTool eRunout eDefl rToolAlpha dT ∧
      0 < effRadius rTool eRunout eDefl rToolAlpha dT - rFillet := by
  refine ⟨dTmax, hT, leRefl dTmax, h, ?_⟩
  have h1 := ltAddRight h (-rFillet)
  rw [addNegCancel] at h1
  exact h1

theorem slot_clearance_iff (rTool eRunout eDefl slotWidth : Int) {rToolAlpha dTmin dTmax : Int}
    (hα : 0 ≤ rToolAlpha) (hT : dTmin ≤ dTmax) :
    (∀ dT, dTmin ≤ dT ∧ dT ≤ dTmax →
      2 * effRadius rTool eRunout eDefl rToolAlpha dT ≤ slotWidth) ↔
    2 * effRadius rTool eRunout eDefl rToolAlpha dTmax ≤ slotWidth := by
  constructor
  · intro h
    exact h dTmax ⟨hT, leRefl dTmax⟩
  · intro h dT hdT
    have hm := effRadius_mono rTool eRunout eDefl hα hdT.2
    have h2 : (0 : Int) ≤ 2 := Int.NonNeg.mk 2
    have hm2 := mulLeMulOfNonnegLeft hm h2
    exact leTrans hm2 h

theorem slot_halfwidth (rTool eRunout eDefl rToolAlpha dT slotWidth : Int)
    (h : 2 * effRadius rTool eRunout eDefl rToolAlpha dT ≤ slotWidth) :
    effRadius rTool eRunout eDefl rToolAlpha dT ≤
      slotWidth - effRadius rTool eRunout eDefl rToolAlpha dT := by
  let r := effRadius rTool eRunout eDefl rToolAlpha dT
  have h2 : r + r = 2 * r := by
    change r + r = (1 + 1) * r
    rw [addMul, oneMul]
  change 2 * r ≤ slotWidth at h
  change r ≤ slotWidth - r
  rw [← h2] at h
  have h3 := leAddRight h (-r)
  rw [addAssoc, addNegCancel, addZero] at h3
  exact h3

private theorem minThermal_eq_left {cs : List Component} {dTmin dTmax : Int}
    (h : 0 ≤ Sth cs) : minThermal cs dTmin dTmax = Sth cs * dTmin := by
  unfold minThermal
  cases hS : Sth cs with
  | ofNat _ => rfl
  | negSucc n =>
    rw [hS] at h
    exact False.elim (notLeOfLt (negSuccLtZero n) h)

private theorem minThermal_eq_right {cs : List Component} {dTmin dTmax : Int}
    (h : Sth cs ≤ 0) : minThermal cs dTmin dTmax = Sth cs * dTmax := by
  unfold minThermal
  cases hS : Sth cs with
  | ofNat n =>
    cases n with
    | zero => change 0 * dTmin = 0 * dTmax; rw [zeroMul, zeroMul]
    | succ n =>
      rw [hS] at h
      exact False.elim (notLeOfLt (zeroLtOfNatSucc n) h)
  | negSucc _ => rfl

private theorem maxThermal_eq_right {cs : List Component} {dTmin dTmax : Int}
    (h : 0 ≤ Sth cs) : maxThermal cs dTmin dTmax = Sth cs * dTmax := by
  unfold maxThermal
  cases hS : Sth cs with
  | ofNat _ => rfl
  | negSucc n =>
    rw [hS] at h
    exact False.elim (notLeOfLt (negSuccLtZero n) h)

private theorem maxThermal_eq_left {cs : List Component} {dTmin dTmax : Int}
    (h : Sth cs ≤ 0) : maxThermal cs dTmin dTmax = Sth cs * dTmin := by
  unfold maxThermal
  cases hS : Sth cs with
  | ofNat n =>
    cases n with
    | zero => change 0 * dTmax = 0 * dTmin; rw [zeroMul, zeroMul]
    | succ n =>
      rw [hS] at h
      exact False.elim (notLeOfLt (zeroLtOfNatSucc n) h)
  | negSucc _ => rfl

private theorem rearrange4 (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [← addAssoc (a + b) c d, addRightComm a b c, addAssoc (a + c) b d]

private theorem rearrange_min (a b c d e f : Int) :
    (a + b) + (c + d) - (e + f) = (a + c - e) + (b + d - f) := by
  rw [subDef, subDef, subDef, negAdd, rearrange4 a b c d, rearrange4 (a + c) (b + d) (-e) (-f)]

private theorem rearrange_max (a b c d e f : Int) :
    (a + b) + (c + d) + (e + f) = (a + c + e) + (b + d + f) := by
  rw [rearrange4 a b c d, rearrange4 (a + c) (b + d) e f]

theorem minkowski_min (c01 c02 dTmin dTmax : Int) {cs1 cs2 : List Component}
    (h : 0 ≤ Sth cs1 * Sth cs2) :
    worstCaseMin (c01 + c02) (cs1 ++ cs2) dTmin dTmax =
      worstCaseMin c01 cs1 dTmin dTmax + worstCaseMin c02 cs2 dTmin dTmax := by
  unfold worstCaseMin
  rw [tolHalfWidth_append]
  rcases leOrLt 0 (Sth cs1) with h1 | h1
  · rcases leOrLt 0 (Sth cs2) with h2 | h2
    · have hs : 0 ≤ Sth (cs1 ++ cs2) := by rw [sth_append]; exact leAdd h1 h2
      rw [minThermal_eq_left hs, minThermal_eq_left h1, minThermal_eq_left h2,
        sth_append, addMul, rearrange_min]
    · rcases ltOrEqOfLe h1 with hp | hz
      · exact False.elim (notLeOfLt (mulNegOfPosOfNeg hp h2) h)
      · have h1le : Sth cs1 ≤ 0 := by rw [← hz]; exact leRefl 0
        have h2le : Sth cs2 ≤ 0 := leOfLt h2
        have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
        rw [minThermal_eq_right hs, minThermal_eq_right h1le, minThermal_eq_right h2le,
          sth_append, addMul, rearrange_min]
  · rcases leOrLt 0 (Sth cs2) with h2 | h2
    · rcases ltOrEqOfLe h2 with hp | hz
      · have hn := mulNegOfPosOfNeg hp h1
        rw [mulComm] at hn
        exact False.elim (notLeOfLt hn h)
      · have h1le : Sth cs1 ≤ 0 := leOfLt h1
        have h2le : Sth cs2 ≤ 0 := by rw [← hz]; exact leRefl 0
        have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
        rw [minThermal_eq_right hs, minThermal_eq_right h1le, minThermal_eq_right h2le,
          sth_append, addMul, rearrange_min]
    · have h1le : Sth cs1 ≤ 0 := leOfLt h1
      have h2le : Sth cs2 ≤ 0 := leOfLt h2
      have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
      rw [minThermal_eq_right hs, minThermal_eq_right h1le, minThermal_eq_right h2le,
        sth_append, addMul, rearrange_min]

theorem minkowski_max (c01 c02 dTmin dTmax : Int) {cs1 cs2 : List Component}
    (h : 0 ≤ Sth cs1 * Sth cs2) :
    worstCaseMax (c01 + c02) (cs1 ++ cs2) dTmin dTmax =
      worstCaseMax c01 cs1 dTmin dTmax + worstCaseMax c02 cs2 dTmin dTmax := by
  unfold worstCaseMax
  rw [tolHalfWidth_append]
  rcases leOrLt 0 (Sth cs1) with h1 | h1
  · rcases leOrLt 0 (Sth cs2) with h2 | h2
    · have hs : 0 ≤ Sth (cs1 ++ cs2) := by rw [sth_append]; exact leAdd h1 h2
      rw [maxThermal_eq_right hs, maxThermal_eq_right h1, maxThermal_eq_right h2,
        sth_append, addMul, rearrange_max]
    · rcases ltOrEqOfLe h1 with hp | hz
      · exact False.elim (notLeOfLt (mulNegOfPosOfNeg hp h2) h)
      · have h1le : Sth cs1 ≤ 0 := by rw [← hz]; exact leRefl 0
        have h2le : Sth cs2 ≤ 0 := leOfLt h2
        have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
        rw [maxThermal_eq_left hs, maxThermal_eq_left h1le, maxThermal_eq_left h2le,
          sth_append, addMul, rearrange_max]
  · rcases leOrLt 0 (Sth cs2) with h2 | h2
    · rcases ltOrEqOfLe h2 with hp | hz
      · have hn := mulNegOfPosOfNeg hp h1
        rw [mulComm] at hn
        exact False.elim (notLeOfLt hn h)
      · have h1le : Sth cs1 ≤ 0 := leOfLt h1
        have h2le : Sth cs2 ≤ 0 := by rw [← hz]; exact leRefl 0
        have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
        rw [maxThermal_eq_left hs, maxThermal_eq_left h1le, maxThermal_eq_left h2le,
          sth_append, addMul, rearrange_max]
    · have h1le : Sth cs1 ≤ 0 := leOfLt h1
      have h2le : Sth cs2 ≤ 0 := leOfLt h2
      have hs : Sth (cs1 ++ cs2) ≤ 0 := by rw [sth_append]; exact leAdd h1le h2le
      rw [maxThermal_eq_left hs, maxThermal_eq_left h1le, maxThermal_eq_left h2le,
        sth_append, addMul, rearrange_max]

theorem cancellation_tightening_min (c01 c02 dTmin dTmax : Int) {cs1 cs2 : List Component}
    (h : Sth cs1 * Sth cs2 < 0) (hT : dTmin < dTmax) :
    worstCaseMin c01 cs1 dTmin dTmax + worstCaseMin c02 cs2 dTmin dTmax <
      worstCaseMin (c01 + c02) (cs1 ++ cs2) dTmin dTmax := by
  unfold worstCaseMin
  rw [tolHalfWidth_append]
  rcases (mul_neg_iff (Sth cs1) (Sth cs2)).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [minThermal_eq_left (leOfLt h1), minThermal_eq_right (leOfLt h2), ← rearrange_min]
    rcases leOrLt 0 (Sth (cs1 ++ cs2)) with hs | hs
    · rw [minThermal_eq_left hs, sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddLeft (mulLtMulOfNegLeft hT h2) (Sth cs1 * dTmin)) (c01 + c02))
        (-(tolHalfWidth cs1 + tolHalfWidth cs2))
    · rw [minThermal_eq_right (leOfLt hs), sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddRight (mulLtMulOfPosLeft hT h1) (Sth cs2 * dTmax)) (c01 + c02))
        (-(tolHalfWidth cs1 + tolHalfWidth cs2))
  · rw [minThermal_eq_right (leOfLt h1), minThermal_eq_left (leOfLt h2), ← rearrange_min]
    rcases leOrLt 0 (Sth (cs1 ++ cs2)) with hs | hs
    · rw [minThermal_eq_left hs, sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddRight (mulLtMulOfNegLeft hT h1) (Sth cs2 * dTmin)) (c01 + c02))
        (-(tolHalfWidth cs1 + tolHalfWidth cs2))
    · rw [minThermal_eq_right (leOfLt hs), sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddLeft (mulLtMulOfPosLeft hT h2) (Sth cs1 * dTmax)) (c01 + c02))
        (-(tolHalfWidth cs1 + tolHalfWidth cs2))

theorem cancellation_tightening_max (c01 c02 dTmin dTmax : Int) {cs1 cs2 : List Component}
    (h : Sth cs1 * Sth cs2 < 0) (hT : dTmin < dTmax) :
    worstCaseMax (c01 + c02) (cs1 ++ cs2) dTmin dTmax <
      worstCaseMax c01 cs1 dTmin dTmax + worstCaseMax c02 cs2 dTmin dTmax := by
  unfold worstCaseMax
  rw [tolHalfWidth_append]
  rcases (mul_neg_iff (Sth cs1) (Sth cs2)).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [maxThermal_eq_right (leOfLt h1), maxThermal_eq_left (leOfLt h2), ← rearrange_max]
    rcases leOrLt 0 (Sth (cs1 ++ cs2)) with hs | hs
    · rw [maxThermal_eq_right hs, sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddLeft (mulLtMulOfNegLeft hT h2) (Sth cs1 * dTmax)) (c01 + c02))
        (tolHalfWidth cs1 + tolHalfWidth cs2)
    · rw [maxThermal_eq_left (leOfLt hs), sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddRight (mulLtMulOfPosLeft hT h1) (Sth cs2 * dTmin)) (c01 + c02))
        (tolHalfWidth cs1 + tolHalfWidth cs2)
  · rw [maxThermal_eq_left (leOfLt h1), maxThermal_eq_right (leOfLt h2), ← rearrange_max]
    rcases leOrLt 0 (Sth (cs1 ++ cs2)) with hs | hs
    · rw [maxThermal_eq_right hs, sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddRight (mulLtMulOfNegLeft hT h1) (Sth cs2 * dTmax)) (c01 + c02))
        (tolHalfWidth cs1 + tolHalfWidth cs2)
    · rw [maxThermal_eq_left (leOfLt hs), sth_append, addMul]
      exact ltAddRight (ltAddLeft (ltAddLeft (mulLtMulOfPosLeft hT h2) (Sth cs1 * dTmin)) (c01 + c02))
        (tolHalfWidth cs1 + tolHalfWidth cs2)

def bracketAssembly : List Component := [⟨1, 8, 236, 1000⟩]
def ribAssembly : List Component := [⟨1, 4, 236, 800⟩]
def strutAssembly : List Component := [⟨-1, 15, 120, 1500⟩]

theorem serial_same_sign_witness :
    worstCaseMin (8000 + 5000) (bracketAssembly ++ ribAssembly) (-30) 70 =
      worstCaseMin 8000 bracketAssembly (-30) 70 + worstCaseMin 5000 ribAssembly (-30) 70 ∧
    worstCaseMax (8000 + 5000) (bracketAssembly ++ ribAssembly) (-30) 70 =
      worstCaseMax 8000 bracketAssembly (-30) 70 + worstCaseMax 5000 ribAssembly (-30) 70 :=
  ⟨rfl, rfl⟩

theorem serial_cancellation_witness :
    worstCaseMin 8000 bracketAssembly (-30) 70 + worstCaseMin 6000 strutAssembly (-30) 70 <
      worstCaseMin (8000 + 6000) (bracketAssembly ++ strutAssembly) (-30) 70 ∧
    worstCaseMin 8000 bracketAssembly (-30) 70 + worstCaseMin 6000 strutAssembly (-30) 70 < 0 ∧
    0 < worstCaseMin (8000 + 6000) (bracketAssembly ++ strutAssembly) (-30) 70 :=
  ⟨Int.NonNeg.mk 179999, Int.NonNeg.mk 171139, Int.NonNeg.mk 8859⟩

theorem cnc_pass_witness :
    effRadius 3000000 2000 3000 18 30 ≤ 3010000 ∧
    2 * effRadius 3000000 2000 3000 18 30 ≤ 6012000 :=
  ⟨Int.NonNeg.mk 4460, Int.NonNeg.mk 920⟩

theorem cnc_overcut_witness :
    3005000 < effRadius 3000000 2000 3000 18 120 ∧
    0 < effRadius 3000000 2000 3000 18 120 - 3005000 ∧
    effRadius 3000000 2000 3000 18 120 - 3005000 = 2160 :=
  ⟨Int.NonNeg.mk 2159, Int.NonNeg.mk 2159, rfl⟩

end Athermal
