/-
Family 5: exact fixed-point sensitivity scaling, strict sign invariance,
and the IEEE-754 binary64 sign-flip boundary in exact integer arithmetic,
100% axiom-free over `IntCore`.
-/
import AthermalTolerance.Defs
import AthermalTolerance.Arith

namespace Athermal
open Int (ofNat negSucc)

def scaleComponent (K : Int) (c : Component) : Component :=
  { c with alpha := K * c.alpha, halfTol := K * c.halfTol }

def scaleAssembly (K : Int) : List Component → List Component
  | [] => []
  | c :: cs => scaleComponent K c :: scaleAssembly K cs

def scaleDeltas (K : Int) : List Int → List Int
  | [] => []
  | d :: ds => (K * d) :: scaleDeltas K ds

theorem sth_scale (K : Int) (cs : List Component) :
    Sth (scaleAssembly K cs) = K * Sth cs := by
  induction cs with
  | nil => exact (mulZero K).symm
  | cons c cs ih =>
    change c.sign * c.len * (K * c.alpha) + Sth (scaleAssembly K cs) =
      K * (c.sign * c.len * c.alpha + Sth cs)
    rw [ih, mulAdd]
    have h1 : c.sign * c.len * (K * c.alpha) = K * (c.sign * c.len * c.alpha) := by
      rw [← mulAssoc, mulComm (c.sign * c.len) K, mulAssoc]
    rw [h1]

theorem tolHalfWidth_scale (K : Int) (cs : List Component) :
    tolHalfWidth (scaleAssembly K cs) = K * tolHalfWidth cs := by
  induction cs with
  | nil => exact (mulZero K).symm
  | cons c cs ih =>
    change K * c.halfTol + tolHalfWidth (scaleAssembly K cs) =
      K * (c.halfTol + tolHalfWidth cs)
    rw [ih, mulAdd]

theorem devSum_scale (K : Int) (cs : List Component) (ds : List Int) :
    devSum (scaleAssembly K cs) (scaleDeltas K ds) = K * devSum cs ds := by
  induction cs generalizing ds with
  | nil =>
    cases ds <;> exact (mulZero K).symm
  | cons c cs ih =>
    cases ds with
    | nil => exact (mulZero K).symm
    | cons d ds =>
      change c.sign * (K * d) + devSum (scaleAssembly K cs) (scaleDeltas K ds) =
        K * (c.sign * d + devSum cs ds)
      rw [ih ds, mulAdd]
      have h1 : c.sign * (K * d) = K * (c.sign * d) := by
        rw [← mulAssoc, mulComm c.sign K, mulAssoc]
      rw [h1]

theorem clearance_scale (K c0 dT : Int) (cs : List Component) (ds : List Int) :
    clearance (K * c0) (scaleAssembly K cs) dT (scaleDeltas K ds) =
      K * clearance c0 cs dT ds := by
  unfold clearance
  rw [sth_scale, devSum_scale, mulAdd, mulAdd, mulAssoc]

theorem valid_scale {K : Int} {cs : List Component} (hv : Valid cs) (hK : 0 < K) :
    Valid (scaleAssembly K cs) := by
  induction cs with
  | nil => exact trivial
  | cons c cs ih =>
    exact ⟨⟨hv.1.1, mulNonneg (leOfLt hK) hv.1.2⟩, ih hv.2⟩

theorem withinTol_scale {K : Int} {cs : List Component} {ds : List Int}
    (hw : WithinTol cs ds) (hK : 0 < K) :
    WithinTol (scaleAssembly K cs) (scaleDeltas K ds) := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact trivial
    | cons _ _ => exact False.elim hw
  | cons c cs ih =>
    cases ds with
    | nil => exact False.elim hw
    | cons d ds =>
      refine ⟨?_, mulLeMulOfNonnegLeft hw.2.1 (leOfLt hK), ih hw.2.2⟩
      have h1 := mulLeMulOfNonnegLeft hw.1 (leOfLt hK)
      rw [mulNeg] at h1
      exact h1

theorem worstCaseMin_scale {K c0 dTmin dTmax : Int} {cs : List Component} (hK : 0 < K) :
    worstCaseMin (K * c0) (scaleAssembly K cs) dTmin dTmax =
      K * worstCaseMin c0 cs dTmin dTmax := by
  unfold worstCaseMin minThermal
  rw [sth_scale, tolHalfWidth_scale]
  cases hS : Sth cs with
  | ofNat n =>
    have hKS : 0 ≤ K * ofNat n := mulNonneg (leOfLt hK) (zeroLeOfOfNat n)
    cases hM : K * ofNat n with
    | ofNat m =>
      change (K * c0 + ofNat m * dTmin) - K * tolHalfWidth cs =
        K * (c0 + ofNat n * dTmin - tolHalfWidth cs)
      rw [← hM, mulSub, mulAdd, mulAssoc]
    | negSucc m =>
      rw [hM] at hKS
      exact False.elim (notLeOfLt (negSuccLtZero m) hKS)
  | negSucc n =>
    have hKS : K * negSucc n < 0 := mulNegOfPosOfNeg hK (negSuccLtZero n)
    cases hM : K * negSucc n with
    | ofNat m =>
      rw [hM] at hKS
      exact False.elim (notLeOfLt hKS (zeroLeOfOfNat m))
    | negSucc m =>
      change (K * c0 + negSucc m * dTmax) - K * tolHalfWidth cs =
        K * (c0 + negSucc n * dTmax - tolHalfWidth cs)
      rw [← hM, mulSub, mulAdd, mulAssoc]

theorem worstCaseMax_scale {K c0 dTmin dTmax : Int} {cs : List Component} (hK : 0 < K) :
    worstCaseMax (K * c0) (scaleAssembly K cs) dTmin dTmax =
      K * worstCaseMax c0 cs dTmin dTmax := by
  unfold worstCaseMax maxThermal
  rw [sth_scale, tolHalfWidth_scale]
  cases hS : Sth cs with
  | ofNat n =>
    have hKS : 0 ≤ K * ofNat n := mulNonneg (leOfLt hK) (zeroLeOfOfNat n)
    cases hM : K * ofNat n with
    | ofNat m =>
      change (K * c0 + ofNat m * dTmax) + K * tolHalfWidth cs =
        K * (c0 + ofNat n * dTmax + tolHalfWidth cs)
      rw [← hM, mulAdd, mulAdd, mulAssoc]
    | negSucc m =>
      rw [hM] at hKS
      exact False.elim (notLeOfLt (negSuccLtZero m) hKS)
  | negSucc n =>
    have hKS : K * negSucc n < 0 := mulNegOfPosOfNeg hK (negSuccLtZero n)
    cases hM : K * negSucc n with
    | ofNat m =>
      rw [hM] at hKS
      exact False.elim (notLeOfLt hKS (zeroLeOfOfNat m))
    | negSucc m =>
      change (K * c0 + negSucc m * dTmin) + K * tolHalfWidth cs =
        K * (c0 + negSucc n * dTmin + tolHalfWidth cs)
      rw [← hM, mulAdd, mulAdd, mulAssoc]

theorem clearance_pos_iff {K c0 dT : Int} {cs : List Component} {ds : List Int} (hK : 0 < K) :
    0 < clearance c0 cs dT ds ↔
      0 < clearance (K * c0) (scaleAssembly K cs) dT (scaleDeltas K ds) := by
  rw [clearance_scale]
  exact (pos_mul_iff hK).symm

theorem clearance_nonneg_iff {K c0 dT : Int} {cs : List Component} {ds : List Int} (hK : 0 < K) :
    0 ≤ clearance c0 cs dT ds ↔
      0 ≤ clearance (K * c0) (scaleAssembly K cs) dT (scaleDeltas K ds) := by
  rw [clearance_scale]
  exact (nonneg_mul_iff hK).symm

theorem clearance_neg_iff {K c0 dT : Int} {cs : List Component} {ds : List Int} (hK : 0 < K) :
    clearance c0 cs dT ds < 0 ↔
      clearance (K * c0) (scaleAssembly K cs) dT (scaleDeltas K ds) < 0 := by
  rw [clearance_scale]
  exact (neg_mul_iff hK).symm

theorem sth_zero_iff {K : Int} {cs : List Component} (hK : 0 < K) :
    Sth cs = 0 ↔ Sth (scaleAssembly K cs) = 0 := by
  rw [sth_scale]
  constructor
  · intro h
    rw [h, mulZero]
  · intro h
    rcases mulEqZero h with hk | hs
    · rw [hk] at hK
      exact False.elim (notLtOfLe (leRefl 0) hK)
    · exact hs

/-- Exact rational value 1/10 + 2/10 - 3/10 - 1/2^55 = -1/2^55 < 0,
cross-multiplied over the common denominator 10 * 2^55. -/
theorem exact_float_boundary_negative : (1 + 2 - 3) * pow2 55 - 10 < 0 :=
  Int.NonNeg.mk 9

/-- Exact IEEE-754 binary64 dyadic significands at denominator 2^55:
  fl(0.1) = 3602879701896397 / 2^55
  fl(0.2) = 7205759403792794 / 2^55
  fl(fl(0.1) + fl(0.2)) = 10808639105689192 / 2^55 (round-to-nearest-even)
  fl(0.3) = 10808639105689190 / 2^55
  fl(2^-55) = 1 / 2^55
Therefore the rounded binary64 expression (fl(0.1) + fl(0.2)) - fl(0.3) - 2^-55
equals +1 / 2^55 > 0, flipping sign relative to the exact rational -1 / 2^55 < 0. -/
theorem binary64_sign_flip_exact :
    let fl01 : Int := 3602879701896397
    let fl02 : Int := 2 * 3602879701896397
    let fl01_plus_02 : Int := 2 * 5404319552844596
    let fl03 : Int := 2 * 5404319552844595
    fl01 + fl02 + 1 = fl01_plus_02 ∧
    fl01_plus_02 - fl03 - 1 = 1 ∧
    0 < fl01_plus_02 - fl03 - 1 :=
  ⟨rfl, rfl, Int.NonNeg.mk 0⟩

end Athermal
