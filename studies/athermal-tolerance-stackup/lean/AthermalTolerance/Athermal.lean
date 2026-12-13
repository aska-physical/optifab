/-
Family 2: exact athermalization hyperplane, 100% axiom-free over `IntCore`.
-/
import AthermalTolerance.Defs
import AthermalTolerance.Arith

namespace Athermal
open Int (ofNat negSucc)

theorem athermal_iff_endpoints (c0 dTmin dTmax : Int) (cs : List Component)
    (hT : dTmin < dTmax) :
    (∀ deltas, clearance c0 cs dTmin deltas = clearance c0 cs dTmax deltas) ↔
      Sth cs = 0 := by
  constructor
  · intro h
    have e := h (zeroDeltas cs)
    unfold clearance at e
    rw [devSum_zero, addZero, addZero] at e
    have e2 := addLeftCancel e
    have ez : Sth cs * (dTmax - dTmin) = 0 := by
      rw [mulSub, e2, subSelf]
    rcases mulEqZero ez with hz | hz
    · exact hz
    · have hpos : 0 < dTmax - dTmin := by
        have h1 := ltAddRight hT (-dTmin)
        rw [addNegCancel] at h1
        exact h1
      rw [hz] at hpos
      exact False.elim (notLtOfLe (leRefl 0) hpos)
  · intro h deltas
    unfold clearance
    rw [h, zeroMul, zeroMul]

theorem athermal_iff_all (c0 : Int) (cs : List Component) :
    (∀ dT1 dT2 deltas, clearance c0 cs dT1 deltas = clearance c0 cs dT2 deltas) ↔
      Sth cs = 0 := by
  constructor
  · intro h
    have e := h 0 1 (zeroDeltas cs)
    unfold clearance at e
    rw [devSum_zero, addZero, addZero, mulZero, mulOne] at e
    have e2 := addLeftCancel e
    exact e2.symm
  · intro h dT1 dT2 deltas
    unfold clearance
    rw [h, zeroMul, zeroMul]

theorem two_material_ratio {c1 c2 : Component} (h1 : c1.sign = 1) (h2 : c2.sign = -1) :
    Sth [c1, c2] = 0 ↔ c1.len * c1.alpha = c2.len * c2.alpha := by
  change c1.sign * c1.len * c1.alpha + (c2.sign * c2.len * c2.alpha + 0) = 0 ↔ _
  rw [addZero, h1, h2, oneMul, negMul, oneMul, negMul, ← subDef]
  constructor
  · intro h
    have h' := congrArg (· + c2.len * c2.alpha) h
    rw [subAddCancel, zeroAdd] at h'
    exact h'
  · intro h
    rw [h, subSelf]

theorem balance_law {cs : List Component} (hv : Valid cs) :
    Sth cs = 0 ↔ posThermalSum cs = negThermalSum cs := by
  rw [sth_eq_pos_sub_neg hv]
  constructor
  · intro h
    have h' := congrArg (· + negThermalSum cs) h
    rw [subAddCancel, zeroAdd] at h'
    exact h'
  · intro h
    rw [h, subSelf]

theorem thermal_width_collapse_min (c0 dTmin dTmax : Int) {cs : List Component} (h : Sth cs = 0) :
    worstCaseMin c0 cs dTmin dTmax = c0 - tolHalfWidth cs := by
  unfold worstCaseMin minThermal
  rw [h]
  change c0 + 0 * dTmin - tolHalfWidth cs = c0 - tolHalfWidth cs
  rw [zeroMul, addZero]

theorem thermal_width_collapse_max (c0 dTmin dTmax : Int) {cs : List Component} (h : Sth cs = 0) :
    worstCaseMax c0 cs dTmin dTmax = c0 + tolHalfWidth cs := by
  unfold worstCaseMax maxThermal
  rw [h]
  change c0 + 0 * dTmax + tolHalfWidth cs = c0 + tolHalfWidth cs
  rw [zeroMul, addZero]

theorem unbounded_drift (c0 : Int) {cs : List Component} (h : Sth cs ≠ 0) (M : Int) :
    ∃ dT, clearance c0 cs dT (zeroDeltas cs) < -M := by
  let B : Int := absI M + absI c0 + 1
  have hM0 : 0 ≤ absI M := absI_nonneg M
  have hc0 : 0 ≤ absI c0 := absI_nonneg c0
  have h1 : (0 : Int) ≤ 1 := Int.NonNeg.mk 1
  have hB0 : 0 ≤ B := leAdd (leAdd hM0 hc0) h1
  have hcB : c0 - B < -M := by
    have hle1 : c0 ≤ absI c0 := absI_ge_self c0
    have hle2 : M ≤ absI M := absI_ge_self M
    have hsum : c0 + M ≤ absI M + absI c0 := by
      rw [addComm (absI M) (absI c0)]
      exact leAdd hle1 hle2
    have hlt : c0 + M < B := ltOfLeOfLt hsum (leRefl (absI M + absI c0 + 1))
    have h2 := ltAddRight hlt (-B)
    rw [addNegCancel] at h2
    have h3 := ltAddRight h2 (-M)
    rw [zeroAdd, addAssoc c0 M (-B), addAssoc c0 (M + -B) (-M),
      addRightComm M (-B) (-M), addNegCancel, zeroAdd, ← subDef] at h3
    exact h3
  cases hS : Sth cs with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h hS)
    | succ n =>
      refine ⟨-B, ?_⟩
      unfold clearance
      rw [devSum_zero, addZero, hS, mulNeg]
      have h1 : (1 : Int) ≤ ofNat (n + 1) := zeroLtOfNatSucc n
      have hmul : B ≤ ofNat (n + 1) * B := by
        have := mulLeMulOfNonnegRight h1 hB0
        rw [oneMul] at this
        exact this
      have hneg : -(ofNat (n + 1) * B) ≤ -B := negLeNeg hmul
      have hadd : c0 + -(ofNat (n + 1) * B) ≤ c0 - B := leAddLeft hneg c0
      exact ltOfLeOfLt hadd hcB
  | negSucc n =>
    refine ⟨B, ?_⟩
    unfold clearance
    rw [devSum_zero, addZero, hS]
    have h1 : negSucc n ≤ -1 := by
      have hneg := negLeNeg (zeroLtOfNatSucc n : (1 : Int) ≤ ofNat (n + 1))
      exact hneg
    have hmul : negSucc n * B ≤ -B := by
      have := mulLeMulOfNonnegRight h1 hB0
      rw [negMul, oneMul] at this
      exact this
    have hadd : c0 + negSucc n * B ≤ c0 - B := leAddLeft hmul c0
    exact ltOfLeOfLt hadd hcB

/-- Three-material optical bench cavity:
10 cm Al 6061-T6 (23.6 ppm/K), opposed by 50 cm Invar-36 (1.2 ppm/K)
and 20 cm Ti-6Al-4V (8.8 ppm/K). Exact net sensitivity S_th = 0 nm/K. -/
def opticalBenchAssembly : List Component :=
  [⟨1, 10, 236, 1200⟩, ⟨-1, 50, 12, 1500⟩, ⟨-1, 20, 88, 1300⟩]

theorem optical_bench_athermal_witness :
    Valid opticalBenchAssembly ∧
    Sth opticalBenchAssembly = 0 ∧
    posThermalSum opticalBenchAssembly = negThermalSum opticalBenchAssembly ∧
    worstCaseMin 10000 opticalBenchAssembly (-60) 65 = 6000 ∧
    worstCaseMax 10000 opticalBenchAssembly (-60) 65 = 14000 :=
  ⟨⟨⟨Or.inl rfl, Int.NonNeg.mk 1200⟩,
    ⟨⟨Or.inr rfl, Int.NonNeg.mk 1500⟩,
     ⟨⟨Or.inr rfl, Int.NonNeg.mk 1300⟩, trivial⟩⟩⟩,
   rfl, rfl, rfl, rfl⟩

end Athermal
