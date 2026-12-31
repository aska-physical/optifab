/-
Family 3: exact Cauchy-Schwarz tightness, RSS under-certification, and
correlated-thermal failure of the root-sum-square bound, 100% axiom-free.
-/
import AthermalTolerance.Defs
import AthermalTolerance.Arith

namespace Athermal

def NonnegList : List Int → Prop
  | [] => True
  | t :: ts => 0 ≤ t ∧ NonnegList ts

def l1Norm : List Int → Int
  | [] => 0
  | t :: ts => t + l1Norm ts

def l2NormSq : List Int → Int
  | [] => 0
  | t :: ts => t * t + l2NormSq ts

def tolList : List Component → List Int
  | [] => []
  | c :: cs => c.halfTol :: tolList cs

def thermalShifts (dT : Int) : List Component → List Int
  | [] => []
  | c :: cs => (c.sign * c.len * c.alpha * dT) :: thermalShifts dT cs

def rssMarginSq (cs : List Component) (dT : Int) : Int :=
  l2NormSq (tolList cs) + l2NormSq (thermalShifts dT cs)

def worstCaseLoss (cs : List Component) (dT : Int) : Int :=
  tolHalfWidth cs - Sth cs * dT

def repInt : Nat → Int → List Int
  | 0, _ => []
  | n + 1, t => t :: repInt n t

theorem l1Norm_nonneg {ts : List Int} (h : NonnegList ts) : 0 ≤ l1Norm ts := by
  induction ts with
  | nil => exact leRefl 0
  | cons t ts ih => exact leAdd h.1 (ih h.2)

theorem l2NormSq_le_l1Norm_sq {ts : List Int} (h : NonnegList ts) :
    l2NormSq ts ≤ l1Norm ts * l1Norm ts := by
  induction ts with
  | nil => exact leRefl 0
  | cons t ts ih =>
    change t * t + l2NormSq ts ≤ (t + l1Norm ts) * (t + l1Norm ts)
    rw [sq_add]
    have hts : 0 ≤ t * l1Norm ts := mulNonneg h.1 (l1Norm_nonneg h.2)
    have h2 : 0 ≤ t * l1Norm ts + t * l1Norm ts := leAdd hts hts
    have h1 : t * t ≤ t * t + (t * l1Norm ts + t * l1Norm ts) := by
      have := leAddLeft h2 (t * t)
      rw [addZero] at this
      exact this
    exact leAdd h1 (ih h.2)

theorem cauchy_schwarz_aux (ts : List Int) :
    l1Norm ts * l1Norm ts ≤ (ts.length : Int) * l2NormSq ts ∧
    ∀ x : Int, x * l1Norm ts + x * l1Norm ts ≤ (ts.length : Int) * (x * x) + l2NormSq ts := by
  induction ts with
  | nil =>
    constructor
    · exact leRefl 0
    · intro x
      change x * 0 + x * 0 ≤ 0 * (x * x) + 0
      rw [mulZero, zeroAdd, zeroMul, zeroAdd]
      exact leRefl 0
  | cons t ts ih =>
    have ⟨ih1, ih2⟩ := ih
    have hlen : ((t :: ts).length : Int) = (ts.length : Int) + 1 := rfl
    constructor
    · change (t + l1Norm ts) * (t + l1Norm ts) ≤ ((t :: ts).length : Int) * (t * t + l2NormSq ts)
      rw [sq_add, hlen, addMul, mulAdd, oneMul]
      have h2 := ih2 t
      have hmid : t * t + (t * l1Norm ts + t * l1Norm ts) + l1Norm ts * l1Norm ts ≤
          t * t + ((ts.length : Int) * (t * t) + l2NormSq ts) +
            (ts.length : Int) * l2NormSq ts :=
        leAdd (leAddLeft h2 (t * t)) ih1
      have hr : t * t + ((ts.length : Int) * (t * t) + l2NormSq ts) +
            (ts.length : Int) * l2NormSq ts =
          (ts.length : Int) * (t * t) + (ts.length : Int) * l2NormSq ts +
            (t * t + l2NormSq ts) := by
        rw [addLeftComm (t * t) ((ts.length : Int) * (t * t)) (l2NormSq ts),
          addRightComm ((ts.length : Int) * (t * t)) (t * t + l2NormSq ts)
            ((ts.length : Int) * l2NormSq ts)]
      rw [hr] at hmid
      exact hmid
    · intro x
      change x * (t + l1Norm ts) + x * (t + l1Norm ts) ≤
        ((t :: ts).length : Int) * (x * x) + (t * t + l2NormSq ts)
      rw [mulAdd, hlen, addMul, oneMul]
      have hsq := two_mul_le_add_sq x t
      have h2 := ih2 x
      have hl : (x * t + x * l1Norm ts) + (x * t + x * l1Norm ts) =
          (x * t + x * t) + (x * l1Norm ts + x * l1Norm ts) := by
        rw [addAssoc (x * t), addLeftComm (x * l1Norm ts) (x * t), ← addAssoc (x * t)]
      have hr : (x * x + t * t) + ((ts.length : Int) * (x * x) + l2NormSq ts) =
          ((ts.length : Int) * (x * x) + x * x) + (t * t + l2NormSq ts) := by
        rw [addComm (x * x + t * t), addAssoc ((ts.length : Int) * (x * x)),
          addLeftComm (l2NormSq ts) (x * x), ← addAssoc ((ts.length : Int) * (x * x)),
          addComm (l2NormSq ts) (t * t)]
      rw [hl, ← hr]
      exact leAdd hsq h2

theorem cauchy_schwarz (ts : List Int) :
    l1Norm ts * l1Norm ts ≤ (ts.length : Int) * l2NormSq ts :=
  (cauchy_schwarz_aux ts).1

theorem l1Norm_repInt (n : Nat) (t : Int) : l1Norm (repInt n t) = (n : Int) * t := by
  induction n with
  | zero => exact (zeroMul t).symm
  | succ n ih =>
    change t + l1Norm (repInt n t) = ((n + 1 : Nat) : Int) * t
    rw [ih, natCastSucc, addMul, oneMul, addComm]

theorem l2NormSq_repInt (n : Nat) (t : Int) : l2NormSq (repInt n t) = (n : Int) * (t * t) := by
  induction n with
  | zero => exact (zeroMul (t * t)).symm
  | succ n ih =>
    change t * t + l2NormSq (repInt n t) = ((n + 1 : Nat) : Int) * (t * t)
    rw [ih, natCastSucc, addMul, oneMul, addComm]

theorem uniform_tightness (n : Nat) (t : Int) :
    l1Norm (repInt n t) * l1Norm (repInt n t) = (n : Int) * l2NormSq (repInt n t) := by
  rw [l1Norm_repInt, l2NormSq_repInt, mulAssoc, mulLeftComm t (n : Int) t, ← mulAssoc]

theorem uniform_strict {n : Nat} {t : Int} (hn : 2 ≤ n) (ht : 0 < t) :
    l2NormSq (repInt n t) < l1Norm (repInt n t) * l1Norm (repInt n t) := by
  rw [l1Norm_repInt, l2NormSq_repInt]
  have htt : 0 < t * t := mulPos ht ht
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hn)
  | succ m =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hn))
    | succ k =>
      have hpos : (0 : Int) < ((k + 2 : Nat) : Int) := zeroLtOfNatSucc (k + 1)
      have h1 : (1 : Int) < ((k + 2 : Nat) : Int) := by
        have hk := ltAddRight (zeroLtOfNatSucc k) 1
        rw [zeroAdd] at hk
        exact hk
      have hnn : ((k + 2 : Nat) : Int) < ((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int) := by
        have := mulLtMulOfPosLeft h1 hpos
        rw [mulOne] at this
        exact this
      have hm := mulLtMulOfPosRight hnn htt
      have e : ((k + 2 : Nat) : Int) * t * (((k + 2 : Nat) : Int) * t) =
          (((k + 2 : Nat) : Int) * ((k + 2 : Nat) : Int)) * (t * t) := by
        rw [mulAssoc, mulLeftComm t ((k + 2 : Nat) : Int) t, ← mulAssoc]
      rw [e]
      exact hm

theorem correlated_thermal_ge {us : List Int} (h : NonnegList us) :
    l2NormSq us ≤ l1Norm us * l1Norm us :=
  l2NormSq_le_l1Norm_sq h

theorem correlated_thermal_strict {a b : Int} {rest : List Int}
    (ha : 0 < a) (hb : 0 < b) (hr : NonnegList rest) :
    l2NormSq (a :: b :: rest) < l1Norm (a :: b :: rest) * l1Norm (a :: b :: rest) := by
  change a * a + (b * b + l2NormSq rest) < (a + (b + l1Norm rest)) * (a + (b + l1Norm rest))
  rw [← addAssoc a b (l1Norm rest), sq_add (a + b) (l1Norm rest), sq_add a b]
  have hab : 0 < a * b := mulPos ha hb
  have h2ab : 0 < a * b + a * b := ltAdd hab hab
  have hr0 : 0 ≤ l1Norm rest := l1Norm_nonneg hr
  have hqr : l2NormSq rest ≤ l1Norm rest * l1Norm rest := l2NormSq_le_l1Norm_sq hr
  have hab0 : 0 ≤ a + b := leAdd (leOfLt ha) (leOfLt hb)
  have hcross : 0 ≤ (a + b) * l1Norm rest + (a + b) * l1Norm rest :=
    leAdd (mulNonneg hab0 hr0) (mulNonneg hab0 hr0)
  have hlt1 : a * a + b * b < a * a + (a * b + a * b) + b * b := by
    have h0 := ltAddLeft h2ab (a * a)
    rw [addZero] at h0
    exact ltAddRight h0 (b * b)
  have hlt2 : a * a + b * b <
      (a * a + (a * b + a * b) + b * b) + ((a + b) * l1Norm rest + (a + b) * l1Norm rest) := by
    have h0 := leAddLeft hcross (a * a + (a * b + a * b) + b * b)
    rw [addZero] at h0
    exact ltOfLtOfLe hlt1 h0
  rw [← addAssoc (a * a) (b * b)]
  exact ltOfLtOfLe (ltAddRight hlt2 (l2NormSq rest))
    (leAddLeft hqr _)

theorem thermalShifts_l1 (cs : List Component) (dT : Int) :
    l1Norm (thermalShifts dT cs) = Sth cs * dT := by
  induction cs with
  | nil => exact (zeroMul dT).symm
  | cons c cs ih =>
    change c.sign * c.len * c.alpha * dT + l1Norm (thermalShifts dT cs) =
      (c.sign * c.len * c.alpha + Sth cs) * dT
    rw [ih, addMul]

theorem clearance_minCorner_eq_loss (c0 dT : Int) {cs : List Component} (hv : Valid cs) :
    clearance c0 cs dT (minCornerDeltas cs) = c0 - worstCaseLoss cs dT := by
  rw [clearance_minCorner c0 dT hv]
  unfold worstCaseLoss
  rw [subDef, subDef, subDef, negAdd, negNeg, addAssoc, addComm (-(tolHalfWidth cs))]

theorem rss_under_certification {c0 dT : Int} {cs : List Component}
    (hv : Valid cs) (hc0 : 0 < c0)
    (hrss : rssMarginSq cs dT < c0 * c0) (hloss : c0 < worstCaseLoss cs dT) :
    0 < c0 ∧ rssMarginSq cs dT < c0 * c0 ∧ clearance c0 cs dT (minCornerDeltas cs) < 0 := by
  refine ⟨hc0, hrss, ?_⟩
  rw [clearance_minCorner_eq_loss c0 dT hv]
  have h1 := ltAddRight hloss (-worstCaseLoss cs dT)
  rw [addNegCancel] at h1
  exact h1

/-- Five-component CNC spindle bearing stackup (steel / aluminum / brass).
Lengths in cm, CTEs in 0.1 ppm/K, tolerances and clearance in nm.
With c0 = 62000 nm at dT = +40 K, BOTH fully uncorrelated RSS AND hybrid
(exact correlated thermal + geometric RSS) certify positive clearance,
while the true worst-case corner strictly binds at -2260 nm. -/
def spindleAssembly : List Component :=
  [⟨-1, 5, 120, 1500⟩, ⟨-1, 3, 236, 2000⟩, ⟨-1, 2, 190, 1000⟩,
   ⟨1, 4, 120, 1200⟩, ⟨-1, 1, 236, 800⟩]

theorem spindle_rss_failure_witness :
    Valid spindleAssembly ∧ 0 < (62000 : Int) ∧
    rssMarginSq spindleAssembly 40 < 62000 * 62000 ∧
    0 < 62000 + Sth spindleAssembly * 40 ∧
    l2NormSq (tolList spindleAssembly) <
      (62000 + Sth spindleAssembly * 40) * (62000 + Sth spindleAssembly * 40) ∧
    WithinTol spindleAssembly [1500, 2000, 1000, -1200, 800] ∧
    clearance 62000 spindleAssembly 40 [1500, 2000, 1000, -1200, 800] = -2260 ∧
    clearance 62000 spindleAssembly 40 [1500, 2000, 1000, -1200, 800] < 0 :=
  ⟨⟨⟨Or.inr rfl, Int.NonNeg.mk 1500⟩,
    ⟨⟨Or.inr rfl, Int.NonNeg.mk 2000⟩,
     ⟨⟨Or.inr rfl, Int.NonNeg.mk 1000⟩,
      ⟨⟨Or.inl rfl, Int.NonNeg.mk 1200⟩,
       ⟨⟨Or.inr rfl, Int.NonNeg.mk 800⟩, trivial⟩⟩⟩⟩⟩,
   Int.NonNeg.mk 61999,
   Int.NonNeg.mk 1767853999,
   Int.NonNeg.mk 4239,
   Int.NonNeg.mk 8647599,
   ⟨Int.NonNeg.mk 3000, Int.NonNeg.mk 0,
    ⟨Int.NonNeg.mk 4000, Int.NonNeg.mk 0,
     ⟨Int.NonNeg.mk 2000, Int.NonNeg.mk 0,
      ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 2400,
       ⟨Int.NonNeg.mk 1600, Int.NonNeg.mk 0, trivial⟩⟩⟩⟩⟩,
   rfl,
   Int.NonNeg.mk 2259⟩

end Athermal
