/-
Axiom-free exact arithmetic helpers: squares, absolute value, sign laws,
rational cross-multiplication order, and powers of two.
-/
import AthermalTolerance.IntCore

namespace Athermal
open Int (ofNat negSucc)

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases leOrLt 0 a with ha | ha
  · exact mulNonneg ha ha
  · exact mulNonnegOfNonposOfNonpos (leOfLt ha) (leOfLt ha)

theorem sq_add (a b : Int) : (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
  rw [addMul, mulAdd, mulAdd, mulComm b a, addAssoc (a * a), ← addAssoc (a * b), ← addAssoc (a * a)]

theorem sq_sub (a b : Int) : (a - b) * (a - b) = a * a - (a * b + a * b) + b * b := by
  rw [subDef, sq_add a (-b), mulNeg, negMul, mulNeg, negNeg, ← negAdd, ← subDef]

theorem two_mul_le_add_sq (a b : Int) : a * b + a * b ≤ a * a + b * b := by
  have h0 : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  rw [sq_sub] at h0
  have h1 := leAddRight h0 (a * b + a * b)
  rw [zeroAdd, subDef, addRightComm (a * a) (-(a * b + a * b)) (b * b),
    addAssoc (a * a + b * b), negAddCancel, addZero] at h1
  exact h1

theorem mul_neg_iff (a b : Int) : a * b < 0 ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
  constructor
  · intro h
    cases a with
    | ofNat m =>
      cases m with
      | zero =>
        change 0 * b < 0 at h
        rw [zeroMul] at h
        exact False.elim (notLtOfLe (leRefl 0) h)
      | succ m =>
        have ha : 0 < ofNat (m + 1) := zeroLtOfNatSucc m
        cases b with
        | ofNat n =>
          exact False.elim (notLeOfLt h (mulNonneg (zeroLeOfOfNat (m + 1)) (zeroLeOfOfNat n)))
        | negSucc n =>
          exact Or.inl ⟨ha, negSuccLtZero n⟩
    | negSucc m =>
      have ha : negSucc m < 0 := negSuccLtZero m
      cases b with
      | ofNat n =>
        cases n with
        | zero =>
          change negSucc m * 0 < 0 at h
          rw [mulZero] at h
          exact False.elim (notLtOfLe (leRefl 0) h)
        | succ n =>
          exact Or.inr ⟨ha, zeroLtOfNatSucc n⟩
      | negSucc n =>
        exact False.elim (notLeOfLt h
          (mulNonnegOfNonposOfNonpos (leOfLt ha) (leOfLt (negSuccLtZero n))))
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mulNegOfPosOfNeg ha hb
    · rw [mulComm]
      exact mulNegOfPosOfNeg hb ha

def absI : Int → Int
  | ofNat n => ofNat n
  | negSucc n => -(negSucc n)

theorem absI_nonneg (a : Int) : 0 ≤ absI a := by
  cases a with
  | ofNat n => exact zeroLeOfOfNat n
  | negSucc n => exact zeroLeOfOfNat (n + 1)

theorem absI_ge_self (a : Int) : a ≤ absI a := by
  cases a with
  | ofNat n => exact leRefl (ofNat n)
  | negSucc n => exact leTrans (leOfLt (negSuccLtZero n)) (zeroLeOfOfNat (n + 1))

theorem absI_of_nonneg {a : Int} (h : 0 ≤ a) : absI a = a := by
  cases a with
  | ofNat _ => rfl
  | negSucc n => exact False.elim (notLeOfLt (negSuccLtZero n) h)

theorem absI_of_neg {a : Int} (h : a < 0) : absI a = -a := by
  cases a with
  | ofNat n => exact False.elim (notLeOfLt h (zeroLeOfOfNat n))
  | negSucc _ => rfl

theorem pos_mul_iff {K a : Int} (hK : 0 < K) : 0 < K * a ↔ 0 < a := by
  constructor
  · intro h
    rcases leOrLt a 0 with ha | ha
    · exact False.elim (notLeOfLt h (mulNonposOfNonnegOfNonpos (leOfLt hK) ha))
    · exact ha
  · intro h
    exact mulPos hK h

theorem nonneg_mul_iff {K a : Int} (hK : 0 < K) : 0 ≤ K * a ↔ 0 ≤ a := by
  constructor
  · intro h
    rcases leOrLt 0 a with ha | ha
    · exact ha
    · exact False.elim (notLeOfLt (mulNegOfPosOfNeg hK ha) h)
  · intro h
    exact mulNonneg (leOfLt hK) h

theorem neg_mul_iff {K a : Int} (hK : 0 < K) : K * a < 0 ↔ a < 0 := by
  constructor
  · intro h
    rcases leOrLt 0 a with ha | ha
    · exact False.elim (notLeOfLt h (mulNonneg (leOfLt hK) ha))
    · exact ha
  · intro h
    exact mulNegOfPosOfNeg hK h

theorem rat_order_scale_iff {a b d1 d2 k : Int} (hk : 0 < k) :
    a * d2 ≤ b * d1 ↔ (a * k) * d2 ≤ (b * k) * d1 := by
  have e1 : (a * k) * d2 = (a * d2) * k := by
    rw [mulAssoc, mulComm k d2, ← mulAssoc]
  have e2 : (b * k) * d1 = (b * d1) * k := by
    rw [mulAssoc, mulComm k d1, ← mulAssoc]
  rw [e1, e2]
  constructor
  · intro h
    exact mulLeMulOfNonnegRight h (leOfLt hk)
  · intro h
    exact leOfMulLeMulRight h hk

theorem rat_order_trans {a b c d1 d2 d3 : Int} (h1 : a * d2 ≤ b * d1) (h2 : b * d3 ≤ c * d2)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) : a * d3 ≤ c * d1 := by
  have m1 := mulLeMulOfNonnegRight h1 (leOfLt hd3)
  have m2 := mulLeMulOfNonnegRight h2 (leOfLt hd1)
  have e1 : (a * d2) * d3 = (a * d3) * d2 := by
    rw [mulAssoc, mulComm d2 d3, ← mulAssoc]
  have e2 : (b * d1) * d3 = (b * d3) * d1 := by
    rw [mulAssoc, mulComm d1 d3, ← mulAssoc]
  have e3 : (c * d2) * d1 = (c * d1) * d2 := by
    rw [mulAssoc, mulComm d2 d1, ← mulAssoc]
  rw [e1, e2] at m1
  rw [e3] at m2
  exact leOfMulLeMulRight (leTrans m1 m2) hd2

def pow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => exact Int.NonNeg.mk 0
  | succ n ih => exact mulPos (Int.NonNeg.mk 1) ih

end Athermal
