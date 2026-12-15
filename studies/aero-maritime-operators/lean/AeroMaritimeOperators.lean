/-
SPDX-License-Identifier: Apache-2.0
Exact aerodynamic and maritime operators and counterexamples over integers.
-/

namespace AeroMaritimeOperators

/-! ## Section 0: Axiom-Free Pure-Init Arithmetic Core (`Nat`, `Int`, Reflective `ZExpr`) -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_zero_sub_af (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.pred ih

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_add_right_cancel_af {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_add_left_cancel_af h

theorem nat_le_of_add_le_add_left_af {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right_af {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_le_of_add_le_add_left_af h

theorem nat_le_add_both_af {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_lt_add_both_af {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have hs : (a + 1) + c ≤ b + c := Nat.add_le_add_right h1 c
  rw [Nat.add_assoc a 1 c, Nat.add_comm 1 c, ← Nat.add_assoc a c 1] at hs
  exact Nat.le_trans hs (Nat.add_le_add_left h2 b)

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_le_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_sub_add_cancel_af {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  rw [Nat.add_comm (a - b) b]
  exact nat_add_sub_of_le_af h

theorem nat_mul_le_mul_left_af (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero =>
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
  | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact nat_le_add_both_af ih h

theorem nat_mul_le_mul_right_af (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact nat_mul_le_mul_left_af k h

theorem nat_mul_lt_mul_left_af {k a b : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ k =>
      have h1 : (k + 1) * (a + 1) ≤ (k + 1) * b := nat_mul_le_mul_left_af (k + 1) h
      rw [Nat.mul_succ] at h1
      have h2 : (k + 1) * a + 1 ≤ (k + 1) * a + (k + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) ((k + 1) * a)
      exact Nat.le_trans h2 h1

theorem nat_mul_lt_mul_right_af {k a b : Nat} (hk : 0 < k) (h : a < b) : a * k < b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact nat_mul_lt_mul_left_af hk h

theorem nat_pos_mul_pos_af {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_left_af ha hb
  rw [Nat.mul_zero] at h
  exact h

theorem nat_mul_left_cancel_af {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  cases nat_lt_or_ge_af a b with
  | inl hab =>
      have hlt := nat_mul_lt_mul_left_af hk hab
      rw [h] at hlt
      exact False.elim (Nat.lt_irrefl (k * b) hlt)
  | inr hba =>
      cases nat_lt_or_ge_af b a with
      | inl hlt0 =>
          have hlt := nat_mul_lt_mul_left_af hk hlt0
          rw [h] at hlt
          exact False.elim (Nat.lt_irrefl (k * b) hlt)
      | inr hab => exact Nat.le_antisymm hab hba

theorem nat_mul_right_cancel_af {k a b : Nat} (hk : 0 < k) (h : a * k = b * k) : a = b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k] at h
  exact nat_mul_left_cancel_af hk h

theorem nat_sub_eq_zero_of_le_af {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact nat_zero_sub_af b
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_pos_of_lt_af {a b : Nat} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero (a + 1) h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_succ_pred_af {a b : Nat} (h : a < b) : (b - a - 1) + 1 = b - a :=
  nat_sub_add_cancel_af (nat_sub_pos_of_lt_af h)

theorem subNatNat_of_le_af {p n : Nat} (h : n ≤ p) : Int.subNatNat p n = Int.ofNat (p - n) := by
  unfold Int.subNatNat
  have h0 : n - p = 0 := nat_sub_eq_zero_of_le_af h
  rw [h0]

theorem subNatNat_of_lt_af {p n : Nat} (h : p < n) :
    Int.subNatNat p n = Int.negSucc (n - p - 1) := by
  unfold Int.subNatNat
  have hp : 0 < n - p := nat_sub_pos_of_lt_af h
  cases hnp : n - p with
  | zero =>
      rw [hnp] at hp
      exact False.elim (Nat.lt_irrefl 0 hp)
  | succ k => rfl

theorem int_ofNat_eq_D (n : Nat) : Int.ofNat n = D n 0 :=
  (subNatNat_of_le_af (Nat.zero_le n)).symm

theorem int_negSucc_eq_D (k : Nat) : Int.negSucc k = D 0 (k + 1) := rfl

theorem int_negOfNat_eq_D (m : Nat) : Int.negOfNat m = D 0 m := by
  cases m with
  | zero => rfl
  | succ k => rfl

theorem int_exists_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, int_ofNat_eq_D p⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem D_eq_of_cross (p1 n1 p2 n2 : Nat) (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  unfold D
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      have h2 : p2 < n2 := by
        cases nat_lt_or_ge_af p2 n2 with
        | inl hh => exact hh
        | inr hh =>
            have t1 : p1 + n2 < n1 + n2 := nat_lt_add_both_af h1 (Nat.le_refl n2)
            have t2 : n2 + n1 ≤ p2 + n1 := Nat.add_le_add_right hh n1
            rw [Nat.add_comm n2 n1] at t2
            rw [h] at t1
            exact False.elim (Nat.not_le_of_gt t1 t2)
      rw [subNatNat_of_lt_af h1, subNatNat_of_lt_af h2]
      have hdiff : n1 - p1 = n2 - p2 := by
        have e1 : p1 + (n1 - p1) = n1 := nat_add_sub_of_le_af (Nat.le_of_lt h1)
        have e2 : p2 + (n2 - p2) = n2 := nat_add_sub_of_le_af (Nat.le_of_lt h2)
        have e3 : (p1 + p2) + (n1 - p1) = (p1 + p2) + (n2 - p2) := by
          calc (p1 + p2) + (n1 - p1)
              = p2 + (p1 + (n1 - p1)) := by rw [Nat.add_comm p1 p2, Nat.add_assoc p2 p1 (n1 - p1)]
            _ = p2 + n1 := by rw [e1]
            _ = p1 + n2 := h.symm
            _ = p1 + (p2 + (n2 - p2)) := by rw [e2]
            _ = (p1 + p2) + (n2 - p2) := by rw [← Nat.add_assoc p1 p2 (n2 - p2)]
        exact nat_add_left_cancel_af e3
      rw [hdiff]
  | inr h1 =>
      have h2 : n2 ≤ p2 := by
        cases nat_lt_or_ge_af p2 n2 with
        | inr hh => exact hh
        | inl hh =>
            have t1 : p2 + n1 < n2 + n1 := nat_lt_add_both_af hh (Nat.le_refl n1)
            have t2 : n1 + n2 ≤ p1 + n2 := Nat.add_le_add_right h1 n2
            rw [Nat.add_comm n1 n2] at t2
            rw [h] at t2
            exact False.elim (Nat.not_le_of_gt t1 t2)
      rw [subNatNat_of_le_af h1, subNatNat_of_le_af h2]
      have hdiff : p1 - n1 = p2 - n2 := by
        have e1 : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
        have e2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
        have e3 : (n1 + n2) + (p1 - n1) = (n1 + n2) + (p2 - n2) := by
          calc (n1 + n2) + (p1 - n1)
              = n2 + (n1 + (p1 - n1)) := by rw [Nat.add_comm n1 n2, Nat.add_assoc n2 n1 (p1 - n1)]
            _ = n2 + p1 := by rw [e1]
            _ = p1 + n2 := Nat.add_comm n2 p1
            _ = p2 + n1 := h
            _ = n1 + p2 := Nat.add_comm p2 n1
            _ = n1 + (n2 + (p2 - n2)) := by rw [e2]
            _ = (n1 + n2) + (p2 - n2) := by rw [← Nat.add_assoc n1 n2 (p2 - n2)]
        exact nat_add_left_cancel_af e3
      rw [hdiff]

theorem D_cross_of_eq {p1 n1 p2 n2 : Nat} (h : D p1 n1 = D p2 n2) : p1 + n2 = p2 + n1 := by
  unfold D at h
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      rw [subNatNat_of_lt_af h1] at h
      cases nat_lt_or_ge_af p2 n2 with
      | inr h2 =>
          rw [subNatNat_of_le_af h2] at h
          cases h
      | inl h2 =>
          rw [subNatNat_of_lt_af h2] at h
          have hk : n1 - p1 - 1 = n2 - p2 - 1 := Int.negSucc.inj h
          have hdiff : n1 - p1 = n2 - p2 := by
            rw [← nat_sub_succ_pred_af h1, ← nat_sub_succ_pred_af h2, hk]
          have e1 : p1 + (n1 - p1) = n1 := nat_add_sub_of_le_af (Nat.le_of_lt h1)
          have e2 : p2 + (n2 - p2) = n2 := nat_add_sub_of_le_af (Nat.le_of_lt h2)
          calc p1 + n2
              = p1 + (p2 + (n2 - p2)) := by rw [e2]
            _ = p1 + (p2 + (n1 - p1)) := by rw [hdiff]
            _ = p2 + (p1 + (n1 - p1)) := nat_add_mid_swap p1 p2 (n1 - p1)
            _ = p2 + n1 := by rw [e1]
  | inr h1 =>
      rw [subNatNat_of_le_af h1] at h
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [subNatNat_of_lt_af h2] at h
          cases h
      | inr h2 =>
          rw [subNatNat_of_le_af h2] at h
          have hdiff : p1 - n1 = p2 - n2 := Int.ofNat.inj h
          have e1 : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have e2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          calc p1 + n2
              = (n1 + (p1 - n1)) + n2 := by rw [e1]
            _ = (n1 + (p2 - n2)) + n2 := by rw [hdiff]
            _ = n1 + ((p2 - n2) + n2) := Nat.add_assoc n1 (p2 - n2) n2
            _ = n1 + (n2 + (p2 - n2)) := by rw [Nat.add_comm (p2 - n2) n2]
            _ = n1 + p2 := by rw [e2]
            _ = p2 + n1 := Nat.add_comm n1 p2

theorem D_add (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl lt1 =>
      have e1 : D p1 n1 = Int.negSucc (n1 - p1 - 1) := subNatNat_of_lt_af lt1
      have r1 : p1 + ((n1 - p1 - 1) + 1) = n1 := by
        rw [nat_sub_succ_pred_af lt1]; exact nat_add_sub_of_le_af (Nat.le_of_lt lt1)
      cases nat_lt_or_ge_af p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt_af lt2
          have r2 : p2 + ((n2 - p2 - 1) + 1) = n2 := by
            rw [nat_sub_succ_pred_af lt2]; exact nat_add_sub_of_le_af (Nat.le_of_lt lt2)
          rw [e1, e2]
          change Int.negSucc ((n1 - p1 - 1) + (n2 - p2 - 1) + 1) = D (p1 + p2) (n1 + n2)
          rw [int_negSucc_eq_D]
          apply D_eq_of_cross
          rw [Nat.zero_add]
          calc n1 + n2
              = (p1 + ((n1 - p1 - 1) + 1)) + (p2 + ((n2 - p2 - 1) + 1)) := by rw [r1, r2]
            _ = (p1 + p2) + (((n1 - p1 - 1) + 1) + ((n2 - p2 - 1) + 1)) := nat_add_four_swap _ _ _ _
            _ = (p1 + p2) + ((n1 - p1 - 1) + (n2 - p2 - 1) + 1 + 1) := by
                rw [Nat.add_assoc (n1 - p1 - 1) 1 ((n2 - p2 - 1) + 1),
                    nat_add_mid_swap 1 (n2 - p2 - 1) 1,
                    ← Nat.add_assoc (n1 - p1 - 1) (n2 - p2 - 1) (1 + 1),
                    ← Nat.add_assoc ((n1 - p1 - 1) + (n2 - p2 - 1)) 1 1]
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le_af ge2
          have r2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af ge2
          rw [e1, e2]
          change D (p2 - n2) ((n1 - p1 - 1) + 1) = D (p1 + p2) (n1 + n2)
          apply D_eq_of_cross
          calc (p2 - n2) + (n1 + n2)
              = n1 + (n2 + (p2 - n2)) := by
                  rw [Nat.add_comm (p2 - n2) (n1 + n2), Nat.add_assoc n1 n2 (p2 - n2)]
            _ = n1 + p2 := by rw [r2]
            _ = (p1 + ((n1 - p1 - 1) + 1)) + p2 := by rw [r1]
            _ = (p1 + p2) + ((n1 - p1 - 1) + 1) := by
                rw [Nat.add_assoc p1 ((n1 - p1 - 1) + 1) p2,
                    Nat.add_comm ((n1 - p1 - 1) + 1) p2,
                    ← Nat.add_assoc p1 p2 ((n1 - p1 - 1) + 1)]
  | inr ge1 =>
      have e1 : D p1 n1 = Int.ofNat (p1 - n1) := subNatNat_of_le_af ge1
      have r1 : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af ge1
      cases nat_lt_or_ge_af p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt_af lt2
          have r2 : p2 + ((n2 - p2 - 1) + 1) = n2 := by
            rw [nat_sub_succ_pred_af lt2]; exact nat_add_sub_of_le_af (Nat.le_of_lt lt2)
          rw [e1, e2]
          change D (p1 - n1) ((n2 - p2 - 1) + 1) = D (p1 + p2) (n1 + n2)
          apply D_eq_of_cross
          calc (p1 - n1) + (n1 + n2)
              = (n1 + (p1 - n1)) + n2 := by
                  rw [← Nat.add_assoc (p1 - n1) n1 n2, Nat.add_comm (p1 - n1) n1]
            _ = p1 + n2 := by rw [r1]
            _ = p1 + (p2 + ((n2 - p2 - 1) + 1)) := by rw [r2]
            _ = (p1 + p2) + ((n2 - p2 - 1) + 1) := (Nat.add_assoc p1 p2 _).symm
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le_af ge2
          have r2 : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af ge2
          rw [e1, e2]
          change Int.ofNat ((p1 - n1) + (p2 - n2)) = D (p1 + p2) (n1 + n2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          rw [Nat.add_zero, Nat.add_comm ((p1 - n1) + (p2 - n2)) (n1 + n2),
              nat_add_four_swap n1 n2 (p1 - n1) (p2 - n2), r1, r2]

theorem D_neg (p n : Nat) : -(D p n) = D n p := by
  cases nat_lt_or_ge_af p n with
  | inl lt1 =>
      have e1 : D p n = Int.negSucc (n - p - 1) := subNatNat_of_lt_af lt1
      have r1 : p + ((n - p - 1) + 1) = n := by
        rw [nat_sub_succ_pred_af lt1]; exact nat_add_sub_of_le_af (Nat.le_of_lt lt1)
      rw [e1]
      change Int.ofNat ((n - p - 1) + 1) = D n p
      rw [int_ofNat_eq_D]
      apply D_eq_of_cross
      rw [Nat.add_zero, Nat.add_comm ((n - p - 1) + 1) p, r1, Nat.add_zero]
  | inr ge1 =>
      have e1 : D p n = Int.ofNat (p - n) := subNatNat_of_le_af ge1
      have r1 : n + (p - n) = p := nat_add_sub_of_le_af ge1
      rw [e1]
      cases hk : p - n with
      | zero =>
          change D 0 0 = D n p
          apply D_eq_of_cross
          rw [Nat.zero_add, Nat.add_zero]
          rw [hk, Nat.add_zero] at r1
          exact r1.symm
      | succ k =>
          change Int.negSucc k = D n p
          rw [int_negSucc_eq_D]
          apply D_eq_of_cross
          rw [Nat.zero_add]
          rw [hk] at r1
          exact r1.symm

theorem D_sub (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  change D p1 n1 + -(D p2 n2) = D (p1 + n2) (n1 + p2)
  rw [D_neg, D_add]

theorem nat_mul_balance_pos_pos (p1 n1 p2 n2 d1 d2 : Nat)
    (h1 : p1 = n1 + d1) (h2 : p2 = n2 + d2) :
    d1 * d2 + (p1 * n2 + n1 * p2) = (p1 * p2 + n1 * n2) + 0 := by
  rw [Nat.add_zero, h1, h2]
  rw [nat_add_mul_af n1 d1 n2, Nat.mul_add n1 n2 d2,
      nat_add_mul_af n1 d1 (n2 + d2), Nat.mul_add n1 n2 d2, Nat.mul_add d1 n2 d2]
  -- LHS: d1*d2 + ((n1*n2 + d1*n2) + (n1*n2 + n1*d2))
  -- RHS: ((n1*n2 + n1*d2) + (d1*n2 + d1*d2)) + n1*n2
  calc d1 * d2 + ((n1 * n2 + d1 * n2) + (n1 * n2 + n1 * d2))
      = ((n1 * n2 + n1 * d2) + (n1 * n2 + d1 * n2)) + d1 * d2 := by
          rw [Nat.add_comm (d1 * d2) _, Nat.add_comm (n1 * n2 + d1 * n2) (n1 * n2 + n1 * d2)]
    _ = ((n1 * n2 + n1 * d2) + (d1 * n2 + d1 * d2)) + n1 * n2 := by
          rw [Nat.add_assoc (n1 * n2 + n1 * d2) (n1 * n2 + d1 * n2) (d1 * d2),
              Nat.add_assoc (n1 * n2) (d1 * n2) (d1 * d2),
              Nat.add_comm (n1 * n2) (d1 * n2 + d1 * d2),
              ← Nat.add_assoc (n1 * n2 + n1 * d2) (d1 * n2 + d1 * d2) (n1 * n2)]

theorem nat_mul_balance_pos_neg (p1 n1 p2 n2 d1 d2 : Nat)
    (h1 : p1 = n1 + d1) (h2 : n2 = p2 + d2) :
    0 + (p1 * n2 + n1 * p2) = (p1 * p2 + n1 * n2) + d1 * d2 := by
  rw [Nat.zero_add, h1, h2]
  rw [nat_add_mul_af n1 d1 (p2 + d2), Nat.mul_add n1 p2 d2, Nat.mul_add d1 p2 d2,
      nat_add_mul_af n1 d1 p2]
  -- LHS: ((n1*p2 + n1*d2) + (d1*p2 + d1*d2)) + n1*p2
  -- RHS: ((n1*p2 + d1*p2) + (n1*p2 + n1*d2)) + d1*d2
  calc ((n1 * p2 + n1 * d2) + (d1 * p2 + d1 * d2)) + n1 * p2
      = (n1 * p2 + n1 * d2) + ((n1 * p2 + d1 * p2) + d1 * d2) := by
          rw [Nat.add_assoc (n1 * p2 + n1 * d2) (d1 * p2 + d1 * d2) (n1 * p2),
              Nat.add_comm (d1 * p2 + d1 * d2) (n1 * p2),
              ← Nat.add_assoc (n1 * p2) (d1 * p2) (d1 * d2)]
    _ = ((n1 * p2 + d1 * p2) + (n1 * p2 + n1 * d2)) + d1 * d2 := by
          rw [← Nat.add_assoc (n1 * p2 + n1 * d2) (n1 * p2 + d1 * p2) (d1 * d2),
              Nat.add_comm (n1 * p2 + n1 * d2) (n1 * p2 + d1 * p2)]

theorem D_mul (p1 n1 p2 n2 : Nat) :
    D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl lt1 =>
      have e1 : D p1 n1 = Int.negSucc (n1 - p1 - 1) := subNatNat_of_lt_af lt1
      have r1 : n1 = p1 + ((n1 - p1 - 1) + 1) := by
        rw [nat_sub_succ_pred_af lt1]; exact (nat_add_sub_of_le_af (Nat.le_of_lt lt1)).symm
      cases nat_lt_or_ge_af p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt_af lt2
          have r2 : n2 = p2 + ((n2 - p2 - 1) + 1) := by
            rw [nat_sub_succ_pred_af lt2]; exact (nat_add_sub_of_le_af (Nat.le_of_lt lt2)).symm
          rw [e1, e2]
          change Int.ofNat (((n1 - p1 - 1) + 1) * ((n2 - p2 - 1) + 1)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          have hb := nat_mul_balance_pos_pos n1 p1 n2 p2 _ _ r1 r2
          rw [Nat.add_comm (n1 * n2) (p1 * p2), Nat.add_comm (n1 * p2) (p1 * n2)] at hb
          exact hb
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le_af ge2
          have r2 : p2 = n2 + (p2 - n2) := (nat_add_sub_of_le_af ge2).symm
          rw [e1, e2]
          change Int.negOfNat (((n1 - p1 - 1) + 1) * (p2 - n2)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_negOfNat_eq_D]
          apply D_eq_of_cross
          have hb := nat_mul_balance_pos_neg n1 p1 n2 p2 _ _ r1 r2
          rw [Nat.add_comm (n1 * n2) (p1 * p2), Nat.add_comm (n1 * p2) (p1 * n2)] at hb
          exact hb
  | inr ge1 =>
      have e1 : D p1 n1 = Int.ofNat (p1 - n1) := subNatNat_of_le_af ge1
      have r1 : p1 = n1 + (p1 - n1) := (nat_add_sub_of_le_af ge1).symm
      cases nat_lt_or_ge_af p2 n2 with
      | inl lt2 =>
          have e2 : D p2 n2 = Int.negSucc (n2 - p2 - 1) := subNatNat_of_lt_af lt2
          have r2 : n2 = p2 + ((n2 - p2 - 1) + 1) := by
            rw [nat_sub_succ_pred_af lt2]; exact (nat_add_sub_of_le_af (Nat.le_of_lt lt2)).symm
          rw [e1, e2]
          change Int.negOfNat ((p1 - n1) * ((n2 - p2 - 1) + 1)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_negOfNat_eq_D]
          apply D_eq_of_cross
          exact nat_mul_balance_pos_neg p1 n1 p2 n2 _ _ r1 r2
      | inr ge2 =>
          have e2 : D p2 n2 = Int.ofNat (p2 - n2) := subNatNat_of_le_af ge2
          have r2 : p2 = n2 + (p2 - n2) := (nat_add_sub_of_le_af ge2).symm
          rw [e1, e2]
          change Int.ofNat ((p1 - n1) * (p2 - n2)) = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [int_ofNat_eq_D]
          apply D_eq_of_cross
          exact nat_mul_balance_pos_pos p1 n1 p2 n2 _ _ r1 r2

theorem D_le_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 ≤ p2 + n1) : D p1 n1 ≤ D p2 n2 := by
  change (D p2 n2 - D p1 n1).NonNeg
  rw [D_sub]
  have e : D (p2 + n1) (n2 + p1) = Int.ofNat ((p2 + n1) - (n2 + p1)) := by
    unfold D
    rw [Nat.add_comm n2 p1]
    exact subNatNat_of_le_af h
  rw [e]
  exact Int.NonNeg.mk ((p2 + n1) - (n2 + p1))

theorem D_cross_of_le {p1 n1 p2 n2 : Nat} (h : D p1 n1 ≤ D p2 n2) : p1 + n2 ≤ p2 + n1 := by
  change (D p2 n2 - D p1 n1).NonNeg at h
  rw [D_sub] at h
  cases nat_lt_or_ge_af (p2 + n1) (n2 + p1) with
  | inl hlt =>
      have e : D (p2 + n1) (n2 + p1) = Int.negSucc ((n2 + p1) - (p2 + n1) - 1) :=
        subNatNat_of_lt_af hlt
      rw [e] at h
      cases h
  | inr hge =>
      rw [Nat.add_comm n2 p1] at hge
      exact hge

theorem D_lt_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 < p2 + n1) : D p1 n1 < D p2 n2 := by
  change D p1 n1 + D 1 0 ≤ D p2 n2
  rw [D_add, Nat.add_zero]
  apply D_le_of_cross
  rw [Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1]
  exact h

theorem D_cross_of_lt {p1 n1 p2 n2 : Nat} (h : D p1 n1 < D p2 n2) : p1 + n2 < p2 + n1 := by
  change D p1 n1 + D 1 0 ≤ D p2 n2 at h
  rw [D_add, Nat.add_zero] at h
  have hc := D_cross_of_le h
  rw [Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1] at hc
  exact hc

/-! ### Axiom-Free `Int` Ring & Order Laws -/

theorem int_add_comm_af (a b : Int) : a + b = b + a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_add, D_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem int_add_assoc_af (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add, D_add, D_add, Nat.add_assoc p1 p2 p3, Nat.add_assoc n1 n2 n3]

theorem int_zero_add_af (a : Int) : (0 : Int) + a = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  change D 0 0 + D p n = D p n
  rw [D_add, Nat.zero_add, Nat.zero_add]

theorem int_add_zero_af (a : Int) : a + (0 : Int) = a := by
  rw [int_add_comm_af, int_zero_add_af]

theorem int_add_neg_self_af (a : Int) : a + (-a) = (0 : Int) := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  rw [D_neg, D_add]
  change D (p + n) (n + p) = D 0 0
  apply D_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm p n]

theorem int_neg_add_self_af (a : Int) : (-a) + a = (0 : Int) := by
  rw [int_add_comm_af, int_add_neg_self_af]

theorem int_sub_eq_add_neg_af (a b : Int) : a - b = a + (-b) := rfl

theorem int_neg_neg_af (a : Int) : -(-a) = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  rw [D_neg, D_neg]

theorem int_neg_add_af (a b : Int) : -(a + b) = (-a) + (-b) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_add, D_neg, D_neg, D_neg, D_add]

theorem int_mul_comm_af (a b : Int) : a * b = b * a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_mul, D_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem int_one_mul_af (a : Int) : (1 : Int) * a = a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  change D 1 0 * D p n = D p n
  rw [D_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]

theorem int_mul_one_af (a : Int) : a * (1 : Int) = a := by
  rw [int_mul_comm_af, int_one_mul_af]

theorem int_zero_mul_af (a : Int) : (0 : Int) * a = (0 : Int) := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  change D 0 0 * D p n = D 0 0
  rw [D_mul, Nat.zero_mul, Nat.zero_mul]

theorem int_mul_zero_af (a : Int) : a * (0 : Int) = (0 : Int) := by
  rw [int_mul_comm_af, int_zero_mul_af]

theorem int_mul_add_af (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_mul, D_mul, D_mul, D_add]
  rw [Nat.mul_add p1 p2 p3, Nat.mul_add n1 n2 n3, Nat.mul_add p1 n2 n3, Nat.mul_add n1 p2 p3]
  rw [nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3)]
  rw [nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem int_add_mul_af (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [int_mul_comm_af (a + b) c, int_mul_add_af, int_mul_comm_af c a, int_mul_comm_af c b]

theorem int_neg_mul_af (a b : Int) : (-a) * b = -(a * b) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rw [D_neg, D_mul, D_mul, D_neg, Nat.add_comm (n1 * p2) (p1 * n2), Nat.add_comm (n1 * n2) (p1 * p2)]

theorem int_mul_neg_af (a b : Int) : a * (-b) = -(a * b) := by
  rw [int_mul_comm_af a (-b), int_neg_mul_af, int_mul_comm_af b a]

theorem int_mul_assoc_af (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_mul, D_mul, D_mul, D_mul]
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  have h1 : (p1 * (p2 * p3) + n1 * (n2 * p3)) + (p1 * (n2 * n3) + n1 * (p2 * n3)) =
      (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
        Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  have h2 : (p1 * (p2 * n3) + n1 * (n2 * n3)) + (p1 * (n2 * p3) + n1 * (p2 * p3)) =
      (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
        Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]
  rw [h1, h2]

theorem int_le_refl_af (a : Int) : a ≤ a := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  exact D_le_of_cross (Nat.le_refl (p + n))

theorem int_le_trans_af {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  have c1 := D_cross_of_le h1
  have c2 := D_cross_of_le h2
  have s2 : (p2 + n2) + (p1 + n3) ≤ (p2 + n2) + (p3 + n1) := by
    calc (p2 + n2) + (p1 + n3)
        = (p1 + n2) + (p2 + n3) := by
            rw [nat_add_four_swap p2 n2 p1 n3, Nat.add_comm p2 p1,
                ← nat_add_four_swap p1 n2 p2 n3]
      _ ≤ (p2 + n1) + (p3 + n2) := nat_le_add_both_af c1 c2
      _ = (p2 + n2) + (p3 + n1) := by
            rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm n1 n2,
                ← nat_add_four_swap p2 n2 p3 n1]
  exact D_le_of_cross (nat_le_of_add_le_add_left_af s2)

theorem int_le_of_lt_af {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  exact D_le_of_cross (Nat.le_of_lt (D_cross_of_lt h))

theorem int_lt_of_le_of_lt_af {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  have c1 := D_cross_of_le h1
  have c2 := D_cross_of_lt h2
  have s2 : (p2 + n2) + (p1 + n3) < (p2 + n2) + (p3 + n1) := by
    have t := nat_lt_add_both_af c2 c1
    have lhs : (p2 + n3) + (p1 + n2) = (p2 + n2) + (p1 + n3) := by
      rw [nat_add_four_swap p2 n3 p1 n2, Nat.add_comm n3 n2,
          ← nat_add_four_swap p2 n2 p1 n3]
    have rhs : (p3 + n2) + (p2 + n1) = (p2 + n2) + (p3 + n1) := by
      rw [nat_add_four_swap p3 n2 p2 n1, Nat.add_comm p3 p2,
          ← nat_add_four_swap p2 n2 p3 n1]
    rw [lhs, rhs] at t
    exact t
  have hlt : (p2 + n2) + (p1 + n3 + 1) ≤ (p2 + n2) + (p3 + n1) := by
    rw [← Nat.add_assoc (p2 + n2) (p1 + n3) 1]
    exact s2
  exact D_lt_of_cross (nat_le_of_add_le_add_left_af hlt)

theorem int_lt_of_lt_of_le_af {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  have c1 := D_cross_of_lt h1
  have c2 := D_cross_of_le h2
  have t := nat_lt_add_both_af c1 c2
  have lhs : (p1 + n2) + (p2 + n3) = (p2 + n2) + (p1 + n3) := by
    rw [nat_add_four_swap p1 n2 p2 n3, Nat.add_comm p1 p2,
        ← nat_add_four_swap p2 n2 p1 n3]
  have rhs : (p2 + n1) + (p3 + n2) = (p2 + n2) + (p3 + n1) := by
    rw [nat_add_four_swap p2 n1 p3 n2, Nat.add_comm n1 n2,
        ← nat_add_four_swap p2 n2 p3 n1]
  rw [lhs, rhs] at t
  have hlt : (p2 + n2) + (p1 + n3 + 1) ≤ (p2 + n2) + (p3 + n1) := by
    rw [← Nat.add_assoc (p2 + n2) (p1 + n3) 1]
    exact t
  exact D_lt_of_cross (nat_le_of_add_le_add_left_af hlt)

theorem int_lt_trans_af {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c :=
  int_lt_of_lt_of_le_af h1 (int_le_of_lt_af h2)

theorem int_lt_irrefl_af (a : Int) (h : a < a) : False := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  exact Nat.lt_irrefl (p + n) (D_cross_of_lt h)

theorem int_le_antisymm_af {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  exact D_eq_of_cross p1 n1 p2 n2 (Nat.le_antisymm (D_cross_of_le h1) (D_cross_of_le h2))

theorem int_lt_or_ge_af (a b : Int) : a < b ∨ b ≤ a := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  cases nat_lt_or_ge_af (p1 + n2) (p2 + n1) with
  | inl h => exact Or.inl (D_lt_of_cross h)
  | inr h => exact Or.inr (D_le_of_cross h)

theorem int_add_le_add_right_af {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add]
  apply D_le_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact Nat.add_le_add_right (D_cross_of_le h) (p3 + n3)

theorem int_add_le_add_left_af {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := by
  rw [int_add_comm_af c a, int_add_comm_af c b]
  exact int_add_le_add_right_af h c

theorem int_add_lt_add_right_af {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rcases int_exists_D a with ⟨p1, n1, rfl⟩
  rcases int_exists_D b with ⟨p2, n2, rfl⟩
  rcases int_exists_D c with ⟨p3, n3, rfl⟩
  rw [D_add, D_add]
  apply D_lt_of_cross
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact nat_lt_add_both_af (D_cross_of_lt h) (Nat.le_refl (p3 + n3))

theorem int_add_lt_add_left_af {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  rw [int_add_comm_af c a, int_add_comm_af c b]
  exact int_add_lt_add_right_af h c

theorem int_add_le_add_both_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  int_le_trans_af (int_add_le_add_right_af h1 c) (int_add_le_add_left_af h2 b)

theorem int_add_lt_add_of_lt_of_le_af {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  int_lt_of_lt_of_le_af (int_add_lt_add_right_af h1 c) (int_add_le_add_left_af h2 b)

theorem int_add_lt_add_of_le_of_lt_af {a b c d : Int} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  int_lt_of_le_of_lt_af (int_add_le_add_right_af h1 c) (int_add_lt_add_left_af h2 b)

theorem int_sub_nonneg_of_le_af {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  have h1 := int_add_le_add_right_af h (-a)
  rw [int_add_neg_self_af] at h1
  exact h1

theorem int_le_of_sub_nonneg_af {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  have h1 := int_add_le_add_right_af h a
  rw [int_zero_add_af, int_sub_eq_add_neg_af, int_add_assoc_af, int_neg_add_self_af, int_add_zero_af] at h1
  exact h1

theorem int_sub_pos_of_lt_af {a b : Int} (h : a < b) : (0 : Int) < b - a := by
  have h1 := int_add_lt_add_right_af h (-a)
  rw [int_add_neg_self_af] at h1
  exact h1

theorem int_lt_of_sub_pos_af {a b : Int} (h : (0 : Int) < b - a) : a < b := by
  have h1 := int_add_lt_add_right_af h a
  rw [int_zero_add_af, int_sub_eq_add_neg_af, int_add_assoc_af, int_neg_add_self_af, int_add_zero_af] at h1
  exact h1

theorem int_nonneg_exists_nat {a : Int} (h : (0 : Int) ≤ a) : ∃ k : Nat, a = Int.ofNat k := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  have hc : n ≤ p := by
    have h0 : D 0 0 ≤ D p n := h
    have c := D_cross_of_le h0
    rw [Nat.zero_add, Nat.add_zero] at c
    exact c
  exact ⟨p - n, subNatNat_of_le_af hc⟩

theorem int_pos_exists_succ {a : Int} (h : (0 : Int) < a) : ∃ k : Nat, a = Int.ofNat (k + 1) := by
  rcases int_exists_D a with ⟨p, n, rfl⟩
  have hc : n < p := by
    have h0 : D 0 0 < D p n := h
    have c := D_cross_of_lt h0
    rw [Nat.zero_add, Nat.add_zero] at c
    exact c
  have hp : 0 < p - n := nat_sub_pos_of_lt_af hc
  have he : D p n = Int.ofNat (p - n) := subNatNat_of_le_af (Nat.le_of_lt hc)
  exact ⟨p - n - 1, by rw [he, nat_sub_succ_pred_af hc]⟩

theorem int_ofNat_mul_af (a b : Nat) : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

theorem int_ofNat_le_ofNat_af {a b : Nat} (h : a ≤ b) : Int.ofNat a ≤ Int.ofNat b := by
  rw [int_ofNat_eq_D, int_ofNat_eq_D]
  apply D_le_of_cross
  rw [Nat.add_zero, Nat.add_zero]
  exact h

theorem int_ofNat_lt_ofNat_af {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b := by
  rw [int_ofNat_eq_D, int_ofNat_eq_D]
  apply D_lt_of_cross
  rw [Nat.add_zero, Nat.add_zero]
  exact h

theorem int_mul_nonneg_af {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) :
    (0 : Int) ≤ a * b := by
  rcases int_nonneg_exists_nat ha with ⟨ka, rfl⟩
  rcases int_nonneg_exists_nat hb with ⟨kb, rfl⟩
  rw [int_ofNat_mul_af]
  exact int_ofNat_le_ofNat_af (Nat.zero_le (ka * kb))

theorem int_mul_pos_af {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Int) < a * b := by
  rcases int_pos_exists_succ ha with ⟨ka, rfl⟩
  rcases int_pos_exists_succ hb with ⟨kb, rfl⟩
  rw [int_ofNat_mul_af]
  exact int_ofNat_lt_ofNat_af (nat_pos_mul_pos_af (Nat.succ_pos ka) (Nat.succ_pos kb))

theorem int_neg_pos_of_neg_af {a : Int} (h : a < (0 : Int)) : (0 : Int) < -a := by
  have hs := int_sub_pos_of_lt_af h
  rw [int_sub_eq_add_neg_af, int_zero_add_af] at hs
  exact hs

theorem int_sq_nonneg_af (a : Int) : (0 : Int) ≤ a * a := by
  cases int_lt_or_ge_af a 0 with
  | inl hlt =>
      have hp := int_neg_pos_of_neg_af hlt
      have hsq : (-a) * (-a) = a * a := by
        rw [int_neg_mul_af, int_mul_neg_af, int_neg_neg_af]
      rw [← hsq]
      exact int_le_of_lt_af (int_mul_pos_af hp hp)
  | inr hge => exact int_mul_nonneg_af hge hge

theorem int_sq_pos_of_ne_zero_af {a : Int} (hne : a ≠ (0 : Int)) : (0 : Int) < a * a := by
  cases int_lt_or_ge_af a 0 with
  | inl hlt =>
      have hp := int_neg_pos_of_neg_af hlt
      have hsq : (-a) * (-a) = a * a := by
        rw [int_neg_mul_af, int_mul_neg_af, int_neg_neg_af]
      rw [← hsq]
      exact int_mul_pos_af hp hp
  | inr hge =>
      cases int_lt_or_ge_af 0 a with
      | inl hpos => exact int_mul_pos_af hpos hpos
      | inr hle0 => exact False.elim (hne (int_le_antisymm_af hle0 hge))

theorem int_mul_le_mul_of_nonneg_left_af {c a b : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  apply int_le_of_sub_nonneg_af
  have heq : c * b - c * a = c * (b - a) := by
    rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_mul_add_af, int_mul_neg_af]
  rw [heq]
  exact int_mul_nonneg_af hc (int_sub_nonneg_of_le_af h)

theorem int_mul_le_mul_of_nonneg_right_af {c a b : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [int_mul_comm_af a c, int_mul_comm_af b c]
  exact int_mul_le_mul_of_nonneg_left_af hc h

theorem int_mul_lt_mul_of_pos_left_af {c a b : Int} (hc : (0 : Int) < c) (h : a < b) :
    c * a < c * b := by
  apply int_lt_of_sub_pos_af
  have heq : c * b - c * a = c * (b - a) := by
    rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_mul_add_af, int_mul_neg_af]
  rw [heq]
  exact int_mul_pos_af hc (int_sub_pos_of_lt_af h)

theorem int_mul_lt_mul_of_pos_right_af {c a b : Int} (hc : (0 : Int) < c) (h : a < b) :
    a * c < b * c := by
  rw [int_mul_comm_af a c, int_mul_comm_af b c]
  exact int_mul_lt_mul_of_pos_left_af hc h

theorem int_ne_zero_of_pos_af {a : Int} (h : (0 : Int) < a) : a ≠ (0 : Int) := by
  intro heq
  rw [heq] at h
  exact int_lt_irrefl_af 0 h

theorem int_ne_zero_of_neg_af {a : Int} (h : a < (0 : Int)) : a ≠ (0 : Int) := by
  intro heq
  rw [heq] at h
  exact int_lt_irrefl_af 0 h

theorem int_eq_zero_of_sub_eq_zero_af {a b : Int} (h : a - b = (0 : Int)) : a = b := by
  calc a = a + 0 := (int_add_zero_af a).symm
    _ = a + ((-b) + b) := by rw [int_neg_add_self_af]
    _ = (a - b) + b := by rw [← int_add_assoc_af, int_sub_eq_add_neg_af]
    _ = 0 + b := by rw [h]
    _ = b := int_zero_add_af b

theorem int_sub_self_af (a : Int) : a - a = (0 : Int) := int_add_neg_self_af a

/-! ### Axiom-Free Reflective Multivariate Polynomial Ring Prover (`ZExpr`) -/

inductive ZExpr where
  | const : Int → ZExpr
  | var : Nat → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | neg : ZExpr → ZExpr
  | sub : ZExpr → ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr

def evalZExpr (env : Nat → Int) : ZExpr → Int
  | ZExpr.const c => c
  | ZExpr.var i => env i
  | ZExpr.add a b => evalZExpr env a + evalZExpr env b
  | ZExpr.neg a => -(evalZExpr env a)
  | ZExpr.sub a b => evalZExpr env a - evalZExpr env b
  | ZExpr.mul a b => evalZExpr env a * evalZExpr env b

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | v :: vs => env v * evalMono env vs

def evalPoly (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMono env m + evalPoly env rest

def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

def insertMono (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      match natBle x y with
      | true => x :: y :: ys
      | false => y :: insertMono x ys

def mergeMono : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertMono x (mergeMono xs ys)

def cmpNatAf : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => cmpNatAf a b

theorem cmpNatAf_eq {a b : Nat} (h : cmpNatAf a b = Ordering.eq) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

def cmpMono : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
      match cmpNatAf x y with
      | Ordering.lt => Ordering.lt
      | Ordering.gt => Ordering.gt
      | Ordering.eq => cmpMono xs ys

theorem cmpMono_eq {m1 m2 : List Nat} (h : cmpMono m1 m2 = Ordering.eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
      cases m2 with
      | nil => rfl
      | cons y ys => cases h
  | cons x xs ih =>
      cases m2 with
      | nil => cases h
      | cons y ys =>
          unfold cmpMono at h
          cases hc : cmpNatAf x y with
          | lt => rw [hc] at h; cases h
          | gt => rw [hc] at h; cases h
          | eq =>
              rw [hc] at h
              rw [cmpNatAf_eq hc, ih h]

theorem evalMono_insert (env : Nat → Int) (x : Nat) (ys : List Nat) :
    evalMono env (insertMono x ys) = env x * evalMono env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      change evalMono env (match natBle x y with | true => x :: y :: ys | false => y :: insertMono x ys) =
        env x * (env y * evalMono env ys)
      cases natBle x y with
      | true => rfl
      | false =>
          change env y * evalMono env (insertMono x ys) = env x * (env y * evalMono env ys)
          rw [ih, ← int_mul_assoc_af, int_mul_comm_af (env y) (env x), int_mul_assoc_af]

theorem evalMono_merge (env : Nat → Int) (m1 m2 : List Nat) :
    evalMono env (mergeMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => exact (int_one_mul_af _).symm
  | cons x xs ih =>
      change evalMono env (insertMono x (mergeMono xs m2)) = (env x * evalMono env xs) * evalMono env m2
      rw [evalMono_insert, ih, int_mul_assoc_af]

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_isZero {c : Int} (h : intIsZero c = true) : c = (0 : Int) := by
  cases c with
  | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => cases h
  | negSucc k => cases h

def insertTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => match intIsZero c with | true => [] | false => [(m, c)]
  | (m', c') :: rest =>
      match cmpMono m m' with
      | Ordering.lt => match intIsZero c with | true => (m', c') :: rest | false => (m, c) :: (m', c') :: rest
      | Ordering.gt => (m', c') :: insertTerm m c rest
      | Ordering.eq =>
          match intIsZero (c + c') with
          | true => rest
          | false => (m', c + c') :: rest

theorem evalPoly_insertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : List (List Nat × Int)) :
    evalPoly env (insertTerm m c p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
      change evalPoly env (match intIsZero c with | true => [] | false => [(m, c)]) = c * evalMono env m + 0
      cases hb : intIsZero c with
      | true =>
          have hc := int_eq_zero_of_isZero hb
          rw [hc, int_zero_mul_af, int_zero_add_af]
          rfl
      | false =>
          rfl
  | cons hd rest ih =>
      cases hd with
      | mk m' c' =>
          change evalPoly env (match cmpMono m m' with
            | Ordering.lt => match intIsZero c with | true => (m', c') :: rest | false => (m, c) :: (m', c') :: rest
            | Ordering.gt => (m', c') :: insertTerm m c rest
            | Ordering.eq =>
                match intIsZero (c + c') with
                | true => rest
                | false => (m', c + c') :: rest) = _
          cases hcmp : cmpMono m m' with
          | lt =>
              change evalPoly env (match intIsZero c with | true => (m', c') :: rest | false => (m, c) :: (m', c') :: rest) = _
              cases hb : intIsZero c with
              | true =>
                  have hc := int_eq_zero_of_isZero hb
                  change evalPoly env ((m', c') :: rest) = c * evalMono env m + evalPoly env ((m', c') :: rest)
                  rw [hc, int_zero_mul_af, int_zero_add_af]
              | false => rfl
          | gt =>
              change c' * evalMono env m' + evalPoly env (insertTerm m c rest) =
                c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
              rw [ih]
              calc c' * evalMono env m' + (c * evalMono env m + evalPoly env rest)
                  = (c' * evalMono env m' + c * evalMono env m) + evalPoly env rest :=
                      (int_add_assoc_af _ _ _).symm
                _ = (c * evalMono env m + c' * evalMono env m') + evalPoly env rest := by
                      rw [int_add_comm_af (c' * evalMono env m') (c * evalMono env m)]
                _ = c * evalMono env m + (c' * evalMono env m' + evalPoly env rest) :=
                      int_add_assoc_af _ _ _
          | eq =>
              have hm : m = m' := cmpMono_eq hcmp
              change evalPoly env (match intIsZero (c + c') with | true => rest | false => (m', c + c') :: rest) =
                c * evalMono env m + (c' * evalMono env m' + evalPoly env rest)
              rw [hm]
              cases hb : intIsZero (c + c') with
              | true =>
                  have hs : c + c' = 0 := int_eq_zero_of_isZero hb
                  change evalPoly env rest = c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
                  calc evalPoly env rest
                      = 0 + evalPoly env rest := (int_zero_add_af _).symm
                    _ = 0 * evalMono env m' + evalPoly env rest := by rw [int_zero_mul_af]
                    _ = (c + c') * evalMono env m' + evalPoly env rest := by rw [hs]
                    _ = (c * evalMono env m' + c' * evalMono env m') + evalPoly env rest := by
                          rw [int_add_mul_af]
                    _ = c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest) :=
                          int_add_assoc_af _ _ _
              | false =>
                  change (c + c') * evalMono env m' + evalPoly env rest =
                    c * evalMono env m' + (c' * evalMono env m' + evalPoly env rest)
                  rw [int_add_mul_af, int_add_assoc_af]

def addPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], q => q
  | (m, c) :: rest, q => insertTerm m c (addPoly rest q)

theorem evalPoly_add (env : Nat → Int) (p q : List (List Nat × Int)) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil =>
      change evalPoly env q = 0 + evalPoly env q
      exact (int_zero_add_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m c =>
          change evalPoly env (insertTerm m c (addPoly rest q)) =
            (c * evalMono env m + evalPoly env rest) + evalPoly env q
          rw [evalPoly_insertTerm, ih]
          exact (int_add_assoc_af _ _ _).symm

def negPoly : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: negPoly rest

theorem evalPoly_neg (env : Nat → Int) (p : List (List Nat × Int)) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      cases hd with
      | mk m c =>
          change (-c) * evalMono env m + evalPoly env (negPoly rest) =
            -(c * evalMono env m + evalPoly env rest)
          rw [ih, int_neg_mul_af, int_neg_add_af]

def mulTermPoly (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => insertTerm (mergeMono m m') (c * c') (mulTermPoly m c rest)

theorem evalPoly_mulTerm (env : Nat → Int) (m : List Nat) (c : Int) (q : List (List Nat × Int)) :
    evalPoly env (mulTermPoly m c q) = (c * evalMono env m) * evalPoly env q := by
  induction q with
  | nil =>
      change 0 = (c * evalMono env m) * 0
      exact (int_mul_zero_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m' c' =>
          change evalPoly env (insertTerm (mergeMono m m') (c * c') (mulTermPoly m c rest)) =
            (c * evalMono env m) * (c' * evalMono env m' + evalPoly env rest)
          rw [evalPoly_insertTerm, ih, evalMono_merge, int_mul_add_af]
          have ht : (c * c') * (evalMono env m * evalMono env m') =
              (c * evalMono env m) * (c' * evalMono env m') := by
            calc (c * c') * (evalMono env m * evalMono env m')
                = c * (c' * (evalMono env m * evalMono env m')) := int_mul_assoc_af _ _ _
              _ = c * ((c' * evalMono env m) * evalMono env m') := by rw [← int_mul_assoc_af c']
              _ = c * ((evalMono env m * c') * evalMono env m') := by rw [int_mul_comm_af c']
              _ = c * (evalMono env m * (c' * evalMono env m')) := by rw [int_mul_assoc_af]
              _ = (c * evalMono env m) * (c' * evalMono env m') := (int_mul_assoc_af _ _ _).symm
          rw [ht]

def mulPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: rest, q => addPoly (mulTermPoly m c q) (mulPoly rest q)

theorem evalPoly_mul (env : Nat → Int) (p q : List (List Nat × Int)) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil =>
      change 0 = 0 * evalPoly env q
      exact (int_zero_mul_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m c =>
          change evalPoly env (addPoly (mulTermPoly m c q) (mulPoly rest q)) =
            (c * evalMono env m + evalPoly env rest) * evalPoly env q
          rw [evalPoly_add, evalPoly_mulTerm, ih]
          exact (int_add_mul_af _ _ _).symm

def normZExpr : ZExpr → List (List Nat × Int)
  | ZExpr.const c => match intIsZero c with | true => [] | false => [([], c)]
  | ZExpr.var i => [([i], 1)]
  | ZExpr.add a b => addPoly (normZExpr a) (normZExpr b)
  | ZExpr.neg a => negPoly (normZExpr a)
  | ZExpr.sub a b => addPoly (normZExpr a) (negPoly (normZExpr b))
  | ZExpr.mul a b => mulPoly (normZExpr a) (normZExpr b)

theorem evalPoly_normZExpr (env : Nat → Int) (e : ZExpr) :
    evalPoly env (normZExpr e) = evalZExpr env e := by
  induction e with
  | const c =>
      change evalPoly env (match intIsZero c with | true => [] | false => [([], c)]) = c
      cases hb : intIsZero c with
      | true => exact (int_eq_zero_of_isZero hb).symm
      | false =>
          change c * 1 + 0 = c
          rw [int_mul_one_af, int_add_zero_af]
  | var i =>
      change 1 * (env i * 1) + 0 = env i
      rw [int_mul_one_af, int_one_mul_af, int_add_zero_af]
  | add a b iha ihb =>
      change evalPoly env (addPoly (normZExpr a) (normZExpr b)) = evalZExpr env a + evalZExpr env b
      rw [evalPoly_add, iha, ihb]
  | neg a iha =>
      change evalPoly env (negPoly (normZExpr a)) = -(evalZExpr env a)
      rw [evalPoly_neg, iha]
  | sub a b iha ihb =>
      change evalPoly env (addPoly (normZExpr a) (negPoly (normZExpr b))) = evalZExpr env a - evalZExpr env b
      rw [evalPoly_add, evalPoly_neg, iha, ihb, int_sub_eq_add_neg_af]
  | mul a b iha ihb =>
      change evalPoly env (mulPoly (normZExpr a) (normZExpr b)) = evalZExpr env a * evalZExpr env b
      rw [evalPoly_mul, iha, ihb]

theorem zexpr_eq (env : Nat → Int) {e1 e2 : ZExpr} (h : normZExpr e1 = normZExpr e2) :
    evalZExpr env e1 = evalZExpr env e2 := by
  rw [← evalPoly_normZExpr env e1, ← evalPoly_normZExpr env e2, h]

def Zc (c : Int) : ZExpr := ZExpr.const c
def Zv (i : Nat) : ZExpr := ZExpr.var i
def Za (a b : ZExpr) : ZExpr := ZExpr.add a b
def Zs (a b : ZExpr) : ZExpr := ZExpr.sub a b
def Zm (a b : ZExpr) : ZExpr := ZExpr.mul a b
def Zn (a : ZExpr) : ZExpr := ZExpr.neg a
def Zsq (a : ZExpr) : ZExpr := ZExpr.mul a a
def Zcb (a : ZExpr) : ZExpr := ZExpr.mul a (ZExpr.mul a a)

def env2 (x0 x1 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | _ + 2 => 0

def env3 (x0 x1 x2 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ + 3 => 0

def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ + 4 => 0

def env5 (x0 x1 x2 x3 x4 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ + 5 => 0

def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | _ + 6 => 0

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

theorem intPow_pos_af {a : Int} (ha : (0 : Int) < a) : ∀ k : Nat, (0 : Int) < intPow a k := by
  intro k
  induction k with
  | zero => exact (by decide : (0 : Int) < 1)
  | succ k ih => exact int_mul_pos_af ha ih

/-! ## Section 1 (A1): AC75 Apparent-Wind Self-Amplification, Impossibility Wall, & Hydrofoil Wave-Drag Escape -/

theorem ac75_pythagorean_coupling_identity (p1 q1 p2 q2 : Int) :
    (q1 * q1 + p1 * p1) * (q2 * q2 + p2 * p2) =
    (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) + (q1 * q2 - p1 * p2) * (q1 * q2 - p1 * p2) :=
  zexpr_eq (env4 p1 q1 p2 q2) (e1 := Zm (Za (Zsq (Zv 1)) (Zsq (Zv 0))) (Za (Zsq (Zv 3)) (Zsq (Zv 2))))
    (e2 := Za (Zsq (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))))
              (Zsq (Zs (Zm (Zv 1) (Zv 3)) (Zm (Zv 0) (Zv 2))))) rfl

theorem ac75_forward_projection_positive {p1 q1 p2 q2 : Int} (h : p1 * p2 < q1 * q2) :
    (0 : Int) < q1 * q2 - p1 * p2 :=
  int_sub_pos_of_lt_af h

theorem ac75_optimal_strict_amplification {p1 q1 p2 q2 : Int} (h : p1 * p2 < q1 * q2) :
    (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) <
    (q1 * q1 + p1 * p1) * (q2 * q2 + p2 * p2) := by
  rw [ac75_pythagorean_coupling_identity p1 q1 p2 q2]
  have hpos : (0 : Int) < (q1 * q2 - p1 * p2) * (q1 * q2 - p1 * p2) :=
    int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af (int_sub_pos_of_lt_af h))
  have h1 := int_add_lt_add_left_af hpos ((p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1))
  rw [int_add_zero_af] at h1
  exact h1

theorem ac75_critical_boundary_unity {p1 q1 p2 q2 : Int} (h : p1 * p2 = q1 * q2) :
    (q1 * q1 + p1 * p1) * (q2 * q2 + p2 * p2) =
    (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) := by
  rw [ac75_pythagorean_coupling_identity p1 q1 p2 q2, h, int_sub_self_af, int_zero_mul_af, int_add_zero_af]

theorem ac75_law_of_cosines_impossibility_wall {vw vc va c : Int}
    (hcos : vw * vw = vc * vc + va * va + 2 * c * vc * va)
    (hvc : (0 : Int) < vc) (hva : (0 : Int) < va) (hc : (0 : Int) ≤ c) :
    vc * vc < vw * vw := by
  rw [hcos]
  have hvasq : (0 : Int) < va * va := int_mul_pos_af hva hva
  have h2c : (0 : Int) ≤ 2 * c := int_mul_nonneg_af (by decide) hc
  have h2cvc : (0 : Int) ≤ 2 * c * vc := int_mul_nonneg_af h2c (int_le_of_lt_af hvc)
  have hterm : (0 : Int) ≤ 2 * c * vc * va := int_mul_nonneg_af h2cvc (int_le_of_lt_af hva)
  have h1 : vc * vc < vc * vc + va * va := by
    have t := int_add_lt_add_left_af hvasq (vc * vc)
    rw [int_add_zero_af] at t
    exact t
  have h2 : vc * vc + va * va ≤ (vc * vc + va * va) + 2 * c * vc * va := by
    have t := int_add_le_add_left_af hterm (vc * vc + va * va)
    rw [int_add_zero_af] at t
    exact t
  exact int_lt_of_lt_of_le_af h1 h2

theorem ac75_right_angle_wall_strict {vw vc va : Int}
    (hpyth : vw * vw = vc * vc + va * va) (hva : (0 : Int) < va) :
    vc * vc < vw * vw := by
  rw [hpyth]
  have hvasq : (0 : Int) < va * va := int_mul_pos_af hva hva
  have t := int_add_lt_add_left_af hvasq (vc * vc)
  rw [int_add_zero_af] at t
  exact t

theorem ac75_obtuse_wall_strict_drop {vw vc va c : Int}
    (hcos : vw * vw = vc * vc + va * va + 2 * c * vc * va)
    (hvc : (0 : Int) < vc) (hva : (0 : Int) < va) (hc : (0 : Int) < c) :
    vc * vc + va * va < vw * vw := by
  rw [hcos]
  have hterm : (0 : Int) < 2 * c * vc * va :=
    int_mul_pos_af (int_mul_pos_af (int_mul_pos_af (by decide) hc) hvc) hva
  have t := int_add_lt_add_left_af hterm (vc * vc + va * va)
  rw [int_add_zero_af] at t
  exact t

theorem ac75_beam_reach_amplification_iff (p1 q1 p2 q2 : Int) :
    (p1 * q2 + p2 * q1 < q1 * q2 - p1 * p2) ↔
    (p1 * q2 + p2 * q1 + p1 * p2 < q1 * q2) := by
  constructor
  · intro h
    have h1 := int_add_lt_add_right_af h (p1 * p2)
    have hr : q1 * q2 - p1 * p2 + p1 * p2 = q1 * q2 :=
      zexpr_eq (env4 p1 q1 p2 q2)
        (e1 := Za (Zs (Zm (Zv 1) (Zv 3)) (Zm (Zv 0) (Zv 2))) (Zm (Zv 0) (Zv 2)))
        (e2 := Zm (Zv 1) (Zv 3)) rfl
    rw [hr] at h1
    exact h1
  · intro h
    have h1 := int_add_lt_add_right_af h (-(p1 * p2))
    have hl : (p1 * q2 + p2 * q1 + p1 * p2) + -(p1 * p2) = p1 * q2 + p2 * q1 :=
      zexpr_eq (env4 p1 q1 p2 q2)
        (e1 := Za (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) (Zm (Zv 0) (Zv 2))) (Zn (Zm (Zv 0) (Zv 2))))
        (e2 := Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) rfl
    rw [hl] at h1
    exact h1

theorem ac75_beam_reach_obstruction {p1 q1 p2 q2 : Int}
    (h : q1 * q2 ≤ p1 * q2 + p2 * q1 + p1 * p2) :
    q1 * q2 - p1 * p2 ≤ p1 * q2 + p2 * q1 := by
  have h1 := int_add_le_add_right_af h (-(p1 * p2))
  have hr : (p1 * q2 + p2 * q1 + p1 * p2) + -(p1 * p2) = p1 * q2 + p2 * q1 :=
    zexpr_eq (env4 p1 q1 p2 q2)
      (e1 := Za (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) (Zm (Zv 0) (Zv 2))) (Zn (Zm (Zv 0) (Zv 2))))
      (e2 := Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) rfl
  rw [hr] at h1
  exact h1

theorem ac75_beam_reach_below_optimal {p1 q1 p2 q2 : Int}
    (h : (0 : Int) < p1 * q2 + p2 * q1) :
    (q1 * q2 - p1 * p2) * (q1 * q2 - p1 * p2) <
    (q1 * q1 + p1 * p1) * (q2 * q2 + p2 * p2) := by
  rw [ac75_pythagorean_coupling_identity p1 q1 p2 q2]
  have hpos : (0 : Int) < (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) := int_mul_pos_af h h
  have t := int_add_lt_add_right_af hpos ((q1 * q2 - p1 * p2) * (q1 * q2 - p1 * p2))
  rw [int_zero_add_af] at t
  exact t

theorem ac75_linearized_amplification_iff {p1 q1 p2 q2 : Int}
    (h : p1 * q2 + p2 * q1 < q1 * q2) :
    (0 : Int) < q1 * q2 - (p1 * q2 + p2 * q1) :=
  int_sub_pos_of_lt_af h

theorem ac75_linearized_obstruction {p1 q1 p2 q2 : Int}
    (h : q1 * q2 ≤ p1 * q2 + p2 * q1) :
    q1 * q2 - (p1 * q2 + p2 * q1) ≤ (0 : Int) := by
  have h1 := int_add_le_add_right_af h (-(p1 * q2 + p2 * q1))
  rw [int_add_neg_self_af] at h1
  exact h1

theorem ac75_amgm_drag_product_identity (p1 q1 p2 q2 : Int) :
    (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) - 4 * p1 * p2 * q1 * q2 =
    (p1 * q2 - p2 * q1) * (p1 * q2 - p2 * q1) :=
  zexpr_eq (env4 p1 q1 p2 q2)
    (e1 := Zs (Zsq (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))))
              (Zm (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 2)) (Zv 1)) (Zv 3)))
    (e2 := Zsq (Zs (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1)))) rfl

theorem ac75_linearized_implies_subcritical_amgm {p1 q1 p2 q2 : Int}
    (hsum : p1 * q2 + p2 * q1 < q1 * q2) (hpos : (0 : Int) < p1 * q2 + p2 * q1)
    (hq : (0 : Int) < q1 * q2) :
    4 * p1 * p2 * q1 * q2 < (q1 * q2) * (q1 * q2) := by
  have ham : 4 * p1 * p2 * q1 * q2 ≤ (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) := by
    apply int_le_of_sub_nonneg_af
    rw [ac75_amgm_drag_product_identity p1 q1 p2 q2]
    exact int_sq_nonneg_af (p1 * q2 - p2 * q1)
  have hsq : (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1) < (q1 * q2) * (q1 * q2) :=
    int_lt_trans_af
      (int_mul_lt_mul_of_pos_left_af hpos hsum)
      (int_mul_lt_mul_of_pos_right_af hq hsum)
  exact int_lt_of_le_of_lt_af ham hsq

theorem ac75_gap_witness_three_fifths :
    (3 * 5 + 3 * 5 > 5 * 5) ∧
    (5 * 5 - 3 * 3 < 3 * 5 + 3 * 5) ∧
    (3 * 3 < 5 * 5) ∧
    ((5 * 5 + 3 * 3) * (5 * 5 + 3 * 3) * 15 * 15 = (3 * 5 + 3 * 5) * (3 * 5 + 3 * 5) * 17 * 17) := by
  decide

theorem ac75_witness_one_tenth_five_x :
    ((10 * 10 + 1 * 1) * (10 * 10 + 1 * 1) * 20 * 20 = (1 * 10 + 1 * 10) * (1 * 10 + 1 * 10) * 101 * 101) ∧
    ((10 * 10 - 1 * 1) * 20 = (1 * 10 + 1 * 10) * 99) ∧
    (101 > 5 * 20) := by
  decide

theorem ac75_witness_one_fifth_amp :
    ((5 * 5 + 1 * 1) * (5 * 5 + 1 * 1) * 5 * 5 = (1 * 5 + 1 * 5) * (1 * 5 + 1 * 5) * 13 * 13) ∧
    ((5 * 5 - 1 * 1) * 5 = (1 * 5 + 1 * 5) * 12) ∧
    (13 > 12) := by
  decide

theorem ac75_witness_wall_unity_blocked :
    (1 * 1 = 1 * 1) ∧
    ((1 * 1 + 1 * 1) * (1 * 1 + 1 * 1) = (1 * 1 + 1 * 1) * (1 * 1 + 1 * 1)) ∧
    ((1 * 1 - 1 * 1) = (0 : Int)) := by
  decide

theorem hydrofoil_drag_difference_identity (v cf cw cff ci : Int) :
    v * v * (cf * v * v + cw * v * v * v * v) - (cff * v * v * v * v + ci) =
    cw * (v * v * v * v * v * v) + (cf - cff) * (v * v * v * v) - ci :=
  zexpr_eq (env5 v cf cw cff ci)
    (e1 := Zs (Zm (Zm (Zv 0) (Zv 0))
                  (Za (Zm (Zm (Zv 1) (Zv 0)) (Zv 0))
                      (Zm (Zm (Zm (Zm (Zv 2) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0))))
              (Za (Zm (Zm (Zm (Zm (Zv 3) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 4)))
    (e2 := Zs (Za (Zm (Zv 2) (Zm (Zm (Zm (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0)))
                  (Zm (Zs (Zv 1) (Zv 3)) (Zm (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)) (Zv 0))))
              (Zv 4)) rfl

theorem hydrofoil_regime_escape_above_takeoff {v cf cw cff ci : Int}
    (hcf : cff ≤ cf) (htake : ci < cw * (v * v * v * v * v * v)) :
    cff * v * v * v * v + ci < v * v * (cf * v * v + cw * v * v * v * v) := by
  apply int_lt_of_sub_pos_af
  rw [hydrofoil_drag_difference_identity v cf cw cff ci]
  have hv2 : (0 : Int) ≤ v * v := int_sq_nonneg_af v
  have hv4 : (0 : Int) ≤ v * v * v * v := by
    have h1 : v * v * v * v = (v * v) * (v * v) := int_mul_assoc_af _ _ _
    rw [h1]
    exact int_mul_nonneg_af hv2 hv2
  have hterm : (0 : Int) ≤ (cf - cff) * (v * v * v * v) :=
    int_mul_nonneg_af (int_sub_nonneg_of_le_af hcf) hv4
  have hpos : (0 : Int) < cw * (v * v * v * v * v * v) - ci := int_sub_pos_of_lt_af htake
  have hsum : (0 : Int) < (cw * (v * v * v * v * v * v) - ci) + (cf - cff) * (v * v * v * v) := by
    have t := int_add_lt_add_of_lt_of_le_af hpos hterm
    rw [int_add_zero_af] at t
    exact t
  have heq : (cw * (v * v * v * v * v * v) - ci) + (cf - cff) * (v * v * v * v) =
      cw * (v * v * v * v * v * v) + (cf - cff) * (v * v * v * v) - ci :=
    zexpr_eq (env3 (cw * (v * v * v * v * v * v)) ci ((cf - cff) * (v * v * v * v)))
      (e1 := Za (Zs (Zv 0) (Zv 1)) (Zv 2))
      (e2 := Zs (Za (Zv 0) (Zv 2)) (Zv 1)) rfl
  rw [← heq]
  exact hsum

theorem hydrofoil_wave_wall_dominates_quadratic {v cw : Int} (hv : (2 : Int) ≤ v) (hcw : (0 : Int) < cw) :
    cw * (v * v) < cw * (v * v * v * v) := by
  have hvpos : (0 : Int) < v := int_lt_of_lt_of_le_af (by decide) hv
  have hv2pos : (0 : Int) < v * v := int_mul_pos_af hvpos hvpos
  have hv2gt1 : (1 : Int) < v * v := by
    have h1 : (2 : Int) * 2 ≤ v * v :=
      int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) hv)
        (int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hvpos) hv)
    exact int_lt_of_lt_of_le_af (by decide) h1
  have hlt : v * v < (v * v) * (v * v) := by
    have t := int_mul_lt_mul_of_pos_left_af hv2pos hv2gt1
    rw [int_mul_one_af] at t
    exact t
  have hassoc : (v * v) * (v * v) = v * v * v * v := (int_mul_assoc_af (v * v) v v).symm
  rw [hassoc] at hlt
  exact int_mul_lt_mul_of_pos_left_af hcw hlt

theorem hydrofoil_sub_takeoff_obstruction :
    (100 * 1 * 1 * (10 * 1 * 1 + 5 * 1 * 1 * 1 * 1) < 100 * (4 * 1 * 1 * 1 * 1 + 450)) := by
  decide

theorem hydrofoil_v10_hundred_x_escape :
    (100 * (4 * 10 * 10 * 10 * 10 + 450) < 10 * 10 * (10 * 10 * 10 + 5 * 10 * 10 * 10 * 10)) := by
  decide

/-! ## Section 2 (A2): Coprime Rotor-Stator Anti-Resonance, 2-Stage Quartic Isolation, & Impedance Matching -/

def DvdN (d n : Nat) : Prop := ∃ q : Nat, n = d * q

def CoprimeN (a b : Nat) : Prop := ∀ d : Nat, DvdN d a → DvdN d b → d = 1

def IsGcdN (a b g : Nat) : Prop :=
  DvdN g a ∧ DvdN g b ∧ ∀ d : Nat, DvdN d a → DvdN d b → DvdN d g

def IsLcmN (a b l : Nat) : Prop :=
  DvdN a l ∧ DvdN b l ∧ ∀ m : Nat, DvdN a m → DvdN b m → DvdN l m

theorem dvdn_refl (a : Nat) : DvdN a a := ⟨1, (Nat.mul_one a).symm⟩

theorem dvdn_zero (a : Nat) : DvdN a 0 := ⟨0, (Nat.mul_zero a).symm⟩

theorem dvdn_one_left (a : Nat) : DvdN 1 a := ⟨a, (Nat.one_mul a).symm⟩

theorem dvdn_trans {a b c : Nat} (h1 : DvdN a b) (h2 : DvdN b c) : DvdN a c := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨q1 * q2, nat_mul_assoc_af a q1 q2⟩

theorem dvdn_add {d a b : Nat} (h1 : DvdN d a) (h2 : DvdN d b) : DvdN d (a + b) := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨q1 + q2, (Nat.mul_add d q1 q2).symm⟩

theorem dvdn_sub {d a b : Nat} (hle : b ≤ a) (h1 : DvdN d a) (h2 : DvdN d b) : DvdN d (a - b) := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  cases d with
  | zero =>
      rw [Nat.zero_mul] at hq1 hq2
      rw [hq1, hq2]
      exact ⟨0, rfl⟩
  | succ d =>
      have hqle : q2 ≤ q1 := by
        cases nat_lt_or_ge_af q1 q2 with
        | inr hge => exact hge
        | inl hlt =>
            have hmul := nat_mul_lt_mul_left_af (Nat.succ_pos d) hlt
            rw [← hq1, ← hq2] at hmul
            exact False.elim (Nat.not_le_of_gt hmul hle)
      refine ⟨q1 - q2, ?_⟩
      have hadd : (d + 1) * (q1 - q2) + (d + 1) * q2 = (d + 1) * q1 := by
        rw [← Nat.mul_add, nat_sub_add_cancel_af hqle]
      have hsub : (a - b) + (d + 1) * q2 = (d + 1) * (q1 - q2) + (d + 1) * q2 := by
        rw [hadd, ← hq1, ← hq2, nat_sub_add_cancel_af hle]
      exact nat_add_right_cancel_af hsub

theorem dvdn_mul_right {d a : Nat} (h : DvdN d a) (k : Nat) : DvdN d (a * k) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨q * k, nat_mul_assoc_af d q k⟩

theorem dvdn_mul_left {d a : Nat} (h : DvdN d a) (k : Nat) : DvdN d (k * a) := by
  rw [Nat.mul_comm k a]
  exact dvdn_mul_right h k

theorem dvdn_antisymm {a b : Nat} (h1 : DvdN a b) (h2 : DvdN b a) : a = b := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  cases a with
  | zero =>
      rw [Nat.zero_mul] at hq1
      exact hq1.symm
  | succ a =>
      have hprod : (a + 1) * (q1 * q2) = (a + 1) * 1 := by
        rw [← nat_mul_assoc_af, ← hq1, ← hq2, Nat.mul_one]
      have hq : q1 * q2 = 1 := nat_mul_left_cancel_af (Nat.succ_pos a) hprod
      cases q1 with
      | zero => rw [Nat.zero_mul] at hq; cases hq
      | succ k1 =>
          cases k1 with
          | zero => rw [Nat.mul_one] at hq1; exact hq1.symm
          | succ k1' =>
              cases q2 with
              | zero => rw [Nat.mul_zero] at hq; cases hq
              | succ k2 =>
                  have hge : 2 ≤ (k1' + 2) * (k2 + 1) := by
                    have t := nat_mul_le_mul_left_af (k1' + 2) (Nat.succ_le_succ (Nat.zero_le k2))
                    rw [Nat.mul_one] at t
                    exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k1'))) t
                  rw [hq] at hge
                  exact False.elim (Nat.not_le_of_gt (by decide) hge)

theorem dvdn_le {d n : Nat} (hn : 0 < n) (h : DvdN d n) : d ≤ n := by
  rcases h with ⟨q, rfl⟩
  cases q with
  | zero =>
      rw [Nat.mul_zero] at hn
      exact False.elim (Nat.lt_irrefl 0 hn)
  | succ q =>
      have t := nat_mul_le_mul_left_af d (Nat.succ_le_succ (Nat.zero_le q))
      rw [Nat.mul_one] at t
      exact t

theorem bezout_exists_bounded :
    ∀ k a b : Nat, a + b ≤ k →
      ∃ g u v : Nat, IsGcdN a b g ∧ (a * u = b * v + g ∨ b * v = a * u + g) := by
  intro k
  induction k with
  | zero =>
      intro a b hle
      cases a with
      | succ a => exact False.elim (Nat.not_lt_zero (a + b) (by rw [Nat.succ_add] at hle; exact hle))
      | zero =>
          cases b with
          | succ b => exact False.elim (Nat.not_lt_zero b (by rw [Nat.zero_add] at hle; exact hle))
          | zero =>
              refine ⟨0, 0, 0, ⟨dvdn_refl 0, dvdn_refl 0, ?_⟩, Or.inl rfl⟩
              intro d hd _
              exact hd
  | succ k ih =>
      intro a b hle
      cases a with
      | zero =>
          refine ⟨b, 0, 1, ⟨dvdn_zero b, dvdn_refl b, ?_⟩, Or.inr ?_⟩
          · intro d _ hdb; exact hdb
          · rw [Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      | succ a =>
          cases b with
          | zero =>
              refine ⟨a + 1, 1, 0, ⟨dvdn_refl (a + 1), dvdn_zero (a + 1), ?_⟩, Or.inl ?_⟩
              · intro d hda _; exact hda
              · rw [Nat.mul_one, Nat.zero_mul, Nat.zero_add]
          | succ b =>
              cases nat_lt_or_ge_af (a + 1) (b + 1) with
              | inl hab =>
                  have hbound : (a + 1) + ((b + 1) - (a + 1)) ≤ k := by
                    rw [nat_add_sub_of_le_af (Nat.le_of_lt hab)]
                    have hlt : b + 1 < (a + 1) + (b + 1) := by
                      have t := nat_lt_add_both_af (Nat.succ_pos a) (Nat.le_refl (b + 1))
                      rw [Nat.zero_add] at t
                      exact t
                    exact Nat.le_of_succ_le_succ (Nat.le_trans hlt hle)
                  rcases ih (a + 1) ((b + 1) - (a + 1)) hbound with ⟨g, u, v, ⟨hga, hgb', hmax⟩, hbez⟩
                  have hgb : DvdN g (b + 1) := by
                    rw [← nat_add_sub_of_le_af (Nat.le_of_lt hab)]
                    exact dvdn_add hga hgb'
                  have hgcd : IsGcdN (a + 1) (b + 1) g := by
                    refine ⟨hga, hgb, ?_⟩
                    intro d hda hdb
                    exact hmax d hda (dvdn_sub (Nat.le_of_lt hab) hdb hda)
                  cases hbez with
                  | inl hlin =>
                      refine ⟨g, u + v, v, hgcd, Or.inl ?_⟩
                      have hsub : (b + 1) * v = (a + 1) * v + ((b + 1) - (a + 1)) * v := by
                        rw [← nat_add_mul_af, nat_add_sub_of_le_af (Nat.le_of_lt hab)]
                      rw [Nat.mul_add, hlin, hsub, Nat.add_comm ((a + 1) * v) (((b + 1) - (a + 1)) * v),
                          Nat.add_assoc (((b + 1) - (a + 1)) * v) g ((a + 1) * v),
                          Nat.add_comm g ((a + 1) * v),
                          ← Nat.add_assoc (((b + 1) - (a + 1)) * v) ((a + 1) * v) g]
                  | inr hlin =>
                      refine ⟨g, u + v, v, hgcd, Or.inr ?_⟩
                      have hsub : (b + 1) * v = (a + 1) * v + ((b + 1) - (a + 1)) * v := by
                        rw [← nat_add_mul_af, nat_add_sub_of_le_af (Nat.le_of_lt hab)]
                      rw [hsub, hlin, Nat.mul_add, Nat.add_comm ((a + 1) * u) ((a + 1) * v),
                          Nat.add_assoc ((a + 1) * v) ((a + 1) * u) g]
              | inr hba =>
                  have hbound : ((a + 1) - (b + 1)) + (b + 1) ≤ k := by
                    rw [nat_sub_add_cancel_af hba]
                    have hlt : a + 1 < (a + 1) + (b + 1) := by
                      rw [Nat.add_comm (a + 1) (b + 1)]
                      have t := nat_lt_add_both_af (Nat.succ_pos b) (Nat.le_refl (a + 1))
                      rw [Nat.zero_add] at t
                      exact t
                    exact Nat.le_of_succ_le_succ (Nat.le_trans hlt hle)
                  rcases ih ((a + 1) - (b + 1)) (b + 1) hbound with ⟨g, u, v, ⟨hga', hgb, hmax⟩, hbez⟩
                  have hga : DvdN g (a + 1) := by
                    rw [← nat_sub_add_cancel_af hba]
                    exact dvdn_add hga' hgb
                  have hgcd : IsGcdN (a + 1) (b + 1) g := by
                    refine ⟨hga, hgb, ?_⟩
                    intro d hda hdb
                    exact hmax d (dvdn_sub hba hda hdb) hdb
                  cases hbez with
                  | inl hlin =>
                      refine ⟨g, u, v + u, hgcd, Or.inl ?_⟩
                      have hsub : (a + 1) * u = ((a + 1) - (b + 1)) * u + (b + 1) * u := by
                        rw [← nat_add_mul_af, nat_sub_add_cancel_af hba]
                      rw [hsub, hlin, Nat.mul_add,
                          Nat.add_assoc ((b + 1) * v) g ((b + 1) * u),
                          Nat.add_comm g ((b + 1) * u),
                          ← Nat.add_assoc ((b + 1) * v) ((b + 1) * u) g]
                  | inr hlin =>
                      refine ⟨g, u, v + u, hgcd, Or.inr ?_⟩
                      have hsub : (a + 1) * u = ((a + 1) - (b + 1)) * u + (b + 1) * u := by
                        rw [← nat_add_mul_af, nat_sub_add_cancel_af hba]
                      rw [Nat.mul_add, hlin, hsub,
                          Nat.add_assoc (((a + 1) - (b + 1)) * u) g ((b + 1) * u),
                          Nat.add_comm g ((b + 1) * u),
                          ← Nat.add_assoc (((a + 1) - (b + 1)) * u) ((b + 1) * u) g]

theorem bezout_exists_all (a b : Nat) :
    ∃ g u v : Nat, IsGcdN a b g ∧ (a * u = b * v + g ∨ b * v = a * u + g) :=
  bezout_exists_bounded (a + b) a b (Nat.le_refl (a + b))

theorem isgcd_unique {a b g1 g2 : Nat} (h1 : IsGcdN a b g1) (h2 : IsGcdN a b g2) : g1 = g2 :=
  dvdn_antisymm (h2.2.2 g1 h1.1 h1.2.1) (h1.2.2 g2 h2.1 h2.2.1)

theorem islcm_unique {a b l1 l2 : Nat} (h1 : IsLcmN a b l1) (h2 : IsLcmN a b l2) : l1 = l2 :=
  dvdn_antisymm (h1.2.2 l2 h2.1 h2.2.1) (h2.2.2 l1 h1.1 h1.2.1)

theorem coprime_of_bezout_one {B V u v : Nat} (h : B * u = V * v + 1 ∨ V * v = B * u + 1) :
    CoprimeN B V := by
  intro d hdB hdV
  have hd1 : DvdN d 1 := by
    cases h with
    | inl h1 =>
        have hle : V * v ≤ B * u := by rw [h1]; exact Nat.le_succ (V * v)
        have hsub : B * u - V * v = 1 := by
          have hs : (B * u - V * v) + V * v = 1 + V * v := by
            rw [nat_sub_add_cancel_af hle, h1, Nat.add_comm (V * v) 1]
          exact nat_add_right_cancel_af hs
        rw [← hsub]
        exact dvdn_sub hle (dvdn_mul_right hdB u) (dvdn_mul_right hdV v)
    | inr h2 =>
        have hle : B * u ≤ V * v := by rw [h2]; exact Nat.le_succ (B * u)
        have hsub : V * v - B * u = 1 := by
          have hs : (V * v - B * u) + B * u = 1 + B * u := by
            rw [nat_sub_add_cancel_af hle, h2, Nat.add_comm (B * u) 1]
          exact nat_add_right_cancel_af hs
        rw [← hsub]
        exact dvdn_sub hle (dvdn_mul_right hdV v) (dvdn_mul_right hdB u)
  exact dvdn_antisymm hd1 (dvdn_one_left d)

theorem coprime_euclid_lemma {B V k : Nat} (hcop : CoprimeN B V) (hdvd : DvdN B (V * k)) :
    DvdN B k := by
  rcases bezout_exists_all B V with ⟨g, u, v, hg, hbez⟩
  have hg1 : g = 1 := hcop g hg.1 hg.2.1
  rw [hg1] at hbez
  cases hbez with
  | inl h1 =>
      have hm : B * (u * k) = (V * k) * v + k := by
        calc B * (u * k) = (B * u) * k := (nat_mul_assoc_af B u k).symm
          _ = (V * v + 1) * k := by rw [h1]
          _ = (V * v) * k + 1 * k := nat_add_mul_af (V * v) 1 k
          _ = (V * k) * v + k := by
              rw [Nat.one_mul, nat_mul_assoc_af V v k, Nat.mul_comm v k, ← nat_mul_assoc_af V k v]
      have hle : (V * k) * v ≤ B * (u * k) := by
        rw [hm]; exact Nat.le_add_right ((V * k) * v) k
      have hsub : B * (u * k) - (V * k) * v = k := by
        have hs : (B * (u * k) - (V * k) * v) + (V * k) * v = k + (V * k) * v := by
          rw [nat_sub_add_cancel_af hle, hm, Nat.add_comm ((V * k) * v) k]
        exact nat_add_right_cancel_af hs
      rw [← hsub]
      exact dvdn_sub hle ⟨u * k, rfl⟩ (dvdn_mul_right hdvd v)
  | inr h2 =>
      have hm : (V * k) * v = B * (u * k) + k := by
        calc (V * k) * v = (V * v) * k := by
              rw [nat_mul_assoc_af V k v, Nat.mul_comm k v, ← nat_mul_assoc_af V v k]
          _ = (B * u + 1) * k := by rw [h2]
          _ = (B * u) * k + 1 * k := nat_add_mul_af (B * u) 1 k
          _ = B * (u * k) + k := by rw [Nat.one_mul, nat_mul_assoc_af B u k]
      have hle : B * (u * k) ≤ (V * k) * v := by
        rw [hm]; exact Nat.le_add_right (B * (u * k)) k
      have hsub : (V * k) * v - B * (u * k) = k := by
        have hs : ((V * k) * v - B * (u * k)) + B * (u * k) = k + B * (u * k) := by
          rw [nat_sub_add_cancel_af hle, hm, Nat.add_comm (B * (u * k)) k]
        exact nat_add_right_cancel_af hs
      rw [← hsub]
      exact dvdn_sub hle (dvdn_mul_right hdvd v) ⟨u * k, rfl⟩

theorem coprime_lcm_eq_mul {B V : Nat} (hcop : CoprimeN B V) : IsLcmN B V (B * V) := by
  refine ⟨⟨V, rfl⟩, ⟨B, Nat.mul_comm B V⟩, ?_⟩
  intro m hdB hdV
  rcases hdV with ⟨k, rfl⟩
  have hBk : DvdN B k := coprime_euclid_lemma hcop hdB
  rcases hBk with ⟨q, rfl⟩
  exact ⟨q, by rw [Nat.mul_comm V (B * q), nat_mul_assoc_af B q V, Nat.mul_comm q V, ← nat_mul_assoc_af B V q]⟩

theorem gcd_mul_lcm_eq_mul {B V g l : Nat} (hB : 0 < B)
    (hg : IsGcdN B V g) (hl : IsLcmN B V l) : g * l = B * V := by
  rcases hg.1 with ⟨b, hBb⟩
  rcases hg.2.1 with ⟨v, hVv⟩
  have hgpos : 0 < g := by
    cases g with
    | zero => rw [Nat.zero_mul] at hBb; rw [hBb] at hB; exact False.elim (Nat.lt_irrefl 0 hB)
    | succ g => exact Nat.succ_pos g
  have hcop : CoprimeN b v := by
    intro d hdb hdv
    have hgdB : DvdN (g * d) B := by
      rcases hdb with ⟨q, rfl⟩
      exact ⟨q, by rw [hBb, nat_mul_assoc_af]⟩
    have hgdV : DvdN (g * d) V := by
      rcases hdv with ⟨q, rfl⟩
      exact ⟨q, by rw [hVv, nat_mul_assoc_af]⟩
    have hle := hg.2.2 (g * d) hgdB hgdV
    rcases hle with ⟨q, hq⟩
    have h1 : g * (d * q) = g * 1 := by rw [← nat_mul_assoc_af, ← hq, Nat.mul_one]
    have hdq : d * q = 1 := nat_mul_left_cancel_af hgpos h1
    exact dvdn_antisymm ⟨q, hdq.symm⟩ (dvdn_one_left d)
  have hlcm_bv : IsLcmN B V (g * (b * v)) := by
    refine ⟨⟨v, by rw [hBb, nat_mul_assoc_af]⟩,
            ⟨b, by rw [hVv, nat_mul_assoc_af, Nat.mul_comm v b]⟩, ?_⟩
    intro m hdB hdV
    have hgm : DvdN g m := dvdn_trans hg.1 hdB
    rcases hgm with ⟨m', rfl⟩
    have hbm : DvdN b m' := by
      rcases hdB with ⟨q, hq⟩
      rw [hBb, nat_mul_assoc_af] at hq
      exact ⟨q, nat_mul_left_cancel_af hgpos hq⟩
    have hvm : DvdN v m' := by
      rcases hdV with ⟨q, hq⟩
      rw [hVv, nat_mul_assoc_af] at hq
      exact ⟨q, nat_mul_left_cancel_af hgpos hq⟩
    have hbvm := (coprime_lcm_eq_mul hcop).2.2 m' hbm hvm
    rcases hbvm with ⟨q, rfl⟩
    exact ⟨q, (nat_mul_assoc_af g (b * v) q).symm⟩
  have hleq : l = g * (b * v) := islcm_unique hl hlcm_bv
  rw [hleq, hBb, hVv]
  calc g * (g * (b * v)) = (g * g) * (b * v) := (nat_mul_assoc_af g g (b * v)).symm
    _ = g * (b * (g * v)) := by
        rw [nat_mul_assoc_af g g (b * v), ← nat_mul_assoc_af g b v,
            Nat.mul_comm g b, nat_mul_assoc_af b g v]
    _ = (g * b) * (g * v) := (nat_mul_assoc_af g b (g * v)).symm

theorem synchronous_rotor_stator_gcd (B : Nat) : IsGcdN B B B :=
  ⟨dvdn_refl B, dvdn_refl B, fun _ hd _ => hd⟩

theorem synchronous_rotor_stator_lcm (B : Nat) : IsLcmN B B B :=
  ⟨dvdn_refl B, dvdn_refl B, fun _ hd _ => hd⟩

theorem coprime_beats_synchronous_period {B V : Nat} (hB : 2 ≤ B) (hV : 2 ≤ V) :
    B < B * V ∧ V < B * V := by
  have hBpos : 0 < B := Nat.lt_of_lt_of_le (by decide) hB
  have hVpos : 0 < V := Nat.lt_of_lt_of_le (by decide) hV
  have h1 : B < B * V := by
    have t := nat_mul_lt_mul_left_af hBpos (Nat.lt_of_lt_of_le (by decide : 1 < 2) hV)
    rw [Nat.mul_one] at t
    exact t
  have h2 : V < B * V := by
    have t := nat_mul_lt_mul_right_af hVpos (Nat.lt_of_lt_of_le (by decide : 1 < 2) hB)
    rw [Nat.one_mul] at t
    exact t
  exact ⟨h1, h2⟩

theorem coprime_impulse_power_reduction {B : Nat} (hB : 2 ≤ B) : 1 < B * B := by
  have h1 : 2 * 2 ≤ B * B :=
    Nat.le_trans (nat_mul_le_mul_left_af 2 hB) (nat_mul_le_mul_right_af B hB)
  exact Nat.lt_of_lt_of_le (by decide) h1

theorem shared_factor_not_coprime_obstruction {d B V : Nat} (hd : 2 ≤ d)
    (hdB : DvdN d B) (hdV : DvdN d V) : ¬ CoprimeN B V := by
  intro hcop
  have hd1 : d = 1 := hcop d hdB hdV
  rw [hd1] at hd
  exact Nat.not_le_of_gt (by decide) hd

theorem shared_factor_period_collapse {d B V g l : Nat} (hB : 0 < B)
    (hdB : DvdN d B) (hdV : DvdN d V) (hg : IsGcdN B V g) (hl : IsLcmN B V l) :
    d ≤ g ∧ d * l ≤ B * V := by
  have hgpos : 0 < g := by
    cases g with
    | zero =>
        rcases hg.1 with ⟨q, hq⟩
        rw [Nat.zero_mul] at hq
        rw [hq] at hB
        exact False.elim (Nat.lt_irrefl 0 hB)
    | succ g => exact Nat.succ_pos g
  have hdg : d ≤ g := dvdn_le hgpos (hg.2.2 d hdB hdV)
  have hprod : g * l = B * V := gcd_mul_lcm_eq_mul hB hg hl
  refine ⟨hdg, ?_⟩
  rw [← hprod]
  exact nat_mul_le_mul_right_af l hdg

theorem rotor_stator_witness_7_11_coprime :
    CoprimeN 7 11 ∧ IsLcmN 7 11 77 ∧ Nat.gcd 7 11 = 1 ∧ Nat.lcm 7 11 = 77 := by
  have hcop : CoprimeN 7 11 := coprime_of_bezout_one (u := 8) (v := 5) (Or.inl rfl)
  exact ⟨hcop, coprime_lcm_eq_mul hcop, by decide, by decide⟩

theorem rotor_stator_witness_11_13_coprime :
    CoprimeN 11 13 ∧ IsLcmN 11 13 143 ∧ Nat.gcd 11 13 = 1 ∧ Nat.lcm 11 13 = 143 := by
  have hcop : CoprimeN 11 13 := coprime_of_bezout_one (u := 6) (v := 5) (Or.inl rfl)
  exact ⟨hcop, coprime_lcm_eq_mul hcop, by decide, by decide⟩

theorem rotor_stator_witness_8_8_vs_8_12 :
    Nat.gcd 8 8 = 8 ∧ Nat.lcm 8 8 = 8 ∧ Nat.gcd 8 12 = 4 ∧ Nat.lcm 8 12 = 24 ∧ 24 < 8 * 12 := by
  decide

theorem raft_quartic_beats_quadratic {w : Int} (hw : (2 : Int) ≤ w) :
    w * w < w * w * w * w := by
  have hwpos : (0 : Int) < w := int_lt_of_lt_of_le_af (by decide) hw
  have hw2pos : (0 : Int) < w * w := int_mul_pos_af hwpos hwpos
  have hw2gt1 : (1 : Int) < w * w := by
    have h1 : (2 : Int) * 2 ≤ w * w :=
      int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) hw)
        (int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hwpos) hw)
    exact int_lt_of_lt_of_le_af (by decide) h1
  have hlt := int_mul_lt_mul_of_pos_left_af hw2pos hw2gt1
  rw [int_mul_one_af, ← int_mul_assoc_af] at hlt
  exact hlt

theorem raft_cascaded_two_stage_dominance {w : Int} (hw : (2 : Int) ≤ w) :
    (0 : Int) < w * w - 1 ∧ w * w - 1 < (w * w - 1) * (w * w - 1) := by
  have hwpos : (0 : Int) < w := int_lt_of_lt_of_le_af (by decide) hw
  have hw2ge4 : (4 : Int) ≤ w * w :=
    int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) hw)
      (int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hwpos) hw)
  have hge3 : (3 : Int) ≤ w * w - 1 := by
    have t := int_add_le_add_right_af hw2ge4 (-1)
    exact t
  have hpos : (0 : Int) < w * w - 1 := int_lt_of_lt_of_le_af (by decide) hge3
  have hgt1 : (1 : Int) < w * w - 1 := int_lt_of_lt_of_le_af (by decide) hge3
  have hlt := int_mul_lt_mul_of_pos_left_af hpos hgt1
  rw [int_mul_one_af] at hlt
  exact ⟨hpos, hlt⟩

theorem raft_coupled_2dof_high_freq_dominance {w : Int} (hw : (2 : Int) ≤ w) :
    (0 : Int) < w * w - 1 ∧ w * w - 1 < w * w * w * w - 3 * (w * w) + 1 := by
  have hwpos : (0 : Int) < w := int_lt_of_lt_of_le_af (by decide) hw
  have hw2ge4 : (4 : Int) ≤ w * w :=
    int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) hw)
      (int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hwpos) hw)
  have hpos : (0 : Int) < w * w - 1 := int_lt_of_lt_of_le_af (by decide) (int_add_le_add_right_af hw2ge4 (-1))
  refine ⟨hpos, ?_⟩
  apply int_lt_of_sub_pos_af
  have hdiff : (w * w * w * w - 3 * (w * w) + 1) - (w * w - 1) = (w * w) * (w * w - 4) + 2 :=
    zexpr_eq (env2 w 0)
      (e1 := Zs (Za (Zs (Zm (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)) (Zv 0)) (Zm (Zc 3) (Zsq (Zv 0)))) (Zc 1))
                (Zs (Zsq (Zv 0)) (Zc 1)))
      (e2 := Za (Zm (Zsq (Zv 0)) (Zs (Zsq (Zv 0)) (Zc 4))) (Zc 2)) rfl
  rw [hdiff]
  have hnn : (0 : Int) ≤ (w * w) * (w * w - 4) :=
    int_mul_nonneg_af (int_sq_nonneg_af w) (int_sub_nonneg_of_le_af hw2ge4)
  have t := int_add_lt_add_of_le_of_lt_af hnn (by decide : (0 : Int) < 2)
  rw [int_zero_add_af] at t
  exact t

theorem raft_coupled_2dof_resonance_obstruction :
    (64 * 64 + 625 - 3 * 64 * 25 = (-79 : Int)) ∧
    (79 * 12 < (64 - 25) * 25) := by
  decide

theorem impedance_reflection_zero_iff (z1 z2 : Int) : z2 - z1 = (0 : Int) ↔ z1 = z2 := by
  constructor
  · intro h
    exact (int_eq_zero_of_sub_eq_zero_af h).symm
  · intro h
    rw [h]
    exact int_sub_self_af z2

theorem impedance_energy_conservation (z1 z2 : Int) :
    (z2 - z1) * (z2 - z1) + 4 * z1 * z2 = (z1 + z2) * (z1 + z2) :=
  zexpr_eq (env2 z1 z2)
    (e1 := Za (Zsq (Zs (Zv 1) (Zv 0))) (Zm (Zm (Zc 4) (Zv 0)) (Zv 1)))
    (e2 := Zsq (Za (Zv 0) (Zv 1))) rfl

theorem impedance_mismatch_strict_reflection {z1 z2 : Int} (hne : z1 ≠ z2) :
    (0 : Int) < (z2 - z1) * (z2 - z1) := by
  apply int_sq_pos_of_ne_zero_af
  intro h0
  exact hne ((impedance_reflection_zero_iff z1 z2).mp h0)

theorem impedance_quarter_wave_match_identity {z1 zm z3 : Int} (h : zm * zm = z1 * z3) :
    zm * zm - z1 * z3 = (0 : Int) := by
  rw [h]
  exact int_sub_self_af (z1 * z3)

/-! ## Section 3 (A3): Planform Specular-Lobe Sparsification, PC-WSC Twin, & Quarter-Wave Cancellation -/

def sumE : List Int → Int
  | [] => 0
  | x :: xs => x + sumE xs

def repI : Nat → Int → List Int
  | 0, _ => []
  | n + 1, x => x :: repI n x

def AllNonNeg : List Int → Prop
  | [] => True
  | x :: xs => (0 : Int) ≤ x ∧ AllNonNeg xs

def AllBounded (M : Int) : List Int → Prop
  | [] => True
  | x :: xs => x ≤ M ∧ AllBounded M xs

def AllStrictLt (M : Int) : List Int → Prop
  | [] => True
  | x :: xs => x < M ∧ AllStrictLt M xs

theorem energy_sum_append (xs ys : List Int) : sumE (xs ++ ys) = sumE xs + sumE ys := by
  induction xs with
  | nil => exact (int_zero_add_af _).symm
  | cons x xs ih =>
      change x + sumE (xs ++ ys) = (x + sumE xs) + sumE ys
      rw [ih, int_add_assoc_af]

theorem energy_sum_nonneg {xs : List Int} (h : AllNonNeg xs) : (0 : Int) ≤ sumE xs := by
  induction xs with
  | nil => exact int_le_refl_af 0
  | cons x xs ih =>
      change (0 : Int) ≤ x + sumE xs
      have h1 := int_add_le_add_both_af h.1 (ih h.2)
      rw [int_zero_add_af] at h1
      exact h1

theorem energy_sum_zeros_zero (m : Nat) : sumE (repI m 0) = (0 : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (0 : Int) + sumE (repI m 0) = 0
      rw [ih, int_zero_add_af]

theorem energy_sum_uniform (n : Nat) (e : Int) : sumE (repI n e) = Int.ofNat n * e := by
  induction n with
  | zero =>
      change (0 : Int) = (0 : Int) * e
      exact (int_zero_mul_af e).symm
  | succ n ih =>
      change e + sumE (repI n e) = Int.ofNat (n + 1) * e
      rw [ih]
      have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hsucc, int_add_mul_af, int_one_mul_af, int_add_comm_af]

theorem planform_conservation_exact (k m : Nat) (s : Int) :
    sumE (repI k s ++ repI m 0) = Int.ofNat k * s ∧ sumE (repI m 0) = (0 : Int) := by
  rw [energy_sum_append, energy_sum_uniform, energy_sum_zeros_zero, int_add_zero_af]
  exact ⟨rfl, rfl⟩

theorem planform_strictly_beats_isotropic_on_protected {m : Nat} {e : Int}
    (hm : 0 < m) (he : (0 : Int) < e) :
    sumE (repI m 0) < sumE (repI m e) := by
  rw [energy_sum_zeros_zero, energy_sum_uniform]
  exact int_mul_pos_af (int_ofNat_lt_ofNat_af hm) he

theorem isotropic_all_bins_strictly_positive {n : Nat} {e : Int} (he : (0 : Int) < e) :
    ∀ x : Int, x ∈ repI n e → (0 : Int) < x := by
  induction n with
  | zero =>
      intro x hx
      cases hx
  | succ n ih =>
      intro x hx
      cases hx with
      | head => exact he
      | tail _ hmem => exact ih x hmem

theorem planform_specular_flash_conservation {k N : Nat} {s e : Int}
    (hk : 0 < k) (hklt : k < N) (he : (0 : Int) < e)
    (hcons : Int.ofNat k * s = Int.ofNat N * e) :
    e < s := by
  cases int_lt_or_ge_af e s with
  | inl hlt => exact hlt
  | inr hle =>
      have hkpos : (0 : Int) < Int.ofNat k := int_ofNat_lt_ofNat_af hk
      have h1 : Int.ofNat k * s ≤ Int.ofNat k * e :=
        int_mul_le_mul_of_nonneg_left_af (int_le_of_lt_af hkpos) hle
      have h2 : Int.ofNat k * e < Int.ofNat N * e :=
        int_mul_lt_mul_of_pos_right_af he (int_ofNat_lt_ofNat_af hklt)
      rw [hcons] at h1
      exact False.elim (int_lt_irrefl_af (Int.ofNat N * e) (int_lt_of_le_of_lt_af h1 h2))

theorem energy_max_at_least_mean {xs : List Int} {M : Int} (hb : AllBounded M xs) :
    sumE xs ≤ Int.ofNat xs.length * M := by
  induction xs with
  | nil =>
      change (0 : Int) ≤ (0 : Int) * M
      rw [int_zero_mul_af]
      exact int_le_refl_af 0
  | cons x xs ih =>
      change x + sumE xs ≤ Int.ofNat (xs.length + 1) * M
      have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
      rw [hsucc, int_add_mul_af, int_one_mul_af, int_add_comm_af (Int.ofNat xs.length * M) M]
      exact int_add_le_add_both_af hb.1 (ih hb.2)

theorem energy_pigeonhole_no_free_lunch {xs : List Int} {e : Int}
    (hne : 0 < xs.length) (hlt : AllStrictLt e xs) :
    sumE xs < Int.ofNat xs.length * e := by
  cases xs with
  | nil => exact False.elim (Nat.lt_irrefl 0 hne)
  | cons x xs =>
      change x + sumE xs < Int.ofNat (xs.length + 1) * e
      have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
      rw [hsucc, int_add_mul_af, int_one_mul_af, int_add_comm_af (Int.ofNat xs.length * e) e]
      have hrest : sumE xs ≤ Int.ofNat xs.length * e := by
        have hbd : ∀ ys : List Int, AllStrictLt e ys → AllBounded e ys := by
          intro ys
          induction ys with
          | nil => intro _; trivial
          | cons y ys ihy => intro hy; exact ⟨int_le_of_lt_af hy.1, ihy hy.2⟩
        exact energy_max_at_least_mean (hbd xs hlt.2)
      exact int_add_lt_add_of_lt_of_le_af hlt.1 hrest

def dot2 (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2
def normSq2 (u : Int × Int) : Int := u.1 * u.1 + u.2 * u.2
def add2 (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
def pNullAxis2 (d : Int × Int) : Int × Int := (0, d.2)

theorem pcwsc_orthogonal_projection_zero_leakage {u r : Int × Int} (horth : dot2 u r = (0 : Int)) :
    dot2 u r = (0 : Int) ∧ (dot2 u r) * (dot2 u r) = (0 : Int) := by
  rw [horth]
  exact ⟨rfl, rfl⟩

theorem pcwsc_orthogonal_projection_pythagoras {u r : Int × Int} (horth : dot2 u r = (0 : Int)) :
    normSq2 (add2 u r) = normSq2 u + normSq2 r := by
  have hid : (u.1 + r.1) * (u.1 + r.1) + (u.2 + r.2) * (u.2 + r.2) =
      (u.1 * u.1 + u.2 * u.2) + (r.1 * r.1 + r.2 * r.2) + 2 * (u.1 * r.1 + u.2 * r.2) :=
    zexpr_eq (env4 u.1 u.2 r.1 r.2)
      (e1 := Za (Zsq (Za (Zv 0) (Zv 2))) (Zsq (Za (Zv 1) (Zv 3))))
      (e2 := Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3))))
                (Zm (Zc 2) (Za (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3))))) rfl
  change (u.1 + r.1) * (u.1 + r.1) + (u.2 + r.2) * (u.2 + r.2) =
    (u.1 * u.1 + u.2 * u.2) + (r.1 * r.1 + r.2 * r.2)
  rw [hid]
  change (u.1 * u.1 + u.2 * u.2) + (r.1 * r.1 + r.2 * r.2) + 2 * dot2 u r = _
  rw [horth, int_mul_zero_af, int_add_zero_af]

theorem pcwsc_projector_idempotent_residual (a b : Int) :
    dot2 (1, 0) (pNullAxis2 (a, b)) = (0 : Int) ∧
    pNullAxis2 (pNullAxis2 (a, b)) = pNullAxis2 (a, b) ∧
    normSq2 (a, b) = a * a + normSq2 (pNullAxis2 (a, b)) := by
  refine ⟨?_, rfl, ?_⟩
  · change (1 : Int) * 0 + (0 : Int) * b = 0
    rw [int_mul_zero_af, int_zero_mul_af, int_zero_add_af]
  · change a * a + b * b = a * a + (0 * 0 + b * b)
    rw [int_zero_mul_af, int_zero_add_af]

theorem planform_witness_n16_k2 :
    sumE (repI 2 8 ++ repI 14 0) = (16 : Int) ∧
    sumE (repI 14 0) = (0 : Int) ∧
    sumE (repI 14 1) = (14 : Int) ∧
    (0 : Int) < 14 ∧ (1 : Int) < 8 := by
  decide

theorem quarter_wave_exact_cancellation (a b : Int) :
    add2 (a, b) (-a, -b) = (0, 0) := by
  change (a + -a, b + -b) = (0, 0)
  rw [int_add_neg_self_af, int_add_neg_self_af]

theorem quarter_wave_power_zero (a b : Int) :
    normSq2 (add2 (a, b) (-a, -b)) = (0 : Int) := by
  rw [quarter_wave_exact_cancellation a b]
  rfl

theorem quarter_wave_amplitude_mismatch_obstruction {a1 a2 : Int} (hne : a1 ≠ a2) :
    (0 : Int) < (a1 - a2) * (a1 - a2) := by
  apply int_sq_pos_of_ne_zero_af
  intro h0
  exact hne (int_eq_zero_of_sub_eq_zero_af h0)

theorem quarter_wave_cayley_unit_circle (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
    (q * q + p * p) * (q * q + p * p) :=
  zexpr_eq (env2 p q)
    (e1 := Za (Zsq (Zs (Zsq (Zv 1)) (Zsq (Zv 0)))) (Zsq (Zm (Zm (Zc 2) (Zv 0)) (Zv 1))))
    (e2 := Zsq (Za (Zsq (Zv 1)) (Zsq (Zv 0)))) rfl

theorem quarter_wave_detuning_residual_identity (p q : Int) :
    normSq2 (add2 (q * q + p * p, 0) (-(q * q - p * p), -(2 * p * q))) =
    4 * (p * p) * (q * q + p * p) :=
  zexpr_eq (env2 p q)
    (e1 := Za (Zsq (Za (Za (Zsq (Zv 1)) (Zsq (Zv 0))) (Zn (Zs (Zsq (Zv 1)) (Zsq (Zv 0))))))
              (Zsq (Za (Zc 0) (Zn (Zm (Zm (Zc 2) (Zv 0)) (Zv 1))))))
    (e2 := Zm (Zm (Zc 4) (Zsq (Zv 0))) (Za (Zsq (Zv 1)) (Zsq (Zv 0)))) rfl

theorem quarter_wave_detuning_strictly_positive_obstruction {p q : Int} (hp : p ≠ (0 : Int)) :
    (0 : Int) < normSq2 (add2 (q * q + p * p, 0) (-(q * q - p * p), -(2 * p * q))) := by
  rw [quarter_wave_detuning_residual_identity p q]
  have hp2 : (0 : Int) < p * p := int_sq_pos_of_ne_zero_af hp
  have hq2 : (0 : Int) ≤ q * q := int_sq_nonneg_af q
  have hsum : (0 : Int) < q * q + p * p := by
    have t := int_add_lt_add_of_le_of_lt_af hq2 hp2
    rw [int_zero_add_af] at t
    exact t
  exact int_mul_pos_af (int_mul_pos_af (by decide) hp2) hsum

theorem quarter_wave_even_harmonic_constructive_quadrupling (a b : Int) :
    normSq2 (add2 (a, b) (a, b)) = 4 * normSq2 (a, b) :=
  zexpr_eq (env2 a b)
    (e1 := Za (Zsq (Za (Zv 0) (Zv 0))) (Zsq (Za (Zv 1) (Zv 1))))
    (e2 := Zm (Zc 4) (Za (Zsq (Zv 0)) (Zsq (Zv 1)))) rfl

/-! ## Section 4 (A4): Fly-By-Wire Relaxed Static Stability, Aft-CG Trim Drag, & Bandwidth Cliffs -/

theorem fbw_closed_loop_stabilization_iff (p b k : Int) :
    p - b * k < (0 : Int) ↔ p < b * k := by
  constructor
  · intro h
    have h1 := int_add_lt_add_right_af h (b * k)
    have hl : p - b * k + b * k = p :=
      zexpr_eq (env3 p b k) (e1 := Za (Zs (Zv 0) (Zm (Zv 1) (Zv 2))) (Zm (Zv 1) (Zv 2))) (e2 := Zv 0) rfl
    rw [hl, int_zero_add_af] at h1
    exact h1
  · intro h
    have h1 := int_add_lt_add_right_af h (-(b * k))
    rw [int_add_neg_self_af] at h1
    exact h1

theorem fbw_unstable_plant_stabilized {p b k : Int} (hbk : p < b * k) :
    p - b * k < (0 : Int) :=
  (fbw_closed_loop_stabilization_iff p b k).mpr hbk

theorem fbw_insufficient_gain_obstruction {p b k : Int} (hle : b * k ≤ p) :
    (0 : Int) ≤ p - b * k :=
  int_sub_nonneg_of_le_af hle

theorem fbw_strictly_divergent_witness {p b k : Int} (hlt : b * k < p) :
    (0 : Int) < p - b * k :=
  int_sub_pos_of_lt_af hlt

theorem fbw_actuator_char_poly_identity (s p wa K : Int) :
    (s - p) * (s + wa) + K * wa = s * s + (wa - p) * s + (K - p) * wa :=
  zexpr_eq (env4 s p wa K)
    (e1 := Za (Zm (Zs (Zv 0) (Zv 1)) (Za (Zv 0) (Zv 2))) (Zm (Zv 3) (Zv 2)))
    (e2 := Za (Za (Zsq (Zv 0)) (Zm (Zs (Zv 2) (Zv 1)) (Zv 0))) (Zm (Zs (Zv 3) (Zv 1)) (Zv 2))) rfl

theorem fbw_actuator_hurwitz_both_required {p wa K : Int}
    (hp : (0 : Int) < p) (hwa : p < wa) (hK : p < K) :
    (0 : Int) < wa - p ∧ (0 : Int) < (K - p) * wa := by
  have hwapos : (0 : Int) < wa := int_lt_trans_af hp hwa
  exact ⟨int_sub_pos_of_lt_af hwa, int_mul_pos_af (int_sub_pos_of_lt_af hK) hwapos⟩

theorem fbw_actuator_bandwidth_cliff_obstruction {p wa : Int} (hwall : wa ≤ p) :
    ∀ K : Int, wa - p ≤ (0 : Int) ∧ (wa - p) * (K - K) = (0 : Int) := by
  intro K
  have hc1 : wa - p ≤ (0 : Int) := by
    have h1 := int_add_le_add_right_af hwall (-p)
    rw [int_add_neg_self_af] at h1
    exact h1
  refine ⟨hc1, ?_⟩
  rw [int_sub_self_af, int_mul_zero_af]

theorem fbw_actuator_trace_nonneg_when_slow {p wa : Int} (hwall : wa ≤ p) :
    (0 : Int) ≤ p - wa :=
  int_sub_nonneg_of_le_af hwall

theorem fbw_actuator_low_gain_cliff {p wa K : Int} (hwa : (0 : Int) < wa) (hK : K ≤ p) :
    (K - p) * wa ≤ (0 : Int) := by
  have h1 : (0 : Int) ≤ (p - K) * wa :=
    int_mul_nonneg_af (int_sub_nonneg_of_le_af hK) (int_le_of_lt_af hwa)
  have hneg : (K - p) * wa + (p - K) * wa = (0 : Int) :=
    zexpr_eq (env3 p wa K)
      (e1 := Za (Zm (Zs (Zv 2) (Zv 0)) (Zv 1)) (Zm (Zs (Zv 0) (Zv 2)) (Zv 1)))
      (e2 := Zc 0) rfl
  have h2 := int_add_le_add_left_af h1 ((K - p) * wa)
  rw [int_add_zero_af, hneg] at h2
  exact h2

theorem fbw_discrete_stabilization_iff (q m p b k : Int) :
    (-q < q + m * (p - b * k) ∧ q + m * (p - b * k) < q) ↔
    ((0 : Int) < m * (b * k - p) ∧ m * (b * k - p) < 2 * q) := by
  have e1 : q + m * (p - b * k) = q - m * (b * k - p) :=
    zexpr_eq (env5 q m p b k)
      (e1 := Za (Zv 0) (Zm (Zv 1) (Zs (Zv 2) (Zm (Zv 3) (Zv 4)))))
      (e2 := Zs (Zv 0) (Zm (Zv 1) (Zs (Zm (Zv 3) (Zv 4)) (Zv 2)))) rfl
  rw [e1]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h2 := int_sub_pos_of_lt_af h.2
      have hs : q - (q - m * (b * k - p)) = m * (b * k - p) :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Zs (Zv 0) (Zs (Zv 0) (Zv 1))) (e2 := Zv 1) rfl
      rw [hs] at h2
      exact h2
    · have h1 := int_add_lt_add_right_af h.1 (m * (b * k - p) + q)
      have hl : (-q) + (m * (b * k - p) + q) = m * (b * k - p) :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Za (Zn (Zv 0)) (Za (Zv 1) (Zv 0))) (e2 := Zv 1) rfl
      have hr : (q - m * (b * k - p)) + (m * (b * k - p) + q) = 2 * q :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Za (Zs (Zv 0) (Zv 1)) (Za (Zv 1) (Zv 0))) (e2 := Zm (Zc 2) (Zv 0)) rfl
      rw [hl, hr] at h1
      exact h1
  · intro h
    refine ⟨?_, ?_⟩
    · have h2 := int_add_lt_add_right_af h.2 (-(m * (b * k - p)) - q)
      have hl : m * (b * k - p) + (-(m * (b * k - p)) - q) = -q :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Za (Zv 1) (Zs (Zn (Zv 1)) (Zv 0))) (e2 := Zn (Zv 0)) rfl
      have hr : 2 * q + (-(m * (b * k - p)) - q) = q - m * (b * k - p) :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Za (Zm (Zc 2) (Zv 0)) (Zs (Zn (Zv 1)) (Zv 0))) (e2 := Zs (Zv 0) (Zv 1)) rfl
      rw [hl, hr] at h2
      exact h2
    · have h1 := int_add_lt_add_left_af h.1 (q - m * (b * k - p))
      have hr : (q - m * (b * k - p)) + m * (b * k - p) = q :=
        zexpr_eq (env2 q (m * (b * k - p)))
          (e1 := Za (Zs (Zv 0) (Zv 1)) (Zv 1)) (e2 := Zv 0) rfl
      rw [int_add_zero_af, hr] at h1
      exact h1

theorem fbw_discrete_overgain_cliff_obstruction {q m p b k : Int}
    (hover : 2 * q ≤ m * (b * k - p)) :
    q + m * (p - b * k) ≤ -q := by
  have h1 := int_add_le_add_right_af hover (-(m * (b * k - p)) - q)
  have hl : 2 * q + (-(m * (b * k - p)) - q) = q + m * (p - b * k) :=
    zexpr_eq (env5 q m p b k)
      (e1 := Za (Zm (Zc 2) (Zv 0)) (Zs (Zn (Zm (Zv 1) (Zs (Zm (Zv 3) (Zv 4)) (Zv 2)))) (Zv 0)))
      (e2 := Za (Zv 0) (Zm (Zv 1) (Zs (Zv 2) (Zm (Zv 3) (Zv 4))))) rfl
  have hr : m * (b * k - p) + (-(m * (b * k - p)) - q) = -q :=
    zexpr_eq (env2 q (m * (b * k - p)))
      (e1 := Za (Zv 1) (Zs (Zn (Zv 1)) (Zv 0))) (e2 := Zn (Zv 0)) rfl
  rw [hl, hr] at h1
  exact h1

theorem fbw_discrete_overgain_witness :
    ((2 : Int) + 1 * (1 - 1 * 6) = -3) ∧ ((-3 : Int) < -2) ∧ ((1 : Int) - 1 * 6 < 0) := by
  decide

theorem rss_pitch_moment_balance_stable {W Lw Lt : Int}
    (hbal : Lw + Lt = W) (hdown : Lt < (0 : Int)) :
    W < Lw := by
  rw [← hbal]
  have t := int_add_lt_add_left_af hdown Lw
  rw [int_add_zero_af] at t
  exact t

theorem rss_pitch_moment_balance_relaxed {W Lw Lt : Int}
    (hbal : Lw + Lt = W) (hup : (0 : Int) < Lt) :
    Lw < W := by
  rw [← hbal]
  have t := int_add_lt_add_left_af hup Lw
  rw [int_add_zero_af] at t
  exact t

theorem rss_denom_gap_identity (u v : Int) :
    (v + u) * (v + u) - (v - u) * (v - u) = 4 * u * v :=
  zexpr_eq (env2 u v)
    (e1 := Zs (Zsq (Za (Zv 1) (Zv 0))) (Zsq (Zs (Zv 1) (Zv 0))))
    (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zv 1)) rfl

theorem rss_trim_drag_diff_exact (u v alpha : Int) :
    (v * v + alpha * u * u) * ((v + u) * (v + u)) -
    (v * v + alpha * u * u) * ((v - u) * (v - u)) =
    4 * u * v * (v * v + alpha * u * u) :=
  zexpr_eq (env3 u v alpha)
    (e1 := Zs (Zm (Za (Zsq (Zv 1)) (Zm (Zm (Zv 2) (Zv 0)) (Zv 0))) (Zsq (Za (Zv 1) (Zv 0))))
              (Zm (Za (Zsq (Zv 1)) (Zm (Zm (Zv 2) (Zv 0)) (Zv 0))) (Zsq (Zs (Zv 1) (Zv 0)))))
    (e2 := Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 1)) (Za (Zsq (Zv 1)) (Zm (Zm (Zv 2) (Zv 0)) (Zv 0)))) rfl

theorem rss_trim_drag_strictly_beats_stable {u v alpha : Int}
    (hu : (0 : Int) < u) (hv : (0 : Int) < v) (halpha : (0 : Int) ≤ alpha) :
    (v * v + alpha * u * u) * ((v - u) * (v - u)) <
    (v * v + alpha * u * u) * ((v + u) * (v + u)) := by
  apply int_lt_of_sub_pos_af
  rw [rss_trim_drag_diff_exact u v alpha]
  have hnum : (0 : Int) < v * v + alpha * u * u := by
    have hv2 : (0 : Int) < v * v := int_mul_pos_af hv hv
    have hau2 : (0 : Int) ≤ alpha * u * u :=
      int_mul_nonneg_af (int_mul_nonneg_af halpha (int_le_of_lt_af hu)) (int_le_of_lt_af hu)
    have t := int_add_lt_add_of_lt_of_le_af hv2 hau2
    rw [int_add_zero_af] at t
    exact t
  exact int_mul_pos_af (int_mul_pos_af (int_mul_pos_af (by decide) hu) hv) hnum

theorem rss_trim_drag_beats_neutral_iff (u v alpha : Int) :
    (v * v + alpha * u * u < (v + u) * (v + u)) ↔
    ((alpha - 1) * u * u < 2 * u * v) := by
  have hdiff : (v + u) * (v + u) - (v * v + alpha * u * u) = 2 * u * v - (alpha - 1) * u * u :=
    zexpr_eq (env3 u v alpha)
      (e1 := Zs (Zsq (Za (Zv 1) (Zv 0))) (Za (Zsq (Zv 1)) (Zm (Zm (Zv 2) (Zv 0)) (Zv 0))))
      (e2 := Zs (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zm (Zm (Zs (Zv 2) (Zc 1)) (Zv 0)) (Zv 0))) rfl
  constructor
  · intro h
    apply int_lt_of_sub_pos_af
    rw [← hdiff]
    exact int_sub_pos_of_lt_af h
  · intro h
    apply int_lt_of_sub_pos_af
    rw [hdiff]
    exact int_sub_pos_of_lt_af h

theorem rss_trim_drag_unit_alpha_always_wins {u v : Int} (hu : (0 : Int) < u) (hv : (0 : Int) < v) :
    v * v + 1 * u * u < (v + u) * (v + u) := by
  apply (rss_trim_drag_beats_neutral_iff u v 1).mpr
  have h0 : ((1 : Int) - 1) * u * u = 0 := by
    rw [int_sub_self_af, int_zero_mul_af, int_zero_mul_af]
  rw [h0]
  exact int_mul_pos_af (int_mul_pos_af (by decide) hu) hv

theorem rss_over_relaxation_drag_obstruction {u v alpha : Int}
    (hgt : 2 * u * v < (alpha - 1) * u * u) :
    (v + u) * (v + u) < v * v + alpha * u * u := by
  apply int_lt_of_sub_pos_af
  have hdiff : (v * v + alpha * u * u) - (v + u) * (v + u) = (alpha - 1) * u * u - 2 * u * v :=
    zexpr_eq (env3 u v alpha)
      (e1 := Zs (Za (Zsq (Zv 1)) (Zm (Zm (Zv 2) (Zv 0)) (Zv 0))) (Zsq (Za (Zv 1) (Zv 0))))
      (e2 := Zs (Zm (Zm (Zs (Zv 2) (Zc 1)) (Zv 0)) (Zv 0)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 1))) rfl
  rw [hdiff]
  exact int_sub_pos_of_lt_af hgt

theorem rss_witness_r_one_fifth_exact_ratio :
    ((5 * 5 + 2 * 1 * 1) * (5 + 1) * (5 + 1) * 4 = (5 * 5 + 2 * 1 * 1) * (5 - 1) * (5 - 1) * 9) ∧
    (27 * 4 = 16 * 3 * 9 / 4) ∧
    ((5 + 1) * (5 + 1) * 4 = (5 - 1) * (5 - 1) * 9) := by
  decide

theorem rss_witness_over_relaxation_alpha5 :
    ((5 + 3) * (5 + 3) < 5 * 5 + 5 * 3 * 3) := by
  decide

/-! ## Section 5 (A5): Oswatitsch Multi-Shock 1/N^2 Cubic Loss & Whitcomb Area-Rule Curvature -/

theorem oswatitsch_cubic_exact_scaling (N d : Int) :
    (N * d) * (N * d) * (N * d) = (N * N) * (N * (d * d * d)) :=
  zexpr_eq (env2 N d)
    (e1 := Zm (Zm (Zm (Zv 0) (Zv 1)) (Zm (Zv 0) (Zv 1))) (Zm (Zv 0) (Zv 1)))
    (e2 := Zm (Zsq (Zv 0)) (Zm (Zv 0) (Zm (Zm (Zv 1) (Zv 1)) (Zv 1)))) rfl

theorem oswatitsch_cubic_strict_reduction {N d : Int} (hN : (2 : Int) ≤ N) (hd : (0 : Int) < d) :
    N * (d * d * d) < (N * d) * (N * d) * (N * d) := by
  rw [oswatitsch_cubic_exact_scaling N d]
  have hNpos : (0 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hN2gt1 : (1 : Int) < N * N := by
    have h1 : (2 : Int) * 2 ≤ N * N :=
      int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) hN)
        (int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hNpos) hN)
    exact int_lt_of_lt_of_le_af (by decide) h1
  have hterm : (0 : Int) < N * (d * d * d) :=
    int_mul_pos_af hNpos (int_mul_pos_af (int_mul_pos_af hd hd) hd)
  have t := int_mul_lt_mul_of_pos_right_af hterm hN2gt1
  rw [int_one_mul_af] at t
  exact t

theorem oswatitsch_quadratic_exact_scaling (N d : Int) :
    (N * d) * (N * d) = N * (N * (d * d)) :=
  zexpr_eq (env2 N d)
    (e1 := Zm (Zm (Zv 0) (Zv 1)) (Zm (Zv 0) (Zv 1)))
    (e2 := Zm (Zv 0) (Zm (Zv 0) (Zsq (Zv 1)))) rfl

theorem oswatitsch_quadratic_strict_reduction {N d : Int} (hN : (2 : Int) ≤ N) (hd : (0 : Int) < d) :
    N * (d * d) < (N * d) * (N * d) := by
  rw [oswatitsch_quadratic_exact_scaling N d]
  have hNpos : (0 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hNgt1 : (1 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hterm : (0 : Int) < N * (d * d) := int_mul_pos_af hNpos (int_mul_pos_af hd hd)
  have t := int_mul_lt_mul_of_pos_right_af hterm hNgt1
  rw [int_one_mul_af] at t
  exact t

theorem oswatitsch_cubic_beats_quadratic_gain {N : Int} (hN : (2 : Int) ≤ N) :
    N < N * N := by
  have hNpos : (0 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hNgt1 : (1 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have t := int_mul_lt_mul_of_pos_left_af hNpos hNgt1
  rw [int_mul_one_af] at t
  exact t

theorem oswatitsch_monotone_in_stages {N1 N2 Delta : Int}
    (h1 : (0 : Int) < N1) (hlt : N1 < N2) (hD : (0 : Int) < Delta) :
    (N1 * N1) * (Delta * Delta * Delta) < (N2 * N2) * (Delta * Delta * Delta) := by
  have h2 : (0 : Int) < N2 := int_lt_trans_af h1 hlt
  have hsq : N1 * N1 < N2 * N2 :=
    int_lt_trans_af (int_mul_lt_mul_of_pos_left_af h1 hlt) (int_mul_lt_mul_of_pos_right_af h2 hlt)
  have hD3 : (0 : Int) < Delta * Delta * Delta := int_mul_pos_af (int_mul_pos_af hD hD) hD
  exact int_mul_lt_mul_of_pos_right_af hD3 hsq

theorem oswatitsch_cubic_tangent_identity (x mu : Int) :
    x * x * x - mu * mu * mu - 3 * mu * mu * (x - mu) =
    (x - mu) * (x - mu) * (x + 2 * mu) :=
  zexpr_eq (env2 x mu)
    (e1 := Zs (Zs (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)) (Zm (Zm (Zv 1) (Zv 1)) (Zv 1)))
              (Zm (Zm (Zm (Zc 3) (Zv 1)) (Zv 1)) (Zs (Zv 0) (Zv 1))))
    (e2 := Zm (Zm (Zs (Zv 0) (Zv 1)) (Zs (Zv 0) (Zv 1))) (Za (Zv 0) (Zm (Zc 2) (Zv 1)))) rfl

theorem oswatitsch_cubic_tangent_nonneg {x mu : Int} (hx : (0 : Int) ≤ x) (hmu : (0 : Int) ≤ mu) :
    mu * mu * mu + 3 * mu * mu * (x - mu) ≤ x * x * x := by
  apply int_le_of_sub_nonneg_af
  have heq : x * x * x - (mu * mu * mu + 3 * mu * mu * (x - mu)) =
      x * x * x - mu * mu * mu - 3 * mu * mu * (x - mu) :=
    zexpr_eq (env3 (x * x * x) (mu * mu * mu) (3 * mu * mu * (x - mu)))
      (e1 := Zs (Zv 0) (Za (Zv 1) (Zv 2)))
      (e2 := Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) rfl
  rw [heq, oswatitsch_cubic_tangent_identity x mu]
  have h2mu : (0 : Int) ≤ 2 * mu := int_mul_nonneg_af (by decide) hmu
  have hsum : (0 : Int) ≤ x + 2 * mu := by
    have t := int_add_le_add_both_af hx h2mu
    rw [int_zero_add_af] at t
    exact t
  exact int_mul_nonneg_af (int_sq_nonneg_af (x - mu)) hsum

theorem oswatitsch_cubic_jensen_two_stage_identity (x y : Int) :
    4 * (x * x * x + y * y * y) - (x + y) * (x + y) * (x + y) =
    3 * (x + y) * ((x - y) * (x - y)) :=
  zexpr_eq (env2 x y)
    (e1 := Zs (Zm (Zc 4) (Za (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)) (Zm (Zm (Zv 1) (Zv 1)) (Zv 1))))
              (Zm (Zm (Za (Zv 0) (Zv 1)) (Za (Zv 0) (Zv 1))) (Za (Zv 0) (Zv 1))))
    (e2 := Zm (Zm (Zc 3) (Za (Zv 0) (Zv 1))) (Zsq (Zs (Zv 0) (Zv 1)))) rfl

theorem oswatitsch_unequal_split_strict_penalty {x y : Int}
    (hsum : (0 : Int) < x + y) (hne : x ≠ y) :
    (x + y) * (x + y) * (x + y) < 4 * (x * x * x + y * y * y) := by
  apply int_lt_of_sub_pos_af
  rw [oswatitsch_cubic_jensen_two_stage_identity x y]
  have hdiff : x - y ≠ (0 : Int) := by
    intro h0
    exact hne (int_eq_zero_of_sub_eq_zero_af h0)
  exact int_mul_pos_af (int_mul_pos_af (by decide) hsum) (int_sq_pos_of_ne_zero_af hdiff)

def sumSquares : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSquares xs

def sumCubes : List Int → Int
  | [] => 0
  | x :: xs => x * x * x + sumCubes xs

theorem oswatitsch_list_cubic_jensen_aux (mu : Int) (hmu : (0 : Int) ≤ mu) :
    ∀ xs : List Int, AllNonNeg xs →
      Int.ofNat xs.length * (mu * mu * mu) + 3 * mu * mu * (sumE xs - Int.ofNat xs.length * mu) ≤
      sumCubes xs := by
  intro xs
  induction xs with
  | nil =>
      intro _
      change (0 : Int) * (mu * mu * mu) + 3 * mu * mu * (0 - (0 : Int) * mu) ≤ 0
      have hz : (0 : Int) * (mu * mu * mu) + 3 * mu * mu * (0 - (0 : Int) * mu) = 0 :=
        zexpr_eq (env2 mu 0)
          (e1 := Za (Zm (Zc 0) (Zm (Zm (Zv 0) (Zv 0)) (Zv 0)))
                    (Zm (Zm (Zm (Zc 3) (Zv 0)) (Zv 0)) (Zs (Zc 0) (Zm (Zc 0) (Zv 0)))))
          (e2 := Zc 0) rfl
      rw [hz]
      exact int_le_refl_af 0
  | cons x xs ih =>
      intro hnn
      have h1 := oswatitsch_cubic_tangent_nonneg hnn.1 hmu
      have h2 := ih hnn.2
      have hsum := int_add_le_add_both_af h1 h2
      have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
      change Int.ofNat (xs.length + 1) * (mu * mu * mu) +
        3 * mu * mu * (x + sumE xs - Int.ofNat (xs.length + 1) * mu) ≤ x * x * x + sumCubes xs
      rw [hsucc]
      have hlhs : (mu * mu * mu + 3 * mu * mu * (x - mu)) +
          (Int.ofNat xs.length * (mu * mu * mu) + 3 * mu * mu * (sumE xs - Int.ofNat xs.length * mu)) =
          (Int.ofNat xs.length + 1) * (mu * mu * mu) +
          3 * mu * mu * (x + sumE xs - (Int.ofNat xs.length + 1) * mu) :=
        zexpr_eq (env4 x mu (Int.ofNat xs.length) (sumE xs))
          (e1 := Za (Za (Zm (Zm (Zv 1) (Zv 1)) (Zv 1))
                        (Zm (Zm (Zm (Zc 3) (Zv 1)) (Zv 1)) (Zs (Zv 0) (Zv 1))))
                    (Za (Zm (Zv 2) (Zm (Zm (Zv 1) (Zv 1)) (Zv 1)))
                        (Zm (Zm (Zm (Zc 3) (Zv 1)) (Zv 1)) (Zs (Zv 3) (Zm (Zv 2) (Zv 1))))))
          (e2 := Za (Zm (Za (Zv 2) (Zc 1)) (Zm (Zm (Zv 1) (Zv 1)) (Zv 1)))
                    (Zm (Zm (Zm (Zc 3) (Zv 1)) (Zv 1))
                        (Zs (Za (Zv 0) (Zv 3)) (Zm (Za (Zv 2) (Zc 1)) (Zv 1))))) rfl
      rw [← hlhs]
      exact hsum

theorem oswatitsch_list_cubic_jensen {xs : List Int} {mu : Int}
    (hnn : AllNonNeg xs) (hmu : (0 : Int) ≤ mu)
    (hmean : sumE xs = Int.ofNat xs.length * mu) :
    Int.ofNat xs.length * (mu * mu * mu) ≤ sumCubes xs := by
  have h := oswatitsch_list_cubic_jensen_aux mu hmu xs hnn
  rw [hmean, int_sub_self_af, int_mul_zero_af, int_add_zero_af] at h
  exact h

theorem oswatitsch_list_quadratic_jensen_aux (mu : Int) :
    ∀ xs : List Int,
      Int.ofNat xs.length * (mu * mu) + 2 * mu * (sumE xs - Int.ofNat xs.length * mu) ≤
      sumSquares xs := by
  intro xs
  induction xs with
  | nil =>
      have hz : (0 : Int) * (mu * mu) + 2 * mu * (0 - (0 : Int) * mu) = 0 :=
        zexpr_eq (env2 mu 0)
          (e1 := Za (Zm (Zc 0) (Zsq (Zv 0)))
                    (Zm (Zm (Zc 2) (Zv 0)) (Zs (Zc 0) (Zm (Zc 0) (Zv 0)))))
          (e2 := Zc 0) rfl
      change (0 : Int) * (mu * mu) + 2 * mu * (0 - (0 : Int) * mu) ≤ 0
      rw [hz]
      exact int_le_refl_af 0
  | cons x xs ih =>
      have h1 : mu * mu + 2 * mu * (x - mu) ≤ x * x := by
        apply int_le_of_sub_nonneg_af
        have hid : x * x - (mu * mu + 2 * mu * (x - mu)) = (x - mu) * (x - mu) :=
          zexpr_eq (env2 x mu)
            (e1 := Zs (Zsq (Zv 0)) (Za (Zsq (Zv 1)) (Zm (Zm (Zc 2) (Zv 1)) (Zs (Zv 0) (Zv 1)))))
            (e2 := Zsq (Zs (Zv 0) (Zv 1))) rfl
        rw [hid]
        exact int_sq_nonneg_af (x - mu)
      have hsum := int_add_le_add_both_af h1 ih
      have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
      change Int.ofNat (xs.length + 1) * (mu * mu) +
        2 * mu * (x + sumE xs - Int.ofNat (xs.length + 1) * mu) ≤ x * x + sumSquares xs
      rw [hsucc]
      have hlhs : (mu * mu + 2 * mu * (x - mu)) +
          (Int.ofNat xs.length * (mu * mu) + 2 * mu * (sumE xs - Int.ofNat xs.length * mu)) =
          (Int.ofNat xs.length + 1) * (mu * mu) +
          2 * mu * (x + sumE xs - (Int.ofNat xs.length + 1) * mu) :=
        zexpr_eq (env4 x mu (Int.ofNat xs.length) (sumE xs))
          (e1 := Za (Za (Zsq (Zv 1)) (Zm (Zm (Zc 2) (Zv 1)) (Zs (Zv 0) (Zv 1))))
                    (Za (Zm (Zv 2) (Zsq (Zv 1)))
                        (Zm (Zm (Zc 2) (Zv 1)) (Zs (Zv 3) (Zm (Zv 2) (Zv 1))))))
          (e2 := Za (Zm (Za (Zv 2) (Zc 1)) (Zsq (Zv 1)))
                    (Zm (Zm (Zc 2) (Zv 1)) (Zs (Za (Zv 0) (Zv 3)) (Zm (Za (Zv 2) (Zc 1)) (Zv 1))))) rfl
      rw [← hlhs]
      exact hsum

theorem oswatitsch_list_quadratic_jensen {xs : List Int} {mu : Int}
    (hmean : sumE xs = Int.ofNat xs.length * mu) :
    Int.ofNat xs.length * (mu * mu) ≤ sumSquares xs := by
  have h := oswatitsch_list_quadratic_jensen_aux mu xs
  rw [hmean, int_sub_self_af, int_mul_zero_af, int_add_zero_af] at h
  exact h

theorem oswatitsch_fixed_overhead_degradation {N1 N2 D3 c0 : Int}
    (hover : D3 * (N2 * N2 - N1 * N1) < c0 * (N2 - N1) * (N1 * N1) * (N2 * N2)) :
    (D3 + c0 * N1 * (N1 * N1)) * (N2 * N2) < (D3 + c0 * N2 * (N2 * N2)) * (N1 * N1) := by
  apply int_lt_of_sub_pos_af
  have hid : (D3 + c0 * N2 * (N2 * N2)) * (N1 * N1) - (D3 + c0 * N1 * (N1 * N1)) * (N2 * N2) =
      c0 * (N2 - N1) * (N1 * N1) * (N2 * N2) - D3 * (N2 * N2 - N1 * N1) :=
    zexpr_eq (env4 N1 N2 D3 c0)
      (e1 := Zs (Zm (Za (Zv 2) (Zm (Zm (Zv 3) (Zv 1)) (Zsq (Zv 1)))) (Zsq (Zv 0)))
                (Zm (Za (Zv 2) (Zm (Zm (Zv 3) (Zv 0)) (Zsq (Zv 0)))) (Zsq (Zv 1))))
      (e2 := Zs (Zm (Zm (Zm (Zv 3) (Zs (Zv 1) (Zv 0))) (Zsq (Zv 0))) (Zsq (Zv 1)))
                (Zm (Zv 2) (Zs (Zsq (Zv 1)) (Zsq (Zv 0))))) rfl
  rw [hid]
  exact int_sub_pos_of_lt_af hover

theorem oswatitsch_witness_overhead_n16_worse_than_n6 :
    ((100 + 6 * 36) * 256 < (100 + 16 * 256) * 36) := by
  decide

theorem oswatitsch_witness_skew_3_1 :
    (2 * 2 * 2 + 2 * 2 * 2 = (16 : Int)) ∧
    (3 * 3 * 3 + 1 * 1 * 1 = (28 : Int)) ∧
    ((16 : Int) * 7 = 28 * 4) ∧ ((16 : Int) < 28) := by
  decide

def curvatureEnergy : List Int → Int
  | [] => 0
  | [_] => 0
  | [_, _] => 0
  | a :: b :: c :: rest =>
      let d2 := c - 2 * b + a
      d2 * d2 + curvatureEnergy (b :: c :: rest)

def affineList (a d : Int) : Nat → List Int
  | 0 => []
  | n + 1 => a :: affineList (a + d) d n

def zipAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

def zipSub : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x - y) :: zipSub xs ys

theorem whitcomb_curvature_nonneg (xs : List Int) : (0 : Int) ≤ curvatureEnergy xs := by
  induction xs with
  | nil => exact int_le_refl_af 0
  | cons a rest ih =>
      cases rest with
      | nil => exact int_le_refl_af 0
      | cons b rest2 =>
          cases rest2 with
          | nil => exact int_le_refl_af 0
          | cons c rest3 =>
              change (0 : Int) ≤ (c - 2 * b + a) * (c - 2 * b + a) + curvatureEnergy (b :: c :: rest3)
              have h1 := int_sq_nonneg_af (c - 2 * b + a)
              have hsum := int_add_le_add_both_af h1 ih
              rw [int_zero_add_af] at hsum
              exact hsum

theorem whitcomb_affine_second_diff_zero (a d : Int) :
    (a + d + d) - 2 * (a + d) + a = (0 : Int) :=
  zexpr_eq (env2 a d)
    (e1 := Za (Zs (Za (Za (Zv 0) (Zv 1)) (Zv 1)) (Zm (Zc 2) (Za (Zv 0) (Zv 1)))) (Zv 0))
    (e2 := Zc 0) rfl

theorem whitcomb_linear_list_zero_energy (n : Nat) :
    ∀ a d : Int, curvatureEnergy (affineList a d n) = (0 : Int) := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
      intro a d
      cases n with
      | zero => rfl
      | succ n1 =>
          cases n1 with
          | zero => rfl
          | succ n2 =>
              change ((a + d + d) - 2 * (a + d) + a) * ((a + d + d) - 2 * (a + d) + a) +
                curvatureEnergy (affineList (a + d) d (n2 + 2)) = 0
              rw [whitcomb_affine_second_diff_zero a d, int_zero_mul_af, int_zero_add_af]
              exact ih (a + d) d

theorem whitcomb_bump_stencil_energy (h : Int) :
    curvatureEnergy [0, 0, h, 0, 0] = 6 * (h * h) :=
  zexpr_eq (env2 h 0)
    (e1 := Za (Zsq (Za (Zs (Zv 0) (Zm (Zc 2) (Zc 0))) (Zc 0)))
              (Za (Zsq (Za (Zs (Zc 0) (Zm (Zc 2) (Zv 0))) (Zc 0)))
                  (Za (Zsq (Za (Zs (Zc 0) (Zm (Zc 2) (Zc 0))) (Zv 0))) (Zc 0))))
    (e2 := Zm (Zc 6) (Zsq (Zv 0))) rfl

theorem whitcomb_bump_strictly_positive {h : Int} (hne : h ≠ (0 : Int)) :
    (0 : Int) < curvatureEnergy [0, 0, h, 0, 0] := by
  rw [whitcomb_bump_stencil_energy h]
  exact int_mul_pos_af (by decide) (int_sq_pos_of_ne_zero_af hne)

theorem whitcomb_waisting_exact_cancellation (F W : List Int) (hlen : F.length = W.length) :
    zipAdd (zipSub F W) W = F := by
  induction F generalizing W with
  | nil =>
      cases W with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons f fs ih =>
      cases W with
      | nil => cases hlen
      | cons w ws =>
          change ((f - w) + w) :: zipAdd (zipSub fs ws) ws = f :: fs
          have h1 : (f - w) + w = f :=
            zexpr_eq (env2 f w) (e1 := Za (Zs (Zv 0) (Zv 1)) (Zv 1)) (e2 := Zv 0) rfl
          rw [h1, ih ws (Nat.succ.inj hlen)]

theorem whitcomb_witness_wing_bump_46_to_0 :
    curvatureEnergy [10, 12, 14, 16, 18, 20, 22] = (0 : Int) ∧
    curvatureEnergy (zipAdd [10, 12, 14, 16, 18, 20, 22] [0, 0, 2, 5, 2, 0, 0]) = (46 : Int) ∧
    curvatureEnergy (zipAdd (zipSub [10, 12, 14, 16, 18, 20, 22] [0, 0, 2, 5, 2, 0, 0])
                            [0, 0, 2, 5, 2, 0, 0]) = (0 : Int) := by
  decide

/-! ## Section 6 (A6): Single-Crystal Zero-Grain-Boundary Yield & AESA Coherent N^2 Beamforming -/

theorem single_crystal_zero_boundary_unity (a : Int) : intPow a 0 = (1 : Int) := rfl

theorem polycrystal_pow_strict_lt {a b : Int} (ha : (0 : Int) < a) (hab : a < b) :
    ∀ g : Nat, 0 < g → intPow a g < intPow b g := by
  intro g hg
  induction g with
  | zero => exact False.elim (Nat.lt_irrefl 0 hg)
  | succ g ih =>
      cases g with
      | zero =>
          change a * 1 < b * 1
          rw [int_mul_one_af, int_mul_one_af]
          exact hab
      | succ g' =>
          change a * intPow a (g' + 1) < b * intPow b (g' + 1)
          have hlt := ih (Nat.succ_pos g')
          have hbpos : (0 : Int) < b := int_lt_trans_af ha hab
          have hpowpos : (0 : Int) < intPow b (g' + 1) := intPow_pos_af hbpos (g' + 1)
          exact int_lt_trans_af
            (int_mul_lt_mul_of_pos_left_af ha hlt)
            (int_mul_lt_mul_of_pos_right_af hpowpos hab)

theorem polycrystal_strictly_decreasing_in_g {a b : Int} (ha : (0 : Int) < a) (hab : a < b) (g : Nat) :
    intPow a (g + 1) * intPow b g < intPow a g * intPow b (g + 1) := by
  have hb : (0 : Int) < b := int_lt_trans_af ha hab
  have h1 : intPow a (g + 1) * intPow b g = a * (intPow a g * intPow b g) := by
    change (a * intPow a g) * intPow b g = a * (intPow a g * intPow b g)
    exact int_mul_assoc_af a (intPow a g) (intPow b g)
  have h2 : intPow a g * intPow b (g + 1) = b * (intPow a g * intPow b g) := by
    change intPow a g * (b * intPow b g) = b * (intPow a g * intPow b g)
    rw [← int_mul_assoc_af, int_mul_comm_af (intPow a g) b, int_mul_assoc_af]
  rw [h1, h2]
  exact int_mul_lt_mul_of_pos_right_af (int_mul_pos_af (intPow_pos_af ha g) (intPow_pos_af hb g)) hab

theorem polycrystal_bernoulli_lower_bound {v u : Int} (hv : (0 : Int) ≤ v) (hu : (0 : Int) ≤ u) :
    ∀ g : Nat, intPow v g + Int.ofNat g * u * intPow v (g - 1) ≤ intPow (v + u) g := by
  intro g
  induction g with
  | zero =>
      change (1 : Int) + (0 : Int) * u * 1 ≤ 1
      rw [int_zero_mul_af, int_zero_mul_af, int_add_zero_af]
      exact int_le_refl_af 1
  | succ g ih =>
      cases g with
      | zero =>
          change v * 1 + (1 : Int) * u * 1 ≤ (v + u) * 1
          rw [int_mul_one_af, int_one_mul_af, int_mul_one_af, int_mul_one_af]
          exact int_le_refl_af (v + u)
      | succ k =>
          have hvu : (0 : Int) ≤ v + u := by
            have t := int_add_le_add_both_af hv hu
            rw [int_zero_add_af] at t
            exact t
          have hm := int_mul_le_mul_of_nonneg_left_af hvu ih
          change intPow v (k + 2) + Int.ofNat (k + 2) * u * intPow v (k + 1) ≤
            (v + u) * intPow (v + u) (k + 1)
          have hstep : intPow v (k + 2) + Int.ofNat (k + 2) * u * intPow v (k + 1) ≤
              (v + u) * (intPow v (k + 1) + Int.ofNat (k + 1) * u * intPow v k) := by
            apply int_le_of_sub_nonneg_af
            have hexp : (v + u) * (v * intPow v k + Int.ofNat (k + 1) * u * intPow v k) -
                (v * (v * intPow v k) + (Int.ofNat (k + 1) + 1) * u * (v * intPow v k)) =
                Int.ofNat (k + 1) * (u * u) * intPow v k :=
              zexpr_eq (env4 v u (Int.ofNat (k + 1)) (intPow v k))
                (e1 := Zs (Zm (Za (Zv 0) (Zv 1))
                              (Za (Zm (Zv 0) (Zv 3)) (Zm (Zm (Zv 2) (Zv 1)) (Zv 3))))
                          (Za (Zm (Zv 0) (Zm (Zv 0) (Zv 3)))
                              (Zm (Zm (Za (Zv 2) (Zc 1)) (Zv 1)) (Zm (Zv 0) (Zv 3)))))
                (e2 := Zm (Zm (Zv 2) (Zsq (Zv 1))) (Zv 3)) rfl
            have hpowk : (0 : Int) ≤ intPow v k := by
              clear ih hm hexp
              induction k with
              | zero => exact (by decide : (0 : Int) ≤ 1)
              | succ m ihm => exact int_mul_nonneg_af hv ihm
            have hsucc2 : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := rfl
            change (v + u) * (v * intPow v k + Int.ofNat (k + 1) * u * intPow v k) -
              (v * (v * intPow v k) + Int.ofNat (k + 2) * u * (v * intPow v k)) ≥ 0
            rw [hsucc2, hexp]
            exact int_mul_nonneg_af
              (int_mul_nonneg_af (int_ofNat_le_ofNat_af (Nat.zero_le (k + 1))) (int_sq_nonneg_af u))
              hpowk
          exact int_le_trans_af hstep hm

theorem polycrystal_diff_sq_le_sq {v u : Int} (hv : (0 : Int) ≤ v) (hu : (0 : Int) ≤ u) :
    (v - u) * (v + u) ≤ v * v := by
  apply int_le_of_sub_nonneg_af
  have hid : v * v - (v - u) * (v + u) = u * u :=
    zexpr_eq (env2 v u)
      (e1 := Zs (Zsq (Zv 0)) (Zm (Zs (Zv 0) (Zv 1)) (Za (Zv 0) (Zv 1))))
      (e2 := Zsq (Zv 1)) rfl
  have _ := hv
  have _ := hu
  rw [hid]
  exact int_sq_nonneg_af u

theorem polycrystal_yield_upper_bound_inverse {v u : Int}
    (hu : (0 : Int) < u) (huv : u < v) (g : Nat) :
    intPow (v - u) g * intPow (v + u) g ≤ intPow (v * v) g := by
  have hv : (0 : Int) < v := int_lt_trans_af hu huv
  have hvmu : (0 : Int) ≤ v - u := int_sub_nonneg_of_le_af (int_le_of_lt_af huv)
  have hvpu : (0 : Int) ≤ v + u := int_le_of_lt_af (int_add_lt_add_of_lt_of_le_af hv (int_le_of_lt_af hu))
  have hbase : (v - u) * (v + u) ≤ v * v := polycrystal_diff_sq_le_sq (int_le_of_lt_af hv) (int_le_of_lt_af hu)
  induction g with
  | zero => exact int_le_refl_af 1
  | succ g ih =>
      change ((v - u) * intPow (v - u) g) * ((v + u) * intPow (v + u) g) ≤ (v * v) * intPow (v * v) g
      have hre : ((v - u) * intPow (v - u) g) * ((v + u) * intPow (v + u) g) =
          ((v - u) * (v + u)) * (intPow (v - u) g * intPow (v + u) g) :=
        zexpr_eq (env4 (v - u) (v + u) (intPow (v - u) g) (intPow (v + u) g))
          (e1 := Zm (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3)))
          (e2 := Zm (Zm (Zv 0) (Zv 1)) (Zm (Zv 2) (Zv 3))) rfl
      rw [hre]
      have hprodnn : (0 : Int) ≤ (v - u) * (v + u) := int_mul_nonneg_af hvmu hvpu
      have hvvnn : (0 : Int) ≤ intPow (v * v) g :=
        int_le_of_lt_af (intPow_pos_af (int_mul_pos_af hv hv) g)
      exact int_le_trans_af
        (int_mul_le_mul_of_nonneg_left_af hprodnn ih)
        (int_mul_le_mul_of_nonneg_right_af hvvnn hbase)

theorem single_crystal_witness_g2_and_g5 :
    (intPow 99 2 < intPow 100 2) ∧
    (intPow 99 5 < intPow 100 5) ∧
    (intPow 99 5 * 100 < intPow 99 4 * 100 * 100) := by
  decide

theorem aesa_coherent_power_exact (N a : Int) :
    (N * a) * (N * a) = N * (N * (a * a)) :=
  zexpr_eq (env2 N a)
    (e1 := Zsq (Zm (Zv 0) (Zv 1)))
    (e2 := Zm (Zv 0) (Zm (Zv 0) (Zsq (Zv 1)))) rfl

theorem aesa_coherent_strictly_beats_incoherent {N a : Int}
    (hN : (2 : Int) ≤ N) (ha : a ≠ (0 : Int)) :
    N * (a * a) < (N * a) * (N * a) := by
  rw [aesa_coherent_power_exact N a]
  have hNpos : (0 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hNgt1 : (1 : Int) < N := int_lt_of_lt_of_le_af (by decide) hN
  have hinc : (0 : Int) < N * (a * a) := int_mul_pos_af hNpos (int_sq_pos_of_ne_zero_af ha)
  have t := int_mul_lt_mul_of_pos_right_af hinc hNgt1
  rw [int_one_mul_af] at t
  exact t

theorem aesa_coherent_sum_list (n : Nat) (a : Int) :
    sumE (repI n a) * sumE (repI n a) = Int.ofNat n * sumSquares (repI n a) := by
  have hsq : ∀ k : Nat, sumSquares (repI k a) = Int.ofNat k * (a * a) := by
    intro k
    induction k with
    | zero =>
        change (0 : Int) = (0 : Int) * (a * a)
        exact (int_zero_mul_af (a * a)).symm
    | succ k ih =>
        change a * a + sumSquares (repI k a) = Int.ofNat (k + 1) * (a * a)
        rw [ih]
        have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [hs, int_add_mul_af, int_one_mul_af, int_add_comm_af]
  rw [energy_sum_uniform n a, hsq n, aesa_coherent_power_exact (Int.ofNat n) a]

theorem aesa_cauchy_schwarz_pair (a1 a2 c1 c2 : Int) :
    (a1 * c1 + a2 * c2) * (a1 * c1 + a2 * c2) + (a1 * c2 - a2 * c1) * (a1 * c2 - a2 * c1) =
    (a1 * a1 + a2 * a2) * (c1 * c1 + c2 * c2) :=
  zexpr_eq (env4 a1 a2 c1 c2)
    (e1 := Za (Zsq (Za (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3))))
              (Zsq (Zs (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 2)))))
    (e2 := Zm (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3)))) rfl

def dotL : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotL xs ys

theorem sumSquares_nonneg (xs : List Int) : (0 : Int) ≤ sumSquares xs := by
  induction xs with
  | nil => exact int_le_refl_af 0
  | cons x xs ih =>
      change (0 : Int) ≤ x * x + sumSquares xs
      have t := int_add_le_add_both_af (int_sq_nonneg_af x) ih
      rw [int_zero_add_af] at t
      exact t

theorem aesa_cs_step_nonneg (x y A B D : Int) (hA : (0 : Int) ≤ A) (hB : (0 : Int) ≤ B)
    (hD : D * D ≤ A * B) :
    (x * y + D) * (x * y + D) ≤ (x * x + A) * (y * y + B) := by
  -- Use (A * (x*y + D)^2) or directly expand:
  -- (x^2 + A)(y^2 + B) - (x*y + D)^2 = (x^2*B + y^2*A - 2*x*y*D) + (A*B - D^2)
  -- And A * (x^2*B + y^2*A - 2*x*y*D) = (A*y - D*x)^2 + x^2*(A*B - D^2) >= 0!
  -- Wait: for A = 0, D^2 <= 0 => D = 0, trivial! For A > 0, multiply by A > 0!
  cases int_lt_or_ge_af 0 A with
  | inl hApos =>
      have hmul : (0 : Int) ≤ A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) := by
        have hid : A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) =
            (A * y - D * x) * (A * y - D * x) + (x * x + A) * (A * B - D * D) :=
          zexpr_eq (env5 x y A B D)
            (e1 := Zm (Zv 2) (Zs (Zm (Za (Zsq (Zv 0)) (Zv 2)) (Za (Zsq (Zv 1)) (Zv 3)))
                                 (Zsq (Za (Zm (Zv 0) (Zv 1)) (Zv 4)))))
            (e2 := Za (Zsq (Zs (Zm (Zv 2) (Zv 1)) (Zm (Zv 4) (Zv 0))))
                      (Zm (Za (Zsq (Zv 0)) (Zv 2)) (Zs (Zm (Zv 2) (Zv 3)) (Zsq (Zv 4))))) rfl
        rw [hid]
        have h1 : (0 : Int) ≤ (A * y - D * x) * (A * y - D * x) := int_sq_nonneg_af (A * y - D * x)
        have hxA : (0 : Int) ≤ x * x + A := by
          have t := int_add_le_add_both_af (int_sq_nonneg_af x) hA
          rw [int_zero_add_af] at t
          exact t
        have h2 : (0 : Int) ≤ (x * x + A) * (A * B - D * D) :=
          int_mul_nonneg_af hxA (int_sub_nonneg_of_le_af hD)
        have t := int_add_le_add_both_af h1 h2
        rw [int_zero_add_af] at t
        exact t
      apply int_le_of_sub_nonneg_af
      cases int_lt_or_ge_af ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) 0 with
      | inr hge => exact hge
      | inl hlt =>
          have hneg : A * ((x * x + A) * (y * y + B) - (x * y + D) * (x * y + D)) < 0 := by
            have t := int_mul_lt_mul_of_pos_left_af hApos hlt
            rw [int_mul_zero_af] at t
            exact t
          exact False.elim (int_lt_irrefl_af 0 (int_lt_of_le_of_lt_af hmul hneg))
  | inr hAle0 =>
      have hA0 : A = 0 := int_le_antisymm_af hAle0 hA
      rw [hA0, int_zero_mul_af] at hD
      have hD0 : D = 0 := by
        cases int_lt_or_ge_af D 0 with
        | inl hlt =>
            have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt)
            exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hD))
        | inr hge =>
            cases int_lt_or_ge_af 0 D with
            | inl hpos =>
                have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hpos)
                exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hD))
            | inr hle => exact int_le_antisymm_af hle hge
      rw [hA0, hD0, int_add_zero_af, int_add_zero_af]
      apply int_le_of_sub_nonneg_af
      have hid : x * x * (y * y + B) - (x * y) * (x * y) = (x * x) * B :=
        zexpr_eq (env3 x y B)
          (e1 := Zs (Zm (Zsq (Zv 0)) (Za (Zsq (Zv 1)) (Zv 2))) (Zsq (Zm (Zv 0) (Zv 1))))
          (e2 := Zm (Zsq (Zv 0)) (Zv 2)) rfl
      rw [hid]
      exact int_mul_nonneg_af (int_sq_nonneg_af x) hB

theorem aesa_cauchy_schwarz_list (xs ys : List Int) (hlen : xs.length = ys.length) :
    dotL xs ys * dotL xs ys ≤ sumSquares xs * sumSquares ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact int_le_refl_af 0
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases ys with
      | nil => cases hlen
      | cons y ys =>
          change (x * y + dotL xs ys) * (x * y + dotL xs ys) ≤
            (x * x + sumSquares xs) * (y * y + sumSquares ys)
          exact aesa_cs_step_nonneg x y (sumSquares xs) (sumSquares ys) (dotL xs ys)
            (sumSquares_nonneg xs) (sumSquares_nonneg ys) (ih ys (Nat.succ.inj hlen))

def AllUnitSq : List Int → Prop
  | [] => True
  | c :: cs => c * c ≤ (1 : Int) ∧ AllUnitSq cs

theorem sumSquares_unit_bound {cs : List Int} (hu : AllUnitSq cs) :
    sumSquares cs ≤ Int.ofNat cs.length := by
  induction cs with
  | nil => exact int_le_refl_af 0
  | cons c cs ih =>
      change c * c + sumSquares cs ≤ Int.ofNat (cs.length + 1)
      have hsucc : Int.ofNat (cs.length + 1) = (1 : Int) + Int.ofNat cs.length := by
        have h1 : Int.ofNat (cs.length + 1) = Int.ofNat cs.length + 1 := rfl
        rw [h1, int_add_comm_af]
      rw [hsucc]
      exact int_add_le_add_both_af hu.1 (ih hu.2)

theorem aesa_phase_alignment_globally_optimal (a : Int) {cs : List Int} (hu : AllUnitSq cs) :
    dotL (repI cs.length a) cs * dotL (repI cs.length a) cs ≤
    (Int.ofNat cs.length * a) * (Int.ofNat cs.length * a) := by
  have hlen : (repI cs.length a).length = cs.length := by
    clear hu
    induction cs with
    | nil => rfl
    | cons _ ts ih => exact congrArg Nat.succ ih
  have hcs := aesa_cauchy_schwarz_list (repI cs.length a) cs hlen
  have hss : sumSquares (repI cs.length a) = Int.ofNat cs.length * (a * a) := by
    clear hu hlen hcs
    induction cs with
    | nil =>
        change (0 : Int) = (0 : Int) * (a * a)
        exact (int_zero_mul_af (a * a)).symm
    | cons _ ts ih =>
        change a * a + sumSquares (repI ts.length a) = Int.ofNat (ts.length + 1) * (a * a)
        rw [ih]
        have hs : Int.ofNat (ts.length + 1) = Int.ofNat ts.length + 1 := rfl
        rw [hs, int_add_mul_af, int_one_mul_af, int_add_comm_af]
  rw [hss] at hcs
  have hbd := sumSquares_unit_bound hu
  have hnn : (0 : Int) ≤ Int.ofNat cs.length * (a * a) :=
    int_mul_nonneg_af (int_ofNat_le_ofNat_af (Nat.zero_le cs.length)) (int_sq_nonneg_af a)
  have h2 := int_mul_le_mul_of_nonneg_left_af hnn hbd
  have heq : (Int.ofNat cs.length * (a * a)) * Int.ofNat cs.length =
      (Int.ofNat cs.length * a) * (Int.ofNat cs.length * a) :=
    zexpr_eq (env2 (Int.ofNat cs.length) a)
      (e1 := Zm (Zm (Zv 0) (Zsq (Zv 1))) (Zv 0))
      (e2 := Zsq (Zm (Zv 0) (Zv 1))) rfl
  rw [heq] at h2
  exact int_le_trans_af hcs h2

def alternatingSum : Nat → Int → Int
  | 0, _ => 0
  | m + 1, a => a + (-a) + alternatingSum m a

theorem aesa_null_steering_alternating_even (m : Nat) (a : Int) :
    alternatingSum m a = (0 : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change a + (-a) + alternatingSum m a = 0
      rw [int_add_neg_self_af, int_zero_add_af, ih]

def pmul (u v : Int × Int) : Int × Int := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def psub (u v : Int × Int) : Int × Int := (u.1 - v.1, u.2 - v.2)
def ppow (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => pmul z (ppow z n)

def geomSum (z : Int × Int) : Nat → Int × Int
  | 0 => (0, 0)
  | n + 1 => add2 (geomSum z n) (ppow z n)

theorem pmul_add_right (u v w : Int × Int) :
    pmul u (add2 v w) = add2 (pmul u v) (pmul u w) := by
  have h1 : u.1 * (v.1 + w.1) - u.2 * (v.2 + w.2) =
      (u.1 * v.1 - u.2 * v.2) + (u.1 * w.1 - u.2 * w.2) :=
    zexpr_eq (env6 u.1 u.2 v.1 v.2 w.1 w.2)
      (e1 := Zs (Zm (Zv 0) (Za (Zv 2) (Zv 4))) (Zm (Zv 1) (Za (Zv 3) (Zv 5))))
      (e2 := Za (Zs (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3)))
                (Zs (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5)))) rfl
  have h2 : u.1 * (v.2 + w.2) + u.2 * (v.1 + w.1) =
      (u.1 * v.2 + u.2 * v.1) + (u.1 * w.2 + u.2 * w.1) :=
    zexpr_eq (env6 u.1 u.2 v.1 v.2 w.1 w.2)
      (e1 := Za (Zm (Zv 0) (Za (Zv 3) (Zv 5))) (Zm (Zv 1) (Za (Zv 2) (Zv 4))))
      (e2 := Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 2)))
                (Za (Zm (Zv 0) (Zv 5)) (Zm (Zv 1) (Zv 4)))) rfl
  change (u.1 * (v.1 + w.1) - u.2 * (v.2 + w.2), u.1 * (v.2 + w.2) + u.2 * (v.1 + w.1)) =
    ((u.1 * v.1 - u.2 * v.2) + (u.1 * w.1 - u.2 * w.2),
     (u.1 * v.2 + u.2 * v.1) + (u.1 * w.2 + u.2 * w.1))
  rw [h1, h2]

theorem aesa_phasor_geometric_sum_identity (z : Int × Int) (n : Nat) :
    pmul (psub (1, 0) z) (geomSum z n) = psub (1, 0) (ppow z n) := by
  induction n with
  | zero =>
      change ((1 - z.1) * 0 - (0 - z.2) * 0, (1 - z.1) * 0 + (0 - z.2) * 0) = (1 - 1, 0 - 0)
      rw [int_mul_zero_af, int_mul_zero_af]
      rfl
  | succ n ih =>
      change pmul (psub (1, 0) z) (add2 (geomSum z n) (ppow z n)) = psub (1, 0) (pmul z (ppow z n))
      rw [pmul_add_right, ih]
      have h1 : (1 - (ppow z n).1) + ((1 - z.1) * (ppow z n).1 - (0 - z.2) * (ppow z n).2) =
          1 - (z.1 * (ppow z n).1 - z.2 * (ppow z n).2) :=
        zexpr_eq (env4 z.1 z.2 (ppow z n).1 (ppow z n).2)
          (e1 := Za (Zs (Zc 1) (Zv 2))
                    (Zs (Zm (Zs (Zc 1) (Zv 0)) (Zv 2)) (Zm (Zs (Zc 0) (Zv 1)) (Zv 3))))
          (e2 := Zs (Zc 1) (Zs (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3)))) rfl
      have h2 : (0 - (ppow z n).2) + ((1 - z.1) * (ppow z n).2 + (0 - z.2) * (ppow z n).1) =
          0 - (z.1 * (ppow z n).2 + z.2 * (ppow z n).1) :=
        zexpr_eq (env4 z.1 z.2 (ppow z n).1 (ppow z n).2)
          (e1 := Za (Zs (Zc 0) (Zv 3))
                    (Za (Zm (Zs (Zc 1) (Zv 0)) (Zv 3)) (Zm (Zs (Zc 0) (Zv 1)) (Zv 2))))
          (e2 := Zs (Zc 0) (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 2)))) rfl
      change ((1 - (ppow z n).1) + ((1 - z.1) * (ppow z n).1 - (0 - z.2) * (ppow z n).2),
              (0 - (ppow z n).2) + ((1 - z.1) * (ppow z n).2 + (0 - z.2) * (ppow z n).1)) =
        (1 - (z.1 * (ppow z n).1 - z.2 * (ppow z n).2),
         0 - (z.1 * (ppow z n).2 + z.2 * (ppow z n).1))
      rw [h1, h2]

theorem pmul_normSq (u v : Int × Int) :
    normSq2 (pmul u v) = normSq2 u * normSq2 v :=
  zexpr_eq (env4 u.1 u.2 v.1 v.2)
    (e1 := Za (Zsq (Zs (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3))))
              (Zsq (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 2)))))
    (e2 := Zm (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3)))) rfl

theorem aesa_null_steering_nth_root_of_unity {z : Int × Int} {n : Nat}
    (hroot : ppow z n = (1, 0)) (hne : z ≠ (1, 0)) :
    geomSum z n = (0, 0) := by
  have hgeom := aesa_phasor_geometric_sum_identity z n
  rw [hroot] at hgeom
  have hnorm : normSq2 (psub (1, 0) z) * normSq2 (geomSum z n) = (0 : Int) := by
    rw [← pmul_normSq, hgeom]
    rfl
  have hpos : (0 : Int) < normSq2 (psub (1, 0) z) := by
    cases int_lt_or_ge_af 0 (normSq2 (psub (1, 0) z)) with
    | inl hp => exact hp
    | inr hle =>
        have h1nn : (0 : Int) ≤ (1 - z.1) * (1 - z.1) := int_sq_nonneg_af (1 - z.1)
        have h2nn : (0 : Int) ≤ (0 - z.2) * (0 - z.2) := int_sq_nonneg_af (0 - z.2)
        have hz1 : 1 - z.1 = 0 := by
          cases int_lt_or_ge_af (1 - z.1) 0 with
          | inl hlt =>
              have hp := int_add_lt_add_of_lt_of_le_af (int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt)) h2nn
              rw [int_zero_add_af] at hp
              exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hle))
          | inr hge =>
              cases int_lt_or_ge_af 0 (1 - z.1) with
              | inl hlt =>
                  have hp := int_add_lt_add_of_lt_of_le_af (int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hlt)) h2nn
                  rw [int_zero_add_af] at hp
                  exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hle))
              | inr hle2 => exact int_le_antisymm_af hle2 hge
        have hz2 : 0 - z.2 = 0 := by
          cases int_lt_or_ge_af (0 - z.2) 0 with
          | inl hlt =>
              have hp := int_add_lt_add_of_le_of_lt_af h1nn (int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt))
              rw [int_zero_add_af] at hp
              exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hle))
          | inr hge =>
              cases int_lt_or_ge_af 0 (0 - z.2) with
              | inl hlt =>
                  have hp := int_add_lt_add_of_le_of_lt_af h1nn (int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hlt))
                  rw [int_zero_add_af] at hp
                  exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hp hle))
              | inr hle2 => exact int_le_antisymm_af hle2 hge
        have hzeq : z = (1, 0) := by
          cases z with
          | mk z1 z2 =>
              have e1 : z1 = 1 := (int_eq_zero_of_sub_eq_zero_af hz1).symm
              have e2 : z2 = 0 := (int_eq_zero_of_sub_eq_zero_af hz2).symm
              rw [e1, e2]
        exact False.elim (hne hzeq)
  have hgn0 : normSq2 (geomSum z n) = (0 : Int) := by
    have hgnn : (0 : Int) ≤ normSq2 (geomSum z n) := by
      have t := int_add_le_add_both_af (int_sq_nonneg_af (geomSum z n).1) (int_sq_nonneg_af (geomSum z n).2)
      rw [int_zero_add_af] at t
      exact t
    cases int_lt_or_ge_af 0 (normSq2 (geomSum z n)) with
    | inr hle => exact int_le_antisymm_af hle hgnn
    | inl hgp =>
        have hp := int_mul_pos_af hpos hgp
        rw [hnorm] at hp
        exact False.elim (int_lt_irrefl_af 0 hp)
  cases hg : geomSum z n with
  | mk gx gy =>
      rw [hg] at hgn0
      change gx * gx + gy * gy = 0 at hgn0
      have h1nn := int_sq_nonneg_af gx
      have h2nn := int_sq_nonneg_af gy
      have hgx : gx = 0 := by
        cases int_lt_or_ge_af gx 0 with
        | inl hlt =>
            have hp := int_add_lt_add_of_lt_of_le_af (int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt)) h2nn
            rw [int_zero_add_af] at hp
            rw [hgn0] at hp
            exact False.elim (int_lt_irrefl_af 0 hp)
        | inr hge =>
            cases int_lt_or_ge_af 0 gx with
            | inl hlt =>
                have hp := int_add_lt_add_of_lt_of_le_af (int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hlt)) h2nn
                rw [int_zero_add_af] at hp
                rw [hgn0] at hp
                exact False.elim (int_lt_irrefl_af 0 hp)
            | inr hle => exact int_le_antisymm_af hle hge
      have hgy : gy = 0 := by
        rw [hgx, int_zero_mul_af, int_zero_add_af] at hgn0
        cases int_lt_or_ge_af gy 0 with
        | inl hlt =>
            have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt)
            rw [hgn0] at hp
            exact False.elim (int_lt_irrefl_af 0 hp)
        | inr hge =>
            cases int_lt_or_ge_af 0 gy with
            | inl hlt =>
                have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hlt)
                rw [hgn0] at hp
                exact False.elim (int_lt_irrefl_af 0 hp)
            | inr hle => exact int_le_antisymm_af hle hge
      rw [hgx, hgy]

theorem aesa_quadrature_4_element_null :
    ppow (0, 1) 4 = (1, 0) ∧ geomSum (0, 1) 4 = (0, 0) := by
  decide

theorem aesa_nyquist_visible_span_bound {p p0 q : Int}
    (hp1 : -q ≤ p) (hp2 : p ≤ q) (h01 : -q ≤ p0) (h02 : p0 ≤ q) :
    -(2 * q) ≤ p - p0 ∧ p - p0 ≤ 2 * q := by
  refine ⟨?_, ?_⟩
  · have hneg : -q ≤ -p0 := by
      have t := int_add_le_add_right_af h02 (-p0 - q)
      have hl : p0 + (-p0 - q) = -q :=
        zexpr_eq (env2 p0 q) (e1 := Za (Zv 0) (Zs (Zn (Zv 0)) (Zv 1))) (e2 := Zn (Zv 1)) rfl
      have hr : q + (-p0 - q) = -p0 :=
        zexpr_eq (env2 p0 q) (e1 := Za (Zv 1) (Zs (Zn (Zv 0)) (Zv 1))) (e2 := Zn (Zv 0)) rfl
      rw [hl, hr] at t
      exact t
    have hsum := int_add_le_add_both_af hp1 hneg
    have hl : (-q) + (-q) = -(2 * q) :=
      zexpr_eq (env2 q 0) (e1 := Za (Zn (Zv 0)) (Zn (Zv 0))) (e2 := Zn (Zm (Zc 2) (Zv 0))) rfl
    rw [hl] at hsum
    exact hsum
  · have hneg : -p0 ≤ q := by
      have t := int_add_le_add_right_af h01 (-p0 + q)
      have hl : (-q) + (-p0 + q) = -p0 :=
        zexpr_eq (env2 p0 q) (e1 := Za (Zn (Zv 1)) (Za (Zn (Zv 0)) (Zv 1))) (e2 := Zn (Zv 0)) rfl
      have hr : p0 + (-p0 + q) = q :=
        zexpr_eq (env2 p0 q) (e1 := Za (Zv 0) (Za (Zn (Zv 0)) (Zv 1))) (e2 := Zv 1) rfl
      rw [hl, hr] at t
      exact t
    have hsum := int_add_le_add_both_af hp2 hneg
    have hr : q + q = 2 * q :=
      zexpr_eq (env2 q 0) (e1 := Za (Zv 0) (Zv 0)) (e2 := Zm (Zc 2) (Zv 0)) rfl
    rw [hr] at hsum
    exact hsum

theorem aesa_nyquist_no_grating_lobe {d lam q p p0 m : Int}
    (hd : (0 : Int) < d) (hlam : (0 : Int) < lam) (hq : (0 : Int) < q)
    (hnyq : 2 * d < lam) (hp1 : -q ≤ p) (hp2 : p ≤ q) (h01 : -q ≤ p0) (h02 : p0 ≤ q)
    (hm : m ≠ (0 : Int)) :
    d * (p - p0) ≠ m * lam * q := by
  have hspan := aesa_nyquist_visible_span_bound hp1 hp2 h01 h02
  have hub : d * (p - p0) < lam * q := by
    have h1 := int_mul_le_mul_of_nonneg_left_af (int_le_of_lt_af hd) hspan.2
    have h2 : d * (2 * q) = (2 * d) * q :=
      zexpr_eq (env2 d q) (e1 := Zm (Zv 0) (Zm (Zc 2) (Zv 1))) (e2 := Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) rfl
    rw [h2] at h1
    exact int_lt_of_le_of_lt_af h1 (int_mul_lt_mul_of_pos_right_af hq hnyq)
  have hlb : -(lam * q) < d * (p - p0) := by
    have h1 := int_mul_le_mul_of_nonneg_left_af (int_le_of_lt_af hd) hspan.1
    have h2 : d * -(2 * q) = -((2 * d) * q) :=
      zexpr_eq (env2 d q) (e1 := Zm (Zv 0) (Zn (Zm (Zc 2) (Zv 1)))) (e2 := Zn (Zm (Zm (Zc 2) (Zv 0)) (Zv 1))) rfl
    rw [h2] at h1
    have hlt : -(lam * q) < -((2 * d) * q) := by
      have t := int_mul_lt_mul_of_pos_right_af hq hnyq
      have t2 := int_add_lt_add_right_af t (-((2 * d) * q) - lam * q)
      have hl : (2 * d) * q + (-((2 * d) * q) - lam * q) = -(lam * q) :=
        zexpr_eq (env2 ((2 * d) * q) (lam * q))
          (e1 := Za (Zv 0) (Zs (Zn (Zv 0)) (Zv 1))) (e2 := Zn (Zv 1)) rfl
      have hr : lam * q + (-((2 * d) * q) - lam * q) = -((2 * d) * q) :=
        zexpr_eq (env2 ((2 * d) * q) (lam * q))
          (e1 := Za (Zv 1) (Zs (Zn (Zv 0)) (Zv 1))) (e2 := Zn (Zv 0)) rfl
      rw [hl, hr] at t2
      exact t2
    exact int_lt_of_lt_of_le_af hlt h1
  intro heq
  have hlq : (0 : Int) < lam * q := int_mul_pos_af hlam hq
  cases int_lt_or_ge_af 0 m with
  | inl hmpos =>
      have hm1 : (1 : Int) ≤ m := hmpos
      have hge : lam * q ≤ m * lam * q := by
        have t := int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hlq) hm1
        rw [int_one_mul_af, ← int_mul_assoc_af] at t
        exact t
      rw [heq] at hub
      exact int_lt_irrefl_af (lam * q) (int_lt_of_le_of_lt_af hge hub)
  | inr hmle =>
      cases int_lt_or_ge_af m 0 with
      | inr hmge => exact hm (int_le_antisymm_af hmle hmge)
      | inl hmneg =>
          have hmle1 : m ≤ (-1 : Int) := by
            have h1 : m + 1 ≤ 0 := hmneg
            have t := int_add_le_add_right_af h1 (-1)
            have hl : m + 1 + (-1) = m :=
              zexpr_eq (env2 m 0) (e1 := Za (Za (Zv 0) (Zc 1)) (Zc (-1))) (e2 := Zv 0) rfl
            rw [hl, int_zero_add_af] at t
            exact t
          have hle : m * lam * q ≤ -(lam * q) := by
            have t := int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hlq) hmle1
            have hr : (-1 : Int) * (lam * q) = -(lam * q) := by
              rw [int_neg_mul_af, int_one_mul_af]
            rw [hr, ← int_mul_assoc_af] at t
            exact t
          rw [heq] at hlb
          exact int_lt_irrefl_af (-(lam * q)) (int_lt_of_lt_of_le_af hlb hle)

theorem aesa_grating_lobe_aliasing_witness :
    ((4 : Int) < 2 * 3) ∧ (3 < 4) ∧
    ((-3 : Int) ≤ -2) ∧ ((-2 : Int) ≤ 3) ∧
    ((-3 : Int) ≤ 2) ∧ ((2 : Int) ≤ 3) ∧
    ((3 : Int) * (-2 - 2) = (-1) * 4 * 3) := by
  decide

theorem aesa_grating_lobe_full_power_obstruction (n : Nat) :
    geomSum (1, 0) n = (Int.ofNat n, 0) ∧
    normSq2 (geomSum (1, 0) n) = Int.ofNat n * Int.ofNat n := by
  have h1 : geomSum (1, 0) n = (Int.ofNat n, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        have hpow : ∀ k : Nat, ppow (1, 0) k = (1, 0) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
              change pmul (1, 0) (ppow (1, 0) k) = (1, 0)
              rw [ihk]
              rfl
        change add2 (geomSum (1, 0) n) (ppow (1, 0) n) = (Int.ofNat (n + 1), 0)
        rw [ih, hpow n]
        rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  change Int.ofNat n * Int.ofNat n + 0 * 0 = Int.ofNat n * Int.ofNat n
  rw [int_zero_mul_af, int_add_zero_af]

theorem aesa_broadside_aliasing_witness :
    ((3 : Int) * (2 - 0) = 1 * 2 * 3) ∧
    ((3 : Int) * (-2 - 0) = (-1) * 2 * 3) ∧
    ((-3 : Int) ≤ -2) ∧ ((2 : Int) ≤ 3) := by
  decide

theorem aesa_coherent_witness_n16_n32 :
    ((16 : Int) * 16 = 256) ∧ ((32 : Int) * 32 = 1024) ∧
    (256 = 16 * 16) ∧ (1024 = 32 * 32) ∧ ((16 : Int) < 256) ∧ ((32 : Int) < 1024) := by
  decide

end AeroMaritimeOperators
