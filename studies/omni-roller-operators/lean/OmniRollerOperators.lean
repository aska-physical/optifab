/-
SPDX-License-Identifier: Apache-2.0
Omnidirectional wheel kinematics, nullspace preload and roller-bed contact constraints.
All proofs use only Init.
-/

namespace OmniRollerOperators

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


def env7 (x0 x1 x2 x3 x4 x5 x6 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | _ + 7 => 0

def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ + 8 => 0

def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | _ + 9 => 0

def env10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | _ + 10 => 0

theorem int_add_left_cancel_af {k a b : Int} (h : k + a = k + b) : a = b := by
  have h1 : (-k) + (k + a) = (-k) + (k + b) := congrArg (fun z => (-k) + z) h
  rw [← int_add_assoc_af, ← int_add_assoc_af, int_neg_add_self_af, int_zero_add_af, int_zero_add_af] at h1
  exact h1

theorem int_add_right_cancel_af {k a b : Int} (h : a + k = b + k) : a = b := by
  rw [int_add_comm_af a k, int_add_comm_af b k] at h
  exact int_add_left_cancel_af h

theorem int_eq_zero_of_sq_eq_zero_af {a : Int} (h : a * a = (0 : Int)) : a = (0 : Int) := by
  cases int_lt_or_ge_af a 0 with
  | inl hlt =>
      have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_neg_af hlt)
      rw [h] at hp
      exact False.elim (int_lt_irrefl_af 0 hp)
  | inr hge =>
      cases int_lt_or_ge_af 0 a with
      | inl hpos =>
          have hp := int_sq_pos_of_ne_zero_af (int_ne_zero_of_pos_af hpos)
          rw [h] at hp
          exact False.elim (int_lt_irrefl_af 0 hp)
      | inr hle => exact int_le_antisymm_af hle hge

theorem int_mul_ne_zero_af {a b : Int} (ha : a ≠ (0 : Int)) (hb : b ≠ (0 : Int)) : a * b ≠ (0 : Int) := by
  intro h
  have hsq : (a * a) * (b * b) = (a * b) * (a * b) :=
    zexpr_eq (env2 a b) (e1 := Zm (Zsq (Zv 0)) (Zsq (Zv 1))) (e2 := Zsq (Zm (Zv 0) (Zv 1))) rfl
  have hp : (0 : Int) < (a * a) * (b * b) :=
    int_mul_pos_af (int_sq_pos_of_ne_zero_af ha) (int_sq_pos_of_ne_zero_af hb)
  rw [hsq, h, int_zero_mul_af] at hp
  exact int_lt_irrefl_af 0 hp

theorem int_sq_le_sq_of_bounds_af {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) : x * x ≤ B * B := by
  have h1 : (0 : Int) ≤ B - x := int_sub_nonneg_of_le_af hhi
  have h2 : (0 : Int) ≤ B + x := by
    have t := int_sub_nonneg_of_le_af hlo
    have eq : x - (-B) = B + x := zexpr_eq (env2 x B) (e1 := Zs (Zv 0) (Zn (Zv 1))) (e2 := Za (Zv 1) (Zv 0)) rfl
    rw [eq] at t
    exact t
  have hprod : (0 : Int) ≤ (B - x) * (B + x) := int_mul_nonneg_af h1 h2
  have eq2 : (B - x) * (B + x) = B * B - x * x :=
    zexpr_eq (env2 B x) (e1 := Zm (Zs (Zv 0) (Zv 1)) (Za (Zv 0) (Zv 1))) (e2 := Zs (Zsq (Zv 0)) (Zsq (Zv 1))) rfl
  rw [eq2] at hprod
  exact int_le_of_sub_nonneg_af hprod

theorem int_sum_two_sq_nonneg_af (a b : Int) : (0 : Int) ≤ a * a + b * b :=
  int_add_le_add_both_af (int_sq_nonneg_af a) (int_sq_nonneg_af b)

theorem int_sum_two_sq_eq_zero_left_af {a b : Int} (h : a * a + b * b = (0 : Int)) : a = (0 : Int) := by
  have ha0 : (0 : Int) ≤ a * a := int_sq_nonneg_af a
  have hb0 : (0 : Int) ≤ b * b := int_sq_nonneg_af b
  have hale : a * a ≤ (0 : Int) := by
    have t := int_add_le_add_left_af hb0 (a * a)
    rw [int_add_zero_af, h] at t
    exact t
  exact int_eq_zero_of_sq_eq_zero_af (int_le_antisymm_af hale ha0)

theorem int_sum_two_sq_eq_zero_right_af {a b : Int} (h : a * a + b * b = (0 : Int)) : b = (0 : Int) := by
  rw [int_add_comm_af] at h
  exact int_sum_two_sq_eq_zero_left_af h

theorem int_le_of_mul_pos_le_af {k a b : Int} (hk : (0 : Int) < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases int_lt_or_ge_af b a with
  | inl hlt =>
      have hmul := int_mul_lt_mul_of_pos_left_af hk hlt
      exact False.elim (int_lt_irrefl_af (k * b) (int_lt_of_lt_of_le_af hmul h))
  | inr hle => exact hle

theorem int_eq_of_mul_pos_eq_af {k a b : Int} (hk : (0 : Int) < k) (h : k * a = k * b) : a = b := by
  have h1 : a ≤ b := int_le_of_mul_pos_le_af hk (by rw [h]; exact int_le_refl_af (k * b))
  have h2 : b ≤ a := int_le_of_mul_pos_le_af hk (by rw [h]; exact int_le_refl_af (k * b))
  exact int_le_antisymm_af h1 h2

theorem int_max2_ge_left_af (a b : Int) : a ≤ if a ≤ b then b else a := by
  split
  · next hle => exact hle
  · exact int_le_refl_af a

theorem int_max2_ge_right_af (a b : Int) : b ≤ if a ≤ b then b else a := by
  split
  · exact int_le_refl_af b
  · next hnot =>
      cases int_lt_or_ge_af b a with
      | inl hlt => exact int_le_of_lt_af hlt
      | inr hle => exact False.elim (hnot hle)

theorem int_max2_le_of_le_af {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : (if a ≤ b then b else a) ≤ c := by
  split
  · exact hb
  · exact ha

/-! ## Section 1 (R1): Non-Holonomic Pfaffian Wall vs Full-Rank Holonomic Span (3-Omni, Spherical Ballbot) -/

def pfaffianResidual (c s vx vy : Int) : Int := (-s) * vx + c * vy

def pfaffianLongitudinal (c s vx vy : Int) : Int := c * vx + s * vy

theorem r1_pfaffian_longitudinal_zero (c s : Int) :
    pfaffianResidual c s c s = (0 : Int) :=
  zexpr_eq (env2 c s)
    (e1 := Za (Zm (Zn (Zv 1)) (Zv 0)) (Zm (Zv 0) (Zv 1)))
    (e2 := Zc 0) rfl

theorem r1_pfaffian_scaled_longitudinal_zero (k c s : Int) :
    pfaffianResidual c s (k * c) (k * s) = (0 : Int) :=
  zexpr_eq (env3 k c s)
    (e1 := Za (Zm (Zn (Zv 2)) (Zm (Zv 0) (Zv 1))) (Zm (Zv 1) (Zm (Zv 0) (Zv 2))))
    (e2 := Zc 0) rfl

theorem r1_pfaffian_lateral_eq_norm_sq (c s : Int) :
    pfaffianResidual c s (-s) c = c * c + s * s :=
  zexpr_eq (env2 c s)
    (e1 := Za (Zm (Zn (Zv 1)) (Zn (Zv 1))) (Zm (Zv 0) (Zv 0)))
    (e2 := Za (Zsq (Zv 0)) (Zsq (Zv 1))) rfl

theorem r1_pfaffian_lateral_obstruction_pos_left {c s : Int} (hc : c ≠ (0 : Int)) :
    (0 : Int) < pfaffianResidual c s (-s) c := by
  rw [r1_pfaffian_lateral_eq_norm_sq c s]
  have h1 : (0 : Int) < c * c := int_sq_pos_of_ne_zero_af hc
  have h2 : (0 : Int) ≤ s * s := int_sq_nonneg_af s
  have t := int_add_lt_add_of_lt_of_le_af h1 h2
  rw [int_add_zero_af] at t
  exact t

theorem r1_pfaffian_lateral_obstruction_pos_right {c s : Int} (hs : s ≠ (0 : Int)) :
    (0 : Int) < pfaffianResidual c s (-s) c := by
  rw [r1_pfaffian_lateral_eq_norm_sq c s]
  have h1 : (0 : Int) ≤ c * c := int_sq_nonneg_af c
  have h2 : (0 : Int) < s * s := int_sq_pos_of_ne_zero_af hs
  have t := int_add_lt_add_of_le_of_lt_af h1 h2
  rw [int_add_zero_af] at t
  exact t

theorem r1_pfaffian_lateral_obstruction_ne_zero {c s : Int} (h : (0 : Int) < c * c + s * s) :
    pfaffianResidual c s (-s) c ≠ (0 : Int) := by
  rw [r1_pfaffian_lateral_eq_norm_sq c s]
  exact int_ne_zero_of_pos_af h

theorem r1_pfaffian_axis_aligned_lateral_blocked {vy : Int} (hvy : vy ≠ (0 : Int)) :
    pfaffianResidual 1 0 0 vy ≠ (0 : Int) := by
  have heq : pfaffianResidual 1 0 0 vy = vy :=
    zexpr_eq (env2 vy 0) (e1 := Za (Zm (Zn (Zc 0)) (Zc 0)) (Zm (Zc 1) (Zv 0))) (e2 := Zv 0) rfl
  rw [heq]
  exact hvy

theorem r1_pfaffian_pythagorean_345_witness :
    pfaffianResidual 3 4 (-4) 3 = (25 : Int) ∧ pfaffianResidual 3 4 3 4 = (0 : Int) :=
  And.intro (by decide) (by decide)

theorem r1_pfaffian_pythagorean_51213_witness :
    pfaffianResidual 5 12 (-12) 5 = (169 : Int) ∧ pfaffianResidual 5 12 5 12 = (0 : Int) :=
  And.intro (by decide) (by decide)

theorem r1_pfaffian_heading_frame_pythagoras (c s vx vy : Int) :
    pfaffianLongitudinal c s vx vy * pfaffianLongitudinal c s vx vy +
    pfaffianResidual c s vx vy * pfaffianResidual c s vx vy =
    (c * c + s * s) * (vx * vx + vy * vy) :=
  zexpr_eq (env4 c s vx vy)
    (e1 := Za (Zsq (Za (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3))))
              (Zsq (Za (Zm (Zn (Zv 1)) (Zv 2)) (Zm (Zv 0) (Zv 3)))))
    (e2 := Zm (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3)))) rfl

theorem r1_pfaffian_zero_forces_parallel_energy {c s vx vy : Int}
    (h : pfaffianResidual c s vx vy = (0 : Int)) :
    pfaffianLongitudinal c s vx vy * pfaffianLongitudinal c s vx vy =
    (c * c + s * s) * (vx * vx + vy * vy) := by
  have hp := r1_pfaffian_heading_frame_pythagoras c s vx vy
  rw [h, int_zero_mul_af, int_add_zero_af] at hp
  exact hp

theorem r1_two_arc_chord_lb_exact_law (R s : Int) :
    (4 * R * s) * (4 * R * s) = 4 * R * (4 * R * s * s) :=
  zexpr_eq (env2 R s)
    (e1 := Zsq (Zm (Zm (Zc 4) (Zv 0)) (Zv 1)))
    (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 1)) (Zv 1))) rfl

theorem r1_two_arc_chord_strictly_exceeds_lateral {R delta : Int}
    (hd : (0 : Int) < delta) (hsmall : delta < 4 * R) :
    delta * delta < 4 * R * delta :=
  int_mul_lt_mul_of_pos_right_af hd hsmall

theorem r1_two_arc_penalty_monotone_in_radius {R1 R2 delta : Int}
    (hR : R1 < R2) (hd : (0 : Int) < delta) :
    4 * R1 * delta < 4 * R2 * delta := by
  have h1 : 4 * R1 < 4 * R2 := int_mul_lt_mul_of_pos_left_af (by decide) hR
  exact int_mul_lt_mul_of_pos_right_af hd h1

theorem r1_two_arc_penalty_quarter_witness :
    (4 : Int) * 4 * 1 = 4 * 4 ∧ (1 : Int) * 1 < 4 * 4 * 1 :=
  And.intro (by decide) (by decide)

theorem r1_two_arc_penalty_256_witness :
    (4 : Int) * 256 * 1 = 32 * 32 ∧ (32 : Int) * 32 > 1 * 1 :=
  And.intro (by decide) (by decide)

theorem r1_lie_bracket_commutator_lower_bound {N kappa eps delta : Int}
    (hcov : delta ≤ N * kappa * eps * eps) :
    4 * delta ≤ (4 * N * eps) * (kappa * eps) := by
  have h1 : 4 * delta ≤ 4 * (N * kappa * eps * eps) :=
    int_mul_le_mul_of_nonneg_left_af (by decide) hcov
  have heq : 4 * (N * kappa * eps * eps) = (4 * N * eps) * (kappa * eps) :=
    zexpr_eq (env4 N kappa eps delta)
      (e1 := Zm (Zc 4) (Zm (Zm (Zm (Zv 0) (Zv 1)) (Zv 2)) (Zv 2)))
      (e2 := Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 2)) (Zm (Zv 1) (Zv 2))) rfl
  rw [heq] at h1
  exact h1

theorem r1_lie_bracket_strict_path_penalty {N kappa eps delta : Int}
    (hd : (0 : Int) < delta) (hke_pos : (0 : Int) < kappa * eps)
    (hke_small : kappa * eps < (4 : Int)) (hcov : delta ≤ N * kappa * eps * eps) :
    delta < 4 * N * eps := by
  have hlb := r1_lie_bracket_commutator_lower_bound hcov
  have hlt : delta * (kappa * eps) < delta * (4 : Int) :=
    int_mul_lt_mul_of_pos_left_af hd hke_small
  rw [int_mul_comm_af delta 4] at hlt
  have hlt2 : delta * (kappa * eps) < (4 * N * eps) * (kappa * eps) :=
    int_lt_of_lt_of_le_af hlt hlb
  cases int_lt_or_ge_af delta (4 * N * eps) with
  | inl h => exact h
  | inr hge =>
      have hcontra := int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af hke_pos) hge
      exact False.elim (int_lt_irrefl_af _ (int_lt_of_lt_of_le_af hlt2 hcontra))

/-! ### 3-Omni Swedish Wheel Exact Parametric & `Z[sqrt(3)]` Ring Holonomy -/

def omni3W1 (vy w : Int) : Int := 2 * vy + 2 * w
def omni3W2 (s vx vy w : Int) : Int := -s * vx - vy + 2 * w
def omni3W3 (s vx vy w : Int) : Int := s * vx - vy + 2 * w

def mat3Det (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)

theorem r1_omni3_det_exact (s : Int) :
    mat3Det 0 2 2 (-s) (-1) 2 s (-1) 2 = 12 * s :=
  zexpr_eq (env2 s 0)
    (e1 := Za (Zs (Zm (Zc 0) (Zs (Zm (Zc (-1)) (Zc 2)) (Zm (Zc 2) (Zc (-1)))))
                  (Zm (Zc 2) (Zs (Zm (Zn (Zv 0)) (Zc 2)) (Zm (Zc 2) (Zv 0)))))
              (Zm (Zc 2) (Zs (Zm (Zn (Zv 0)) (Zc (-1))) (Zm (Zc (-1)) (Zv 0)))))
    (e2 := Zm (Zc 12) (Zv 0)) rfl

theorem r1_omni3_det_ne_zero {s : Int} (hs : s ≠ (0 : Int)) :
    mat3Det 0 2 2 (-s) (-1) 2 s (-1) 2 ≠ (0 : Int) := by
  rw [r1_omni3_det_exact s]
  exact int_mul_ne_zero_af (by decide) hs

theorem r1_omni3_fwd_inv_vx (s vx vy w : Int) :
    omni3W3 s vx vy w - omni3W2 s vx vy w = 2 * s * vx :=
  zexpr_eq (env4 s vx vy w)
    (e1 := Zs (Za (Zs (Zm (Zv 0) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3)))
              (Za (Zs (Zm (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3))))
    (e2 := Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) rfl

theorem r1_omni3_fwd_inv_vy (s vx vy w : Int) :
    2 * omni3W1 vy w - omni3W2 s vx vy w - omni3W3 s vx vy w = 6 * vy :=
  zexpr_eq (env4 s vx vy w)
    (e1 := Zs (Zs (Zm (Zc 2) (Za (Zm (Zc 2) (Zv 2)) (Zm (Zc 2) (Zv 3))))
                  (Za (Zs (Zm (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3))))
              (Za (Zs (Zm (Zv 0) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3))))
    (e2 := Zm (Zc 6) (Zv 2)) rfl

theorem r1_omni3_fwd_inv_w (s vx vy w : Int) :
    omni3W1 vy w + omni3W2 s vx vy w + omni3W3 s vx vy w = 6 * w :=
  zexpr_eq (env4 s vx vy w)
    (e1 := Za (Za (Za (Zm (Zc 2) (Zv 2)) (Zm (Zc 2) (Zv 3)))
                  (Za (Zs (Zm (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3))))
              (Za (Zs (Zm (Zv 0) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3))))
    (e2 := Zm (Zc 6) (Zv 3)) rfl

theorem r1_omni3_inv_fwd_w1 (w1 w2 w3 : Int) :
    2 * (2 * w1 - w2 - w3) + 2 * (w1 + w2 + w3) = 6 * w1 :=
  zexpr_eq (env3 w1 w2 w3)
    (e1 := Za (Zm (Zc 2) (Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2)))
              (Zm (Zc 2) (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
    (e2 := Zm (Zc 6) (Zv 0)) rfl

theorem r1_omni3_inv_fwd_w2 (w1 w2 w3 : Int) :
    -3 * (w3 - w2) - (2 * w1 - w2 - w3) + 2 * (w1 + w2 + w3) = 6 * w2 :=
  zexpr_eq (env3 w1 w2 w3)
    (e1 := Za (Zs (Zm (Zc (-3)) (Zs (Zv 2) (Zv 1)))
                  (Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2)))
              (Zm (Zc 2) (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
    (e2 := Zm (Zc 6) (Zv 1)) rfl

theorem r1_omni3_inv_fwd_w3 (w1 w2 w3 : Int) :
    3 * (w3 - w2) - (2 * w1 - w2 - w3) + 2 * (w1 + w2 + w3) = 6 * w3 :=
  zexpr_eq (env3 w1 w2 w3)
    (e1 := Za (Zs (Zm (Zc 3) (Zs (Zv 2) (Zv 1)))
                  (Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2)))
              (Zm (Zc 2) (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
    (e2 := Zm (Zc 6) (Zv 2)) rfl

theorem r1_omni3_energy_orthogonality (s vx vy w : Int) :
    omni3W1 vy w * omni3W1 vy w +
    omni3W2 s vx vy w * omni3W2 s vx vy w +
    omni3W3 s vx vy w * omni3W3 s vx vy w =
    2 * s * s * vx * vx + 6 * vy * vy + 12 * w * w :=
  zexpr_eq (env4 s vx vy w)
    (e1 := Za (Za (Zsq (Za (Zm (Zc 2) (Zv 2)) (Zm (Zc 2) (Zv 3))))
                  (Zsq (Za (Zs (Zm (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3)))))
              (Zsq (Za (Zs (Zm (Zv 0) (Zv 1)) (Zv 2)) (Zm (Zc 2) (Zv 3)))))
    (e2 := Za (Za (Zm (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 0)) (Zv 1)) (Zv 1))
                  (Zm (Zm (Zc 6) (Zv 2)) (Zv 2)))
              (Zm (Zm (Zc 12) (Zv 3)) (Zv 3))) rfl

def z3Mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

theorem r1_omni3_zsqrt3_unit_sq :
    z3Mul (0, 1) (0, 1) = (3, 0) := rfl

theorem r1_omni3_zsqrt3_isotropy_energy {s vx vy w : Int} (hs3 : s * s = (3 : Int)) :
    omni3W1 vy w * omni3W1 vy w +
    omni3W2 s vx vy w * omni3W2 s vx vy w +
    omni3W3 s vx vy w * omni3W3 s vx vy w =
    6 * (vx * vx + vy * vy) + 12 * w * w := by
  rw [r1_omni3_energy_orthogonality s vx vy w]
  have h1 : 2 * s * s * vx * vx = 2 * (s * s) * (vx * vx) :=
    zexpr_eq (env2 s vx)
      (e1 := Zm (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 0)) (Zv 1)) (Zv 1))
      (e2 := Zm (Zm (Zc 2) (Zsq (Zv 0))) (Zsq (Zv 1))) rfl
  rw [h1, hs3]
  exact zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Zm (Zm (Zc 2) (Zc 3)) (Zsq (Zv 0))) (Zm (Zm (Zc 6) (Zv 1)) (Zv 1)))
              (Zm (Zm (Zc 12) (Zv 2)) (Zv 2)))
    (e2 := Za (Zm (Zc 6) (Za (Zsq (Zv 0)) (Zsq (Zv 1)))) (Zm (Zm (Zc 12) (Zv 2)) (Zv 2))) rfl

def pythOmniW1 (vy w : Int) : Int := 5 * vy + 5 * w
def pythOmniW2 (vx vy w : Int) : Int := -4 * vx - 3 * vy + 5 * w
def pythOmniW3 (vx vy w : Int) : Int := 4 * vx - 3 * vy + 5 * w

theorem r1_omni3_pythagorean_345_det :
    mat3Det 0 5 5 (-4) (-3) 5 4 (-3) 5 = (320 : Int) := by decide

theorem r1_omni3_pythagorean_345_fwd_vx (vx vy w : Int) :
    pythOmniW3 vx vy w - pythOmniW2 vx vy w = 8 * vx :=
  zexpr_eq (env3 vx vy w)
    (e1 := Zs (Za (Zs (Zm (Zc 4) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2)))
              (Za (Zs (Zm (Zc (-4)) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2))))
    (e2 := Zm (Zc 8) (Zv 0)) rfl

theorem r1_omni3_pythagorean_345_fwd_vy (vx vy w : Int) :
    2 * pythOmniW1 vy w - pythOmniW2 vx vy w - pythOmniW3 vx vy w = 16 * vy :=
  zexpr_eq (env3 vx vy w)
    (e1 := Zs (Zs (Zm (Zc 2) (Za (Zm (Zc 5) (Zv 1)) (Zm (Zc 5) (Zv 2))))
                  (Za (Zs (Zm (Zc (-4)) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2))))
              (Za (Zs (Zm (Zc 4) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2))))
    (e2 := Zm (Zc 16) (Zv 1)) rfl

theorem r1_omni3_pythagorean_345_fwd_w (vx vy w : Int) :
    6 * pythOmniW1 vy w + 5 * pythOmniW2 vx vy w + 5 * pythOmniW3 vx vy w = 80 * w :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Zm (Zc 6) (Za (Zm (Zc 5) (Zv 1)) (Zm (Zc 5) (Zv 2))))
                  (Zm (Zc 5) (Za (Zs (Zm (Zc (-4)) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2)))))
              (Zm (Zc 5) (Za (Zs (Zm (Zc 4) (Zv 0)) (Zm (Zc 3) (Zv 1))) (Zm (Zc 5) (Zv 2)))))
    (e2 := Zm (Zc 80) (Zv 2)) rfl

theorem r1_ballbot_zenith_det_exact (a c s : Int) :
    mat3Det (2 * s) 0 (2 * c) (-s) (a * s) (2 * c) (-s) (-a * s) (2 * c) = 12 * a * s * s * c :=
  zexpr_eq (env3 a c s)
    (e1 := Za (Zs (Zm (Zm (Zc 2) (Zv 2))
                      (Zs (Zm (Zm (Zv 0) (Zv 2)) (Zm (Zc 2) (Zv 1)))
                          (Zm (Zm (Zc 2) (Zv 1)) (Zm (Zn (Zv 0)) (Zv 2)))))
                  (Zm (Zc 0)
                      (Zs (Zm (Zn (Zv 2)) (Zm (Zc 2) (Zv 1)))
                          (Zm (Zm (Zc 2) (Zv 1)) (Zn (Zv 2))))))
              (Zm (Zm (Zc 2) (Zv 1))
                  (Zs (Zm (Zn (Zv 2)) (Zm (Zn (Zv 0)) (Zv 2)))
                      (Zm (Zm (Zv 0) (Zv 2)) (Zn (Zv 2))))))
    (e2 := Zm (Zm (Zm (Zm (Zc 12) (Zv 0)) (Zv 2)) (Zv 2)) (Zv 1)) rfl

theorem r1_ballbot_zenith_full_rank {a c s : Int}
    (ha : a ≠ (0 : Int)) (hc : c ≠ (0 : Int)) (hs : s ≠ (0 : Int)) :
    mat3Det (2 * s) 0 (2 * c) (-s) (a * s) (2 * c) (-s) (-a * s) (2 * c) ≠ (0 : Int) := by
  rw [r1_ballbot_zenith_det_exact a c s]
  have h1 : (12 : Int) * a ≠ 0 := int_mul_ne_zero_af (by decide) ha
  have h2 : (12 : Int) * a * s ≠ 0 := int_mul_ne_zero_af h1 hs
  have h3 : (12 : Int) * a * s * s ≠ 0 := int_mul_ne_zero_af h2 hs
  exact int_mul_ne_zero_af h3 hc

/-! ## Section 2 (R2): 4-Mecanum Moore-Penrose, Nullspace `n0=(1,-1,-1,1)`, Pythagorean Minimum-Slip & `PC-WSC` Iso -/

def mecFwdVx (u1 u2 u3 u4 : Int) : Int := u1 + u2 + u3 + u4
def mecFwdVy (u1 u2 u3 u4 : Int) : Int := -u1 + u2 - u3 + u4
def mecFwdW  (u1 u2 u3 u4 : Int) : Int := -u1 - u2 + u3 + u4

def mecMP1 (vx vy w : Int) : Int := vx - vy - w
def mecMP2 (vx vy w : Int) : Int := vx + vy - w
def mecMP3 (vx vy w : Int) : Int := vx - vy + w
def mecMP4 (vx vy w : Int) : Int := vx + vy + w

def mecNullDot (u1 u2 u3 u4 : Int) : Int := u1 - u2 - u3 + u4

def normSq3 (x y z : Int) : Int := x * x + y * y + z * z
def normSq4 (u1 u2 u3 u4 : Int) : Int := u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4
def dot4 (a1 a2 a3 a4 b1 b2 b3 b4 : Int) : Int := a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4

def mecProw1 (u1 u2 u3 u4 : Int) : Int := 3 * u1 + u2 + u3 - u4
def mecProw2 (u1 u2 u3 u4 : Int) : Int := u1 + 3 * u2 - u3 + u4
def mecProw3 (u1 u2 u3 u4 : Int) : Int := u1 - u2 + 3 * u3 + u4
def mecProw4 (u1 u2 u3 u4 : Int) : Int := -u1 + u2 + u3 + 3 * u4

def mecPker1 (u1 u2 u3 u4 : Int) : Int := mecNullDot u1 u2 u3 u4
def mecPker2 (u1 u2 u3 u4 : Int) : Int := -(mecNullDot u1 u2 u3 u4)
def mecPker3 (u1 u2 u3 u4 : Int) : Int := -(mecNullDot u1 u2 u3 u4)
def mecPker4 (u1 u2 u3 u4 : Int) : Int := mecNullDot u1 u2 u3 u4

theorem r2_mec_fwd_inv_vx (vx vy w : Int) :
    mecFwdVx (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) = 4 * vx :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zs (Za (Zv 0) (Zv 1)) (Zv 2)))
                  (Za (Zs (Zv 0) (Zv 1)) (Zv 2)))
              (Za (Za (Zv 0) (Zv 1)) (Zv 2)))
    (e2 := Zm (Zc 4) (Zv 0)) rfl

theorem r2_mec_fwd_inv_vy (vx vy w : Int) :
    mecFwdVy (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) = 4 * vy :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Zs (Za (Zn (Zs (Zs (Zv 0) (Zv 1)) (Zv 2))) (Zs (Za (Zv 0) (Zv 1)) (Zv 2)))
                  (Za (Zs (Zv 0) (Zv 1)) (Zv 2)))
              (Za (Za (Zv 0) (Zv 1)) (Zv 2)))
    (e2 := Zm (Zc 4) (Zv 1)) rfl

theorem r2_mec_fwd_inv_w (vx vy w : Int) :
    mecFwdW (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) = 4 * w :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Zs (Zn (Zs (Zs (Zv 0) (Zv 1)) (Zv 2))) (Zs (Za (Zv 0) (Zv 1)) (Zv 2)))
                  (Za (Zs (Zv 0) (Zv 1)) (Zv 2)))
              (Za (Za (Zv 0) (Zv 1)) (Zv 2)))
    (e2 := Zm (Zc 4) (Zv 2)) rfl

theorem r2_mec_mp1_JMJ_vx (u1 u2 u3 u4 : Int) :
    mecFwdVx (mecMP1 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP2 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP3 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP4 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)) =
    4 * mecFwdVx u1 u2 u3 u4 :=
  r2_mec_fwd_inv_vx (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)

theorem r2_mec_mp1_JMJ_vy (u1 u2 u3 u4 : Int) :
    mecFwdVy (mecMP1 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP2 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP3 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
             (mecMP4 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)) =
    4 * mecFwdVy u1 u2 u3 u4 :=
  r2_mec_fwd_inv_vy (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)

theorem r2_mec_mp1_JMJ_w (u1 u2 u3 u4 : Int) :
    mecFwdW (mecMP1 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
            (mecMP2 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
            (mecMP3 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4))
            (mecMP4 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)) =
    4 * mecFwdW u1 u2 u3 u4 :=
  r2_mec_fwd_inv_w (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4)

theorem r2_mec_mp2_MJM_1 (vx vy w : Int) :
    mecMP1 (mecFwdVx (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdVy (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdW  (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w)) =
    4 * mecMP1 vx vy w := by
  rw [r2_mec_fwd_inv_vx, r2_mec_fwd_inv_vy, r2_mec_fwd_inv_w]
  exact zexpr_eq (env3 vx vy w)
    (e1 := Zs (Zs (Zm (Zc 4) (Zv 0)) (Zm (Zc 4) (Zv 1))) (Zm (Zc 4) (Zv 2)))
    (e2 := Zm (Zc 4) (Zs (Zs (Zv 0) (Zv 1)) (Zv 2))) rfl

theorem r2_mec_mp2_MJM_2 (vx vy w : Int) :
    mecMP2 (mecFwdVx (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdVy (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdW  (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w)) =
    4 * mecMP2 vx vy w := by
  rw [r2_mec_fwd_inv_vx, r2_mec_fwd_inv_vy, r2_mec_fwd_inv_w]
  exact zexpr_eq (env3 vx vy w)
    (e1 := Zs (Za (Zm (Zc 4) (Zv 0)) (Zm (Zc 4) (Zv 1))) (Zm (Zc 4) (Zv 2)))
    (e2 := Zm (Zc 4) (Zs (Za (Zv 0) (Zv 1)) (Zv 2))) rfl

theorem r2_mec_mp2_MJM_3 (vx vy w : Int) :
    mecMP3 (mecFwdVx (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdVy (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdW  (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w)) =
    4 * mecMP3 vx vy w := by
  rw [r2_mec_fwd_inv_vx, r2_mec_fwd_inv_vy, r2_mec_fwd_inv_w]
  exact zexpr_eq (env3 vx vy w)
    (e1 := Za (Zs (Zm (Zc 4) (Zv 0)) (Zm (Zc 4) (Zv 1))) (Zm (Zc 4) (Zv 2)))
    (e2 := Zm (Zc 4) (Za (Zs (Zv 0) (Zv 1)) (Zv 2))) rfl

theorem r2_mec_mp2_MJM_4 (vx vy w : Int) :
    mecMP4 (mecFwdVx (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdVy (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
           (mecFwdW  (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w)) =
    4 * mecMP4 vx vy w := by
  rw [r2_mec_fwd_inv_vx, r2_mec_fwd_inv_vy, r2_mec_fwd_inv_w]
  exact zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Zm (Zc 4) (Zv 0)) (Zm (Zc 4) (Zv 1))) (Zm (Zc 4) (Zv 2)))
    (e2 := Zm (Zc 4) (Za (Za (Zv 0) (Zv 1)) (Zv 2))) rfl

theorem r2_mec_mp4_Prow_sym (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    dot4 (mecProw1 a1 a2 a3 a4) (mecProw2 a1 a2 a3 a4) (mecProw3 a1 a2 a3 a4) (mecProw4 a1 a2 a3 a4) b1 b2 b3 b4 =
    dot4 a1 a2 a3 a4 (mecProw1 b1 b2 b3 b4) (mecProw2 b1 b2 b3 b4) (mecProw3 b1 b2 b3 b4) (mecProw4 b1 b2 b3 b4) :=
  zexpr_eq (env8 a1 a2 a3 a4 b1 b2 b3 b4)
    (e1 := Za (Za (Za (Zm (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)) (Zv 4))
                      (Zm (Za (Zs (Za (Zv 0) (Zm (Zc 3) (Zv 1))) (Zv 2)) (Zv 3)) (Zv 5)))
                  (Zm (Za (Za (Zs (Zv 0) (Zv 1)) (Zm (Zc 3) (Zv 2))) (Zv 3)) (Zv 6)))
              (Zm (Za (Za (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 3) (Zv 3))) (Zv 7)))
    (e2 := Za (Za (Za (Zm (Zv 0) (Zs (Za (Za (Zm (Zc 3) (Zv 4)) (Zv 5)) (Zv 6)) (Zv 7)))
                      (Zm (Zv 1) (Za (Zs (Za (Zv 4) (Zm (Zc 3) (Zv 5))) (Zv 6)) (Zv 7))))
                  (Zm (Zv 2) (Za (Za (Zs (Zv 4) (Zv 5)) (Zm (Zc 3) (Zv 6))) (Zv 7))))
              (Zm (Zv 3) (Za (Za (Za (Zn (Zv 4)) (Zv 5)) (Zv 6)) (Zm (Zc 3) (Zv 7))))) rfl

theorem r2_mec_holonomic_pure_strafe (vy : Int) :
    mecFwdVx (-vy) vy (-vy) vy = (0 : Int) ∧
    mecFwdVy (-vy) vy (-vy) vy = 4 * vy ∧
    mecFwdW  (-vy) vy (-vy) vy = (0 : Int) :=
  And.intro
    (zexpr_eq (env2 vy 0) (e1 := Za (Za (Za (Zn (Zv 0)) (Zv 0)) (Zn (Zv 0))) (Zv 0)) (e2 := Zc 0) rfl)
    (And.intro
      (zexpr_eq (env2 vy 0) (e1 := Za (Zs (Za (Zn (Zn (Zv 0))) (Zv 0)) (Zn (Zv 0))) (Zv 0)) (e2 := Zm (Zc 4) (Zv 0)) rfl)
      (zexpr_eq (env2 vy 0) (e1 := Za (Za (Zs (Zn (Zn (Zv 0))) (Zv 0)) (Zn (Zv 0))) (Zv 0)) (e2 := Zc 0) rfl))

theorem r2_mec_holonomic_pure_yaw (w : Int) :
    mecFwdVx (-w) (-w) w w = (0 : Int) ∧
    mecFwdVy (-w) (-w) w w = (0 : Int) ∧
    mecFwdW  (-w) (-w) w w = 4 * w :=
  And.intro
    (zexpr_eq (env2 w 0) (e1 := Za (Za (Za (Zn (Zv 0)) (Zn (Zv 0))) (Zv 0)) (Zv 0)) (e2 := Zc 0) rfl)
    (And.intro
      (zexpr_eq (env2 w 0) (e1 := Za (Zs (Za (Zn (Zn (Zv 0))) (Zn (Zv 0))) (Zv 0)) (Zv 0)) (e2 := Zc 0) rfl)
      (zexpr_eq (env2 w 0) (e1 := Za (Za (Zs (Zn (Zn (Zv 0))) (Zn (Zv 0))) (Zv 0)) (Zv 0)) (e2 := Zm (Zc 4) (Zv 0)) rfl))

theorem r2_mec_nullspace_n0_zero_vx (a : Int) :
    mecFwdVx a (-a) (-a) a = (0 : Int) :=
  zexpr_eq (env2 a 0) (e1 := Za (Za (Za (Zv 0) (Zn (Zv 0))) (Zn (Zv 0))) (Zv 0)) (e2 := Zc 0) rfl

theorem r2_mec_nullspace_n0_zero_vy (a : Int) :
    mecFwdVy a (-a) (-a) a = (0 : Int) :=
  zexpr_eq (env2 a 0) (e1 := Za (Zs (Za (Zn (Zv 0)) (Zn (Zv 0))) (Zn (Zv 0))) (Zv 0)) (e2 := Zc 0) rfl

theorem r2_mec_nullspace_n0_zero_w (a : Int) :
    mecFwdW a (-a) (-a) a = (0 : Int) :=
  zexpr_eq (env2 a 0) (e1 := Za (Za (Zs (Zn (Zv 0)) (Zn (Zv 0))) (Zn (Zv 0))) (Zv 0)) (e2 := Zc 0) rfl

theorem r2_mec_nullspace_invariance_vx (u1 u2 u3 u4 a : Int) :
    mecFwdVx (u1 + a) (u2 - a) (u3 - a) (u4 + a) = mecFwdVx u1 u2 u3 u4 :=
  zexpr_eq (env5 u1 u2 u3 u4 a)
    (e1 := Za (Za (Za (Za (Zv 0) (Zv 4)) (Zs (Zv 1) (Zv 4))) (Zs (Zv 2) (Zv 4))) (Za (Zv 3) (Zv 4)))
    (e2 := Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)) rfl

theorem r2_mec_nullspace_invariance_vy (u1 u2 u3 u4 a : Int) :
    mecFwdVy (u1 + a) (u2 - a) (u3 - a) (u4 + a) = mecFwdVy u1 u2 u3 u4 :=
  zexpr_eq (env5 u1 u2 u3 u4 a)
    (e1 := Za (Zs (Za (Zn (Za (Zv 0) (Zv 4))) (Zs (Zv 1) (Zv 4))) (Zs (Zv 2) (Zv 4))) (Za (Zv 3) (Zv 4)))
    (e2 := Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)) rfl

theorem r2_mec_nullspace_invariance_w (u1 u2 u3 u4 a : Int) :
    mecFwdW (u1 + a) (u2 - a) (u3 - a) (u4 + a) = mecFwdW u1 u2 u3 u4 :=
  zexpr_eq (env5 u1 u2 u3 u4 a)
    (e1 := Za (Za (Zs (Zn (Za (Zv 0) (Zv 4))) (Zs (Zv 1) (Zv 4))) (Zs (Zv 2) (Zv 4))) (Za (Zv 3) (Zv 4)))
    (e2 := Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)) rfl

theorem r2_mec_nullspace_norm_sq (a : Int) :
    normSq4 a (-a) (-a) a = 4 * a * a :=
  zexpr_eq (env2 a 0)
    (e1 := Za (Za (Za (Zsq (Zv 0)) (Zsq (Zn (Zv 0)))) (Zsq (Zn (Zv 0)))) (Zsq (Zv 0)))
    (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) rfl

theorem r2_mec_row_ortho_n0 (vx vy w : Int) :
    mecNullDot (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) = (0 : Int) :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Zs (Zs (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zs (Za (Zv 0) (Zv 1)) (Zv 2)))
                  (Za (Zs (Zv 0) (Zv 1)) (Zv 2)))
              (Za (Za (Zv 0) (Zv 1)) (Zv 2)))
    (e2 := Zc 0) rfl

theorem r2_mec_mp_norm_sq (vx vy w : Int) :
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) =
    4 * normSq3 vx vy w :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Za (Zsq (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)))
                      (Zsq (Zs (Za (Zv 0) (Zv 1)) (Zv 2))))
                  (Zsq (Za (Zs (Zv 0) (Zv 1)) (Zv 2))))
              (Zsq (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
    (e2 := Zm (Zc 4) (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2)))) rfl

theorem r2_mec_pythagorean_minimum_slip_eq (vx vy w a : Int) :
    normSq4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a) =
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) + 4 * a * a :=
  zexpr_eq (env4 vx vy w a)
    (e1 := Za (Za (Za (Zsq (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
                      (Zsq (Zs (Zs (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
                  (Zsq (Zs (Za (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
              (Zsq (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
    (e2 := Za (Za (Za (Za (Zsq (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)))
                          (Zsq (Zs (Za (Zv 0) (Zv 1)) (Zv 2))))
                      (Zsq (Za (Zs (Zv 0) (Zv 1)) (Zv 2))))
                  (Zsq (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
              (Zm (Zm (Zc 4) (Zv 3)) (Zv 3))) rfl

theorem r2_mec_pythagorean_ge (vx vy w a : Int) :
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) ≤
    normSq4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a) := by
  rw [r2_mec_pythagorean_minimum_slip_eq vx vy w a]
  have h4a : (0 : Int) ≤ 4 * a * a := by
    have hsq := int_sq_nonneg_af a
    have hmul := int_mul_nonneg_af (by decide : (0 : Int) ≤ 4) hsq
    have eq : (4 : Int) * (a * a) = 4 * a * a :=
      zexpr_eq (env2 a 0) (e1 := Zm (Zc 4) (Zsq (Zv 0))) (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) rfl
    rw [eq] at hmul
    exact hmul
  have t := int_add_le_add_left_af h4a (normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
  rw [int_add_zero_af] at t
  exact t

theorem r2_mec_pythagorean_strict_of_ne_zero {vx vy w a : Int} (ha : a ≠ (0 : Int)) :
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) <
    normSq4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a) := by
  rw [r2_mec_pythagorean_minimum_slip_eq vx vy w a]
  have h4a : (0 : Int) < 4 * a * a := by
    have hsq := int_sq_pos_of_ne_zero_af ha
    have hmul := int_mul_pos_af (by decide : (0 : Int) < 4) hsq
    have eq : (4 : Int) * (a * a) = 4 * a * a :=
      zexpr_eq (env2 a 0) (e1 := Zm (Zc 4) (Zsq (Zv 0))) (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) rfl
    rw [eq] at hmul
    exact hmul
  have t := int_add_lt_add_left_af h4a (normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
  rw [int_add_zero_af] at t
  exact t

theorem r2_mec_pythagorean_eq_iff_zero (vx vy w a : Int) :
    normSq4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a) =
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) ↔ a = (0 : Int) := by
  apply Iff.intro
  · intro h
    rw [r2_mec_pythagorean_minimum_slip_eq vx vy w a] at h
    have h0 : normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) + 4 * a * a =
              normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) + (0 : Int) := by
      rw [int_add_zero_af]
      exact h
    have h4a : 4 * a * a = (0 : Int) := int_add_left_cancel_af h0
    have h4a' : (4 : Int) * (a * a) = (4 : Int) * (0 : Int) := by
      have eq : (4 : Int) * (a * a) = 4 * a * a :=
        zexpr_eq (env2 a 0) (e1 := Zm (Zc 4) (Zsq (Zv 0))) (e2 := Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) rfl
      rw [eq, h4a, int_mul_zero_af]
    exact int_eq_zero_of_sq_eq_zero_af (int_eq_of_mul_pos_eq_af (by decide) h4a')
  · intro ha
    rw [ha, r2_mec_pythagorean_minimum_slip_eq vx vy w 0]
    exact zexpr_eq (env2 (normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w)) 0)
      (e1 := Za (Zv 0) (Zm (Zm (Zc 4) (Zc 0)) (Zc 0))) (e2 := Zv 0) rfl

theorem r2_mec_int_parseval (u1 u2 u3 u4 : Int) :
    4 * normSq4 u1 u2 u3 u4 =
    normSq3 (mecFwdVx u1 u2 u3 u4) (mecFwdVy u1 u2 u3 u4) (mecFwdW u1 u2 u3 u4) +
    mecNullDot u1 u2 u3 u4 * mecNullDot u1 u2 u3 u4 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Zm (Zc 4) (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))))
    (e2 := Za (Za (Za (Zsq (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
                      (Zsq (Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3))))
                  (Zsq (Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3))))
              (Zsq (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))) rfl

theorem r2_mec_general_min_norm_of_exact_twist {u1 u2 u3 u4 vx vy w : Int}
    (hx : mecFwdVx u1 u2 u3 u4 = 4 * vx)
    (hy : mecFwdVy u1 u2 u3 u4 = 4 * vy)
    (hw : mecFwdW  u1 u2 u3 u4 = 4 * w) :
    normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) ≤
    normSq4 u1 u2 u3 u4 := by
  have hp := r2_mec_int_parseval u1 u2 u3 u4
  rw [hx, hy, hw] at hp
  have hmp : normSq3 (4 * vx) (4 * vy) (4 * w) =
      4 * normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) := by
    rw [r2_mec_mp_norm_sq vx vy w]
    exact zexpr_eq (env3 vx vy w)
      (e1 := Za (Za (Zsq (Zm (Zc 4) (Zv 0))) (Zsq (Zm (Zc 4) (Zv 1)))) (Zsq (Zm (Zc 4) (Zv 2))))
      (e2 := Zm (Zc 4) (Zm (Zc 4) (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))))) rfl
  rw [hmp] at hp
  have hle : 4 * normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w) ≤
      4 * normSq4 u1 u2 u3 u4 := by
    rw [hp]
    have hsq := int_sq_nonneg_af (mecNullDot u1 u2 u3 u4)
    have t := int_add_le_add_left_af hsq
      (4 * normSq4 (mecMP1 vx vy w) (mecMP2 vx vy w) (mecMP3 vx vy w) (mecMP4 vx vy w))
    rw [int_add_zero_af] at t
    exact t
  exact int_le_of_mul_pos_le_af (by decide) hle

theorem r2_mec_nullspace_1d_characterization {u1 u2 u3 u4 : Int}
    (hx : mecFwdVx u1 u2 u3 u4 = (0 : Int))
    (hy : mecFwdVy u1 u2 u3 u4 = (0 : Int))
    (hw : mecFwdW  u1 u2 u3 u4 = (0 : Int)) :
    4 * u1 = mecNullDot u1 u2 u3 u4 ∧
    4 * u2 = -(mecNullDot u1 u2 u3 u4) ∧
    4 * u3 = -(mecNullDot u1 u2 u3 u4) ∧
    4 * u4 = mecNullDot u1 u2 u3 u4 := by
  have h1 : 4 * u1 = mecFwdVx u1 u2 u3 u4 - mecFwdVy u1 u2 u3 u4 - mecFwdW u1 u2 u3 u4 + mecNullDot u1 u2 u3 u4 :=
    zexpr_eq (env4 u1 u2 u3 u4)
      (e1 := Zm (Zc 4) (Zv 0))
      (e2 := Za (Zs (Zs (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))
                        (Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                    (Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))) rfl
  have h2 : 4 * u2 = mecFwdVx u1 u2 u3 u4 + mecFwdVy u1 u2 u3 u4 - mecFwdW u1 u2 u3 u4 - mecNullDot u1 u2 u3 u4 :=
    zexpr_eq (env4 u1 u2 u3 u4)
      (e1 := Zm (Zc 4) (Zv 1))
      (e2 := Zs (Zs (Za (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))
                        (Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                    (Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))) rfl
  have h3 : 4 * u3 = mecFwdVx u1 u2 u3 u4 - mecFwdVy u1 u2 u3 u4 + mecFwdW u1 u2 u3 u4 - mecNullDot u1 u2 u3 u4 :=
    zexpr_eq (env4 u1 u2 u3 u4)
      (e1 := Zm (Zc 4) (Zv 2))
      (e2 := Zs (Za (Zs (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))
                        (Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                    (Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))) rfl
  have h4 : 4 * u4 = mecFwdVx u1 u2 u3 u4 + mecFwdVy u1 u2 u3 u4 + mecFwdW u1 u2 u3 u4 + mecNullDot u1 u2 u3 u4 :=
    zexpr_eq (env4 u1 u2 u3 u4)
      (e1 := Zm (Zc 4) (Zv 3))
      (e2 := Za (Za (Za (Za (Za (Za (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))
                        (Za (Zs (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                    (Za (Za (Zs (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))) rfl
  rw [hx, hy, hw] at h1 h2 h3 h4
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · rw [h1]; exact zexpr_eq (env2 (mecNullDot u1 u2 u3 u4) 0) (e1 := Za (Zs (Zs (Zc 0) (Zc 0)) (Zc 0)) (Zv 0)) (e2 := Zv 0) rfl
  · rw [h2]; exact zexpr_eq (env2 (mecNullDot u1 u2 u3 u4) 0) (e1 := Zs (Zs (Za (Zc 0) (Zc 0)) (Zc 0)) (Zv 0)) (e2 := Zn (Zv 0)) rfl
  · rw [h3]; exact zexpr_eq (env2 (mecNullDot u1 u2 u3 u4) 0) (e1 := Zs (Za (Zs (Zc 0) (Zc 0)) (Zc 0)) (Zv 0)) (e2 := Zn (Zv 0)) rfl
  · rw [h4]; exact zexpr_eq (env2 (mecNullDot u1 u2 u3 u4) 0) (e1 := Za (Za (Za (Zc 0) (Zc 0)) (Zc 0)) (Zv 0)) (e2 := Zv 0) rfl

theorem r2_mec_proj_partition_1 (u1 u2 u3 u4 : Int) :
    mecProw1 u1 u2 u3 u4 + mecPker1 u1 u2 u3 u4 = 4 * u1 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)) (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
    (e2 := Zm (Zc 4) (Zv 0)) rfl

theorem r2_mec_proj_partition_2 (u1 u2 u3 u4 : Int) :
    mecProw2 u1 u2 u3 u4 + mecPker2 u1 u2 u3 u4 = 4 * u2 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Za (Zs (Za (Zv 0) (Zm (Zc 3) (Zv 1))) (Zv 2)) (Zv 3)) (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
    (e2 := Zm (Zc 4) (Zv 1)) rfl

theorem r2_mec_proj_partition_3 (u1 u2 u3 u4 : Int) :
    mecProw3 u1 u2 u3 u4 + mecPker3 u1 u2 u3 u4 = 4 * u3 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Za (Za (Zs (Zv 0) (Zv 1)) (Zm (Zc 3) (Zv 2))) (Zv 3)) (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
    (e2 := Zm (Zc 4) (Zv 2)) rfl

theorem r2_mec_proj_partition_4 (u1 u2 u3 u4 : Int) :
    mecProw4 u1 u2 u3 u4 + mecPker4 u1 u2 u3 u4 = 4 * u4 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Za (Za (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 3) (Zv 3))) (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
    (e2 := Zm (Zc 4) (Zv 3)) rfl

theorem r2_mec_proj_row_idempotent_1 (u1 u2 u3 u4 : Int) :
    mecProw1 (mecProw1 u1 u2 u3 u4) (mecProw2 u1 u2 u3 u4) (mecProw3 u1 u2 u3 u4) (mecProw4 u1 u2 u3 u4) =
    4 * mecProw1 u1 u2 u3 u4 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Zs (Za (Za (Zm (Zc 3) (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                      (Za (Zs (Za (Zv 0) (Zm (Zc 3) (Zv 1))) (Zv 2)) (Zv 3)))
                  (Za (Za (Zs (Zv 0) (Zv 1)) (Zm (Zc 3) (Zv 2))) (Zv 3)))
              (Za (Za (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 3) (Zv 3))))
    (e2 := Zm (Zc 4) (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3))) rfl

theorem r2_mec_proj_ker_idempotent_1 (u1 u2 u3 u4 : Int) :
    mecPker1 (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) =
    4 * mecPker1 u1 u2 u3 u4 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Zs (Zs (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))
                      (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
                  (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
              (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
    (e2 := Zm (Zc 4) (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))) rfl

theorem r2_mec_proj_orthogonal_dot (u1 u2 u3 u4 : Int) :
    dot4 (mecProw1 u1 u2 u3 u4) (mecProw2 u1 u2 u3 u4) (mecProw3 u1 u2 u3 u4) (mecProw4 u1 u2 u3 u4)
         (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) = (0 : Int) :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Za (Za (Zm (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3))
                          (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
                      (Zm (Za (Zs (Za (Zv 0) (Zm (Zc 3) (Zv 1))) (Zv 2)) (Zv 3))
                          (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))))
                  (Zm (Za (Za (Zs (Zv 0) (Zv 1)) (Zm (Zc 3) (Zv 2))) (Zv 3))
                      (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))))
              (Zm (Za (Za (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 3) (Zv 3)))
                  (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3))))
    (e2 := Zc 0) rfl

theorem r2_mec_proj_parseval_sq (u1 u2 u3 u4 : Int) :
    normSq4 (mecProw1 u1 u2 u3 u4) (mecProw2 u1 u2 u3 u4) (mecProw3 u1 u2 u3 u4) (mecProw4 u1 u2 u3 u4) +
    normSq4 (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) =
    16 * normSq4 u1 u2 u3 u4 :=
  zexpr_eq (env4 u1 u2 u3 u4)
    (e1 := Za (Za (Za (Za (Zsq (Zs (Za (Za (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
                          (Zsq (Za (Zs (Za (Zv 0) (Zm (Zc 3) (Zv 1))) (Zv 2)) (Zv 3))))
                      (Zsq (Za (Za (Zs (Zv 0) (Zv 1)) (Zm (Zc 3) (Zv 2))) (Zv 3))))
                  (Zsq (Za (Za (Za (Zn (Zv 0)) (Zv 1)) (Zv 2)) (Zm (Zc 3) (Zv 3)))))
              (Za (Za (Za (Zsq (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))
                          (Zsq (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))))
                      (Zsq (Zn (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))))
                  (Zsq (Za (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)) (Zv 3)))))
    (e2 := Zm (Zc 16) (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3)))) rfl

theorem r2_mec_proj_ker_zero_forward (u1 u2 u3 u4 : Int) :
    mecFwdVx (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) = (0 : Int) ∧
    mecFwdVy (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) = (0 : Int) ∧
    mecFwdW  (mecPker1 u1 u2 u3 u4) (mecPker2 u1 u2 u3 u4) (mecPker3 u1 u2 u3 u4) (mecPker4 u1 u2 u3 u4) = (0 : Int) :=
  And.intro
    (r2_mec_nullspace_n0_zero_vx (mecNullDot u1 u2 u3 u4))
    (And.intro (r2_mec_nullspace_n0_zero_vy (mecNullDot u1 u2 u3 u4))
               (r2_mec_nullspace_n0_zero_w  (mecNullDot u1 u2 u3 u4)))

theorem r2_mec_wrong_null_control_yaw_drift (a : Int) :
    mecFwdVx a a (-a) (-a) = (0 : Int) ∧
    mecFwdVy a a (-a) (-a) = (0 : Int) ∧
    mecFwdW  a a (-a) (-a) = -4 * a :=
  And.intro
    (zexpr_eq (env2 a 0) (e1 := Za (Za (Za (Zv 0) (Zv 0)) (Zn (Zv 0))) (Zn (Zv 0))) (e2 := Zc 0) rfl)
    (And.intro
      (zexpr_eq (env2 a 0) (e1 := Za (Zs (Za (Zn (Zv 0)) (Zv 0)) (Zn (Zv 0))) (Zn (Zv 0))) (e2 := Zc 0) rfl)
      (zexpr_eq (env2 a 0) (e1 := Za (Za (Zs (Zn (Zv 0)) (Zv 0)) (Zn (Zv 0))) (Zn (Zv 0))) (e2 := Zm (Zc (-4)) (Zv 0)) rfl))

theorem r2_mec_wrong_null_nonzero_drift {a : Int} (ha : a ≠ (0 : Int)) :
    mecFwdW a a (-a) (-a) ≠ (0 : Int) := by
  have h := (r2_mec_wrong_null_control_yaw_drift a).2.2
  rw [h]
  exact int_mul_ne_zero_af (by decide) ha

theorem r2_pcwsc_orthonormal_basis_parseval (s u1 u2 u3 u4 d1 d2 d3 d4 : Int)
    (h1 : d1 = mecPker1 u1 u2 u3 u4)
    (h2 : d2 = mecPker2 u1 u2 u3 u4)
    (h3 : d3 = mecPker3 u1 u2 u3 u4)
    (h4 : d4 = mecPker4 u1 u2 u3 u4) :
    mecFwdVx (s * d1) (s * d2) (s * d3) (s * d4) = (0 : Int) ∧
    mecFwdVy (s * d1) (s * d2) (s * d3) (s * d4) = (0 : Int) ∧
    mecFwdW  (s * d1) (s * d2) (s * d3) (s * d4) = (0 : Int) := by
  rw [h1, h2, h3, h4]
  have hvx : mecFwdVx (s * mecPker1 u1 u2 u3 u4) (s * mecPker2 u1 u2 u3 u4)
                      (s * mecPker3 u1 u2 u3 u4) (s * mecPker4 u1 u2 u3 u4) = (0 : Int) :=
    zexpr_eq (env2 s (mecNullDot u1 u2 u3 u4))
      (e1 := Za (Za (Za (Zm (Zv 0) (Zv 1)) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zv 1)))
      (e2 := Zc 0) rfl
  have hvy : mecFwdVy (s * mecPker1 u1 u2 u3 u4) (s * mecPker2 u1 u2 u3 u4)
                      (s * mecPker3 u1 u2 u3 u4) (s * mecPker4 u1 u2 u3 u4) = (0 : Int) :=
    zexpr_eq (env2 s (mecNullDot u1 u2 u3 u4))
      (e1 := Za (Zs (Za (Zn (Zm (Zv 0) (Zv 1))) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zv 1)))
      (e2 := Zc 0) rfl
  have hw : mecFwdW (s * mecPker1 u1 u2 u3 u4) (s * mecPker2 u1 u2 u3 u4)
                    (s * mecPker3 u1 u2 u3 u4) (s * mecPker4 u1 u2 u3 u4) = (0 : Int) :=
    zexpr_eq (env2 s (mecNullDot u1 u2 u3 u4))
      (e1 := Za (Za (Zs (Zn (Zm (Zv 0) (Zv 1))) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zn (Zv 1)))) (Zm (Zv 0) (Zv 1)))
      (e2 := Zc 0) rfl
  exact And.intro hvx (And.intro hvy hw)

/-! ## Section 3 (R3): Roller-Alignment Singularity Obstructions, Preload Placement & Kamm Friction-Circle -/

/-! ### Constructive Rank-Deficiency Singularity Witnesses -/

def par45Vx (u1 u2 u3 u4 : Int) : Int := u1 + u2 + u3 + u4
def par45Vy (u1 u2 u3 u4 : Int) : Int := u1 + u2 + u3 + u4
def par45W  (u1 u2 u3 u4 : Int) : Int := -u1 - u2 + u3 + u4

def mirVx (u1 u2 u3 u4 : Int) : Int := u1 + u2 + u3 + u4
def mirVy (u1 u2 u3 u4 : Int) : Int := -u1 - u2 + u3 + u4
def mirW  (u1 u2 u3 u4 : Int) : Int := -u1 - u2 + u3 + u4

def skidVx (u1 u2 u3 u4 : Int) : Int := u1 + u2 + u3 + u4
def skidVy (_u1 _u2 _u3 _u4 : Int) : Int := 0
def skidW  (u1 u2 u3 u4 : Int) : Int := -u1 - u2 + u3 + u4

theorem r3_sing_parallel45_invariant (u1 u2 u3 u4 : Int) :
    par45Vx u1 u2 u3 u4 = par45Vy u1 u2 u3 u4 := rfl

theorem r3_sing_parallel45_strafe_impossible :
    ¬ ∃ u1 u2 u3 u4 : Int,
      par45Vx u1 u2 u3 u4 = (0 : Int) ∧ par45Vy u1 u2 u3 u4 = (4 : Int) ∧ par45W u1 u2 u3 u4 = (0 : Int) := by
  intro h
  rcases h with ⟨u1, u2, u3, u4, hx, hy, _⟩
  have heq : (0 : Int) = (4 : Int) := by
    rw [← hx, r3_sing_parallel45_invariant u1 u2 u3 u4, hy]
  exact (by decide : (0 : Int) ≠ 4) heq

theorem r3_sing_parallel45_unreachable_any {vx vy : Int} (hne : vx ≠ vy) :
    ¬ ∃ u1 u2 u3 u4 : Int, par45Vx u1 u2 u3 u4 = vx ∧ par45Vy u1 u2 u3 u4 = vy := by
  intro h
  rcases h with ⟨u1, u2, u3, u4, hx, hy⟩
  apply hne
  rw [← hx, r3_sing_parallel45_invariant u1 u2 u3 u4, hy]

theorem r3_sing_parallel45_2d_nullspace_b1 (a : Int) :
    par45Vx a (-a) 0 0 = (0 : Int) ∧ par45Vy a (-a) 0 0 = (0 : Int) ∧ par45W a (-a) 0 0 = (0 : Int) :=
  And.intro
    (zexpr_eq (env2 a 0) (e1 := Za (Za (Za (Zv 0) (Zn (Zv 0))) (Zc 0)) (Zc 0)) (e2 := Zc 0) rfl)
    (And.intro
      (zexpr_eq (env2 a 0) (e1 := Za (Za (Za (Zv 0) (Zn (Zv 0))) (Zc 0)) (Zc 0)) (e2 := Zc 0) rfl)
      (zexpr_eq (env2 a 0) (e1 := Za (Za (Zs (Zn (Zv 0)) (Zn (Zv 0))) (Zc 0)) (Zc 0)) (e2 := Zc 0) rfl))

theorem r3_sing_parallel45_2d_nullspace_b2 (b : Int) :
    par45Vx 0 0 b (-b) = (0 : Int) ∧ par45Vy 0 0 b (-b) = (0 : Int) ∧ par45W 0 0 b (-b) = (0 : Int) :=
  And.intro
    (zexpr_eq (env2 b 0) (e1 := Za (Za (Za (Zc 0) (Zc 0)) (Zv 0)) (Zn (Zv 0))) (e2 := Zc 0) rfl)
    (And.intro
      (zexpr_eq (env2 b 0) (e1 := Za (Za (Za (Zc 0) (Zc 0)) (Zv 0)) (Zn (Zv 0))) (e2 := Zc 0) rfl)
      (zexpr_eq (env2 b 0) (e1 := Za (Za (Zs (Zn (Zc 0)) (Zc 0)) (Zv 0)) (Zn (Zv 0))) (e2 := Zc 0) rfl))

theorem r3_sing_parallel45_null_basis_ortho :
    dot4 1 (-1) 0 0 0 0 1 (-1) = (0 : Int) ∧ normSq4 1 (-1) 0 0 = (2 : Int) ∧ normSq4 0 0 1 (-1) = (2 : Int) :=
  And.intro (by decide) (And.intro (by decide) (by decide))

theorem r3_sing_mirror_invariant (u1 u2 u3 u4 : Int) :
    mirVy u1 u2 u3 u4 = mirW u1 u2 u3 u4 := rfl

theorem r3_sing_mirror_yaw_impossible :
    ¬ ∃ u1 u2 u3 u4 : Int,
      mirVx u1 u2 u3 u4 = (0 : Int) ∧ mirVy u1 u2 u3 u4 = (0 : Int) ∧ mirW u1 u2 u3 u4 = (4 : Int) := by
  intro h
  rcases h with ⟨u1, u2, u3, u4, _, hy, hw⟩
  have heq : (0 : Int) = (4 : Int) := by
    rw [← hy, r3_sing_mirror_invariant u1 u2 u3 u4, hw]
  exact (by decide : (0 : Int) ≠ 4) heq

theorem r3_sing_mirror_unreachable_any {vy w : Int} (hne : vy ≠ w) :
    ¬ ∃ u1 u2 u3 u4 : Int, mirVy u1 u2 u3 u4 = vy ∧ mirW u1 u2 u3 u4 = w := by
  intro h
  rcases h with ⟨u1, u2, u3, u4, hy, hw⟩
  apply hne
  rw [← hy, r3_sing_mirror_invariant u1 u2 u3 u4, hw]

theorem r3_sing_skidsteer_zero_lateral (u1 u2 u3 u4 : Int) :
    skidVy u1 u2 u3 u4 = (0 : Int) := rfl

theorem r3_sing_skidsteer_strafe_impossible {vy : Int} (hvy : vy ≠ (0 : Int)) :
    ¬ ∃ u1 u2 u3 u4 : Int, skidVy u1 u2 u3 u4 = vy := by
  intro h
  rcases h with ⟨u1, u2, u3, u4, hy⟩
  exact hvy hy.symm

theorem r3_sing_omni3_collinear_det_zero :
    mat3Det 0 2 2 0 (-1) 2 0 (-1) 2 = (0 : Int) := by decide

theorem r3_sing_omni3_collinear_rows_equal (vx vy w : Int) :
    omni3W2 0 vx vy w = omni3W3 0 vx vy w :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Zs (Zm (Zn (Zc 0)) (Zv 0)) (Zv 1)) (Zm (Zc 2) (Zv 2)))
    (e2 := Za (Zs (Zm (Zc 0) (Zv 0)) (Zv 1)) (Zm (Zc 2) (Zv 2))) rfl

theorem r3_sing_omni3_collinear_unreachable {t2 t3 : Int} (hne : t2 ≠ t3) :
    ¬ ∃ vx vy w : Int, omni3W2 0 vx vy w = t2 ∧ omni3W3 0 vx vy w = t3 := by
  intro h
  rcases h with ⟨vx, vy, w, h2, h3⟩
  apply hne
  rw [← h2, r3_sing_omni3_collinear_rows_equal vx vy w, h3]

theorem r3_sing_ballbot_zenith_zero_det (a c : Int) :
    mat3Det (2 * 0) 0 (2 * c) (-0) (a * 0) (2 * c) (-0) (-a * 0) (2 * c) = (0 : Int) := by
  rw [r1_ballbot_zenith_det_exact a c 0]
  exact zexpr_eq (env2 a c) (e1 := Zm (Zm (Zm (Zm (Zc 12) (Zv 0)) (Zc 0)) (Zc 0)) (Zv 1)) (e2 := Zc 0) rfl

theorem r3_sing_ballbot_equator_zero_det (a s : Int) :
    mat3Det (2 * s) 0 (2 * 0) (-s) (a * s) (2 * 0) (-s) (-a * s) (2 * 0) = (0 : Int) := by
  rw [r1_ballbot_zenith_det_exact a 0 s]
  exact zexpr_eq (env2 a s) (e1 := Zm (Zm (Zm (Zm (Zc 12) (Zv 0)) (Zv 1)) (Zv 1)) (Zc 0)) (e2 := Zc 0) rfl

/-! ### Controlled Nullspace Preload 1-D Placement, Minimax & Kamm Friction-Circle Bounds -/

theorem r3_preload_sq_eq_center_dist_sq {sig u a : Int} (hsig : sig * sig = (1 : Int)) :
    (u + sig * a) * (u + sig * a) = (a - (-(sig * u))) * (a - (-(sig * u))) := by
  have h1 : (u + sig * a) * (u + sig * a) = u * u + 2 * sig * u * a + (sig * sig) * (a * a) :=
    zexpr_eq (env3 sig u a)
      (e1 := Zsq (Za (Zv 1) (Zm (Zv 0) (Zv 2))))
      (e2 := Za (Za (Zsq (Zv 1)) (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2))) (Zm (Zsq (Zv 0)) (Zsq (Zv 2)))) rfl
  have h2 : (a - (-(sig * u))) * (a - (-(sig * u))) = a * a + 2 * sig * u * a + (sig * sig) * (u * u) :=
    zexpr_eq (env3 sig u a)
      (e1 := Zsq (Zs (Zv 2) (Zn (Zm (Zv 0) (Zv 1)))))
      (e2 := Za (Za (Zsq (Zv 2)) (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2))) (Zm (Zsq (Zv 0)) (Zsq (Zv 1)))) rfl
  rw [h1, h2, hsig]
  exact zexpr_eq (env3 sig u a)
    (e1 := Za (Za (Zsq (Zv 1)) (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2))) (Zm (Zc 1) (Zsq (Zv 2))))
    (e2 := Za (Za (Zsq (Zv 2)) (Zm (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2))) (Zm (Zc 1) (Zsq (Zv 1)))) rfl

theorem r3_preload_centers_sum_zero (vx vy w : Int) :
    (-(mecMP1 vx vy w)) + mecMP2 vx vy w + mecMP3 vx vy w + (-(mecMP4 vx vy w)) = (0 : Int) :=
  zexpr_eq (env3 vx vy w)
    (e1 := Za (Za (Za (Zn (Zs (Zs (Zv 0) (Zv 1)) (Zv 2)))
                      (Zs (Za (Zv 0) (Zv 1)) (Zv 2)))
                  (Za (Zs (Zv 0) (Zv 1)) (Zv 2)))
              (Zn (Za (Za (Zv 0) (Zv 1)) (Zv 2))))
    (e2 := Zc 0) rfl

theorem r3_preload_minimax_pair_lower_bound {a ci cj M : Int}
    (h1 : a - cj ≤ M) (h2 : ci - a ≤ M) :
    ci - cj ≤ 2 * M := by
  have hadd := int_add_le_add_both_af h1 h2
  have eqL : (a - cj) + (ci - a) = ci - cj :=
    zexpr_eq (env3 a ci cj) (e1 := Za (Zs (Zv 0) (Zv 2)) (Zs (Zv 1) (Zv 0))) (e2 := Zs (Zv 1) (Zv 2)) rfl
  have eqR : M + M = 2 * M :=
    zexpr_eq (env2 M 0) (e1 := Za (Zv 0) (Zv 0)) (e2 := Zm (Zc 2) (Zv 0)) rfl
  rw [eqL, eqR] at hadd
  exact hadd

theorem r3_preload_midpoint_achieves_minimax {cmin cmax ci : Int}
    (hlo : cmin ≤ ci) (hhi : ci ≤ cmax) :
    -(cmax - cmin) ≤ (cmin + cmax) - 2 * ci ∧ (cmin + cmax) - 2 * ci ≤ cmax - cmin := by
  apply And.intro
  · have h1 : (0 : Int) ≤ 2 * (cmax - ci) :=
      int_mul_nonneg_af (by decide) (int_sub_nonneg_of_le_af hhi)
    have eq : ((cmin + cmax) - 2 * ci) - (-(cmax - cmin)) = 2 * (cmax - ci) :=
      zexpr_eq (env3 cmin cmax ci)
        (e1 := Zs (Zs (Za (Zv 0) (Zv 1)) (Zm (Zc 2) (Zv 2))) (Zn (Zs (Zv 1) (Zv 0))))
        (e2 := Zm (Zc 2) (Zs (Zv 1) (Zv 2))) rfl
    rw [← eq] at h1
    exact int_le_of_sub_nonneg_af h1
  · have h2 : (0 : Int) ≤ 2 * (ci - cmin) :=
      int_mul_nonneg_af (by decide) (int_sub_nonneg_of_le_af hlo)
    have eq : (cmax - cmin) - ((cmin + cmax) - 2 * ci) = 2 * (ci - cmin) :=
      zexpr_eq (env3 cmin cmax ci)
        (e1 := Zs (Zs (Zv 1) (Zv 0)) (Zs (Za (Zv 0) (Zv 1)) (Zm (Zc 2) (Zv 2))))
        (e2 := Zm (Zc 2) (Zs (Zv 2) (Zv 0))) rfl
    rw [← eq] at h2
    exact int_le_of_sub_nonneg_af h2

def intMax2 (a b : Int) : Int := if a ≤ b then b else a
def intMax4 (a b c d : Int) : Int := intMax2 (intMax2 a b) (intMax2 c d)

theorem r3_kamm_helly_1d_4wheel_necessity {a c1 c2 c3 c4 F1 F2 F3 F4 : Int}
    (hl1 : c1 - F1 ≤ a) (hu1 : a ≤ c1 + F1)
    (hl2 : c2 - F2 ≤ a) (hu2 : a ≤ c2 + F2)
    (hl3 : c3 - F3 ≤ a) (hu3 : a ≤ c3 + F3)
    (hl4 : c4 - F4 ≤ a) (hu4 : a ≤ c4 + F4) :
    c1 - c2 ≤ F1 + F2 ∧ c2 - c1 ≤ F2 + F1 ∧
    c1 - c3 ≤ F1 + F3 ∧ c3 - c1 ≤ F3 + F1 ∧
    c1 - c4 ≤ F1 + F4 ∧ c4 - c1 ≤ F4 + F1 ∧
    c2 - c3 ≤ F2 + F3 ∧ c3 - c2 ≤ F3 + F2 ∧
    c2 - c4 ≤ F2 + F4 ∧ c4 - c2 ≤ F4 + F2 ∧
    c3 - c4 ≤ F3 + F4 ∧ c4 - c3 ≤ F4 + F3 := by
  have pair : ∀ {ci cj Fi Fj : Int}, ci - Fi ≤ a → a ≤ cj + Fj → ci - cj ≤ Fi + Fj := by
    intro ci cj Fi Fj hli huj
    have htr := int_le_trans_af hli huj
    have hsub := int_sub_nonneg_of_le_af htr
    have eq : (cj + Fj) - (ci - Fi) = (Fi + Fj) - (ci - cj) :=
      zexpr_eq (env4 ci cj Fi Fj)
        (e1 := Zs (Za (Zv 1) (Zv 3)) (Zs (Zv 0) (Zv 2)))
        (e2 := Zs (Za (Zv 2) (Zv 3)) (Zs (Zv 0) (Zv 1))) rfl
    rw [eq] at hsub
    exact int_le_of_sub_nonneg_af hsub
  exact And.intro (pair hl1 hu2) (And.intro (pair hl2 hu1)
       (And.intro (pair hl1 hu3) (And.intro (pair hl3 hu1)
       (And.intro (pair hl1 hu4) (And.intro (pair hl4 hu1)
       (And.intro (pair hl2 hu3) (And.intro (pair hl3 hu2)
       (And.intro (pair hl2 hu4) (And.intro (pair hl4 hu2)
       (And.intro (pair hl3 hu4) (pair hl4 hu3)))))))))))

theorem r3_kamm_helly_1d_4wheel_sufficiency {c1 c2 c3 c4 F1 F2 F3 F4 : Int}
    (h11 : (0 : Int) ≤ F1) (h22 : (0 : Int) ≤ F2) (h33 : (0 : Int) ≤ F3) (h44 : (0 : Int) ≤ F4)
    (h12 : c1 - c2 ≤ F1 + F2) (h21 : c2 - c1 ≤ F2 + F1)
    (h13 : c1 - c3 ≤ F1 + F3) (h31 : c3 - c1 ≤ F3 + F1)
    (h14 : c1 - c4 ≤ F1 + F4) (h41 : c4 - c1 ≤ F4 + F1)
    (h23 : c2 - c3 ≤ F2 + F3) (h32 : c3 - c2 ≤ F3 + F2)
    (h24 : c2 - c4 ≤ F2 + F4) (h42 : c4 - c2 ≤ F4 + F2)
    (h34 : c3 - c4 ≤ F3 + F4) (h43 : c4 - c3 ≤ F4 + F3) :
    let a0 := intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4)
    (c1 - F1 ≤ a0 ∧ a0 ≤ c1 + F1) ∧
    (c2 - F2 ≤ a0 ∧ a0 ≤ c2 + F2) ∧
    (c3 - F3 ≤ a0 ∧ a0 ≤ c3 + F3) ∧
    (c4 - F4 ≤ a0 ∧ a0 ≤ c4 + F4) := by
  have to_le : ∀ {ci cj Fi Fj : Int}, ci - cj ≤ Fi + Fj → ci - Fi ≤ cj + Fj := by
    intro ci cj Fi Fj h
    have hsub := int_sub_nonneg_of_le_af h
    have eq : (Fi + Fj) - (ci - cj) = (cj + Fj) - (ci - Fi) :=
      zexpr_eq (env4 ci cj Fi Fj)
        (e1 := Zs (Za (Zv 2) (Zv 3)) (Zs (Zv 0) (Zv 1)))
        (e2 := Zs (Za (Zv 1) (Zv 3)) (Zs (Zv 0) (Zv 2))) rfl
    rw [eq] at hsub
    exact int_le_of_sub_nonneg_af hsub
  have self_le : ∀ {c F : Int}, (0 : Int) ≤ F → c - F ≤ c + F := by
    intro c F hF
    have h2F := int_add_le_add_both_af hF hF
    rw [int_add_zero_af] at h2F
    have eq : (c + F) - (c - F) = F + F :=
      zexpr_eq (env2 c F) (e1 := Zs (Za (Zv 0) (Zv 1)) (Zs (Zv 0) (Zv 1))) (e2 := Za (Zv 1) (Zv 1)) rfl
    rw [← eq] at h2F
    exact int_le_of_sub_nonneg_af h2F
  have hl1 : c1 - F1 ≤ intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) :=
    int_le_trans_af (int_max2_ge_left_af (c1 - F1) (c2 - F2)) (int_max2_ge_left_af _ _)
  have hl2 : c2 - F2 ≤ intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) :=
    int_le_trans_af (int_max2_ge_right_af (c1 - F1) (c2 - F2)) (int_max2_ge_left_af _ _)
  have hl3 : c3 - F3 ≤ intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) :=
    int_le_trans_af (int_max2_ge_left_af (c3 - F3) (c4 - F4)) (int_max2_ge_right_af _ _)
  have hl4 : c4 - F4 ≤ intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) :=
    int_le_trans_af (int_max2_ge_right_af (c3 - F3) (c4 - F4)) (int_max2_ge_right_af _ _)
  have hu1 : intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) ≤ c1 + F1 :=
    int_max2_le_of_le_af
      (int_max2_le_of_le_af (self_le h11) (to_le h21))
      (int_max2_le_of_le_af (to_le h31) (to_le h41))
  have hu2 : intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) ≤ c2 + F2 :=
    int_max2_le_of_le_af
      (int_max2_le_of_le_af (to_le h12) (self_le h22))
      (int_max2_le_of_le_af (to_le h32) (to_le h42))
  have hu3 : intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) ≤ c3 + F3 :=
    int_max2_le_of_le_af
      (int_max2_le_of_le_af (to_le h13) (to_le h23))
      (int_max2_le_of_le_af (self_le h33) (to_le h43))
  have hu4 : intMax4 (c1 - F1) (c2 - F2) (c3 - F3) (c4 - F4) ≤ c4 + F4 :=
    int_max2_le_of_le_af
      (int_max2_le_of_le_af (to_le h14) (to_le h24))
      (int_max2_le_of_le_af (to_le h34) (self_le h44))
  exact And.intro (And.intro hl1 hu1) (And.intro (And.intro hl2 hu2)
       (And.intro (And.intro hl3 hu3) (And.intro hl4 hu4)))

theorem r3_kamm_2d_margin_monotone {F f g : Int} (h : f * f ≤ g * g) :
    F * F - g * g ≤ F * F - f * f := by
  have hsub := int_sub_nonneg_of_le_af h
  have eq : (F * F - f * f) - (F * F - g * g) = g * g - f * f :=
    zexpr_eq (env3 F f g)
      (e1 := Zs (Zs (Zsq (Zv 0)) (Zsq (Zv 1))) (Zs (Zsq (Zv 0)) (Zsq (Zv 2))))
      (e2 := Zs (Zsq (Zv 2)) (Zsq (Zv 1))) rfl
  rw [← eq] at hsub
  exact int_le_of_sub_nonneg_af hsub

theorem r3_kamm_2d_stricter_than_1d {u fp F : Int} (hfp : fp ≠ (0 : Int)) (hk : u * u + fp * fp ≤ F * F) :
    u * u < F * F := by
  have hpos := int_sq_pos_of_ne_zero_af hfp
  have hlt := int_add_lt_add_left_af hpos (u * u)
  rw [int_add_zero_af] at hlt
  exact int_lt_of_lt_of_le_af hlt hk

theorem r3_kamm_total_energy_ceiling {vx vy w a F : Int}
    (h1 : (mecMP1 vx vy w + a) * (mecMP1 vx vy w + a) ≤ F * F)
    (h2 : (mecMP2 vx vy w - a) * (mecMP2 vx vy w - a) ≤ F * F)
    (h3 : (mecMP3 vx vy w - a) * (mecMP3 vx vy w - a) ≤ F * F)
    (h4 : (mecMP4 vx vy w + a) * (mecMP4 vx vy w + a) ≤ F * F) :
    normSq3 vx vy w + a * a ≤ F * F := by
  have hsum12 := int_add_le_add_both_af h1 h2
  have hsum34 := int_add_le_add_both_af h3 h4
  have hsum := int_add_le_add_both_af hsum12 hsum34
  have eqL : ((mecMP1 vx vy w + a) * (mecMP1 vx vy w + a) + (mecMP2 vx vy w - a) * (mecMP2 vx vy w - a)) +
             ((mecMP3 vx vy w - a) * (mecMP3 vx vy w - a) + (mecMP4 vx vy w + a) * (mecMP4 vx vy w + a)) =
             4 * (normSq3 vx vy w + a * a) := by
    have hp := r2_mec_pythagorean_minimum_slip_eq vx vy w a
    rw [r2_mec_mp_norm_sq vx vy w] at hp
    have assoc4 : ((mecMP1 vx vy w + a) * (mecMP1 vx vy w + a) + (mecMP2 vx vy w - a) * (mecMP2 vx vy w - a)) +
                  ((mecMP3 vx vy w - a) * (mecMP3 vx vy w - a) + (mecMP4 vx vy w + a) * (mecMP4 vx vy w + a)) =
                  normSq4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a) :=
      zexpr_eq (env4 (mecMP1 vx vy w + a) (mecMP2 vx vy w - a) (mecMP3 vx vy w - a) (mecMP4 vx vy w + a))
        (e1 := Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3))))
        (e2 := Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) rfl
    rw [assoc4, hp]
    exact zexpr_eq (env2 (normSq3 vx vy w) a)
      (e1 := Za (Zm (Zc 4) (Zv 0)) (Zm (Zm (Zc 4) (Zv 1)) (Zv 1)))
      (e2 := Zm (Zc 4) (Za (Zv 0) (Zsq (Zv 1)))) rfl
  have eqR : (F * F + F * F) + (F * F + F * F) = 4 * (F * F) :=
    zexpr_eq (env2 F 0)
      (e1 := Za (Za (Zsq (Zv 0)) (Zsq (Zv 0))) (Za (Zsq (Zv 0)) (Zsq (Zv 0))))
      (e2 := Zm (Zc 4) (Zsq (Zv 0))) rfl
  rw [eqL, eqR] at hsum
  exact int_le_of_mul_pos_le_af (by decide) hsum

theorem r3_kamm_diag_witness_zero_crossing :
    mecMP1 2 2 0 = (0 : Int) ∧ mecMP2 2 2 0 = (4 : Int) ∧
    mecMP3 2 2 0 = (0 : Int) ∧ mecMP4 2 2 0 = (4 : Int) :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))

theorem r3_kamm_diag_witness_preload_safe :
    let u1 := mecMP1 2 2 0 + 1
    let u2 := mecMP2 2 2 0 - 1
    let u3 := mecMP3 2 2 0 - 1
    let u4 := mecMP4 2 2 0 + 1
    mecFwdVx u1 u2 u3 u4 = (8 : Int) ∧ mecFwdVy u1 u2 u3 u4 = (8 : Int) ∧ mecFwdW u1 u2 u3 u4 = (0 : Int) ∧
    (0 : Int) < u1 * u1 ∧ (0 : Int) < u2 * u2 ∧ (0 : Int) < u3 * u3 ∧ (0 : Int) < u4 * u4 ∧
    u1 * u1 ≤ 36 ∧ u2 * u2 ≤ 36 ∧ u3 * u3 ≤ 36 ∧ u4 * u4 ≤ 36 :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
  (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
  (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide))))))))))

theorem r3_kamm_diag_witness_overpreload_violates :
    (mecMP4 2 2 0 + 3) * (mecMP4 2 2 0 + 3) = (49 : Int) ∧ (36 : Int) < (mecMP4 2 2 0 + 3) * (mecMP4 2 2 0 + 3) :=
  And.intro (by decide) (by decide)

theorem r3_kamm_empty_window_obstruction {a : Int}
    (hk2 : -(9 : Int) ≤ 8 - a ∧ 8 - a ≤ (9 : Int))
    (hk4 : -(9 : Int) ≤ 8 + a ∧ 8 + a ≤ (9 : Int)) :
    a * a < (2 : Int) * 2 := by
  have hlo : -(1 : Int) ≤ a := by
    have hsub := int_sub_nonneg_of_le_af hk2.2
    have eq : (9 : Int) - (8 - a) = a - (-(1 : Int)) :=
      zexpr_eq (env2 a 0) (e1 := Zs (Zc 9) (Zs (Zc 8) (Zv 0))) (e2 := Zs (Zv 0) (Zn (Zc 1))) rfl
    rw [eq] at hsub
    exact int_le_of_sub_nonneg_af hsub
  have hhi : a ≤ (1 : Int) := by
    have hsub := int_sub_nonneg_of_le_af hk4.2
    have eq : (9 : Int) - (8 + a) = (1 : Int) - a :=
      zexpr_eq (env2 a 0) (e1 := Zs (Zc 9) (Za (Zc 8) (Zv 0))) (e2 := Zs (Zc 1) (Zv 0)) rfl
    rw [eq] at hsub
    exact int_le_of_sub_nonneg_af hsub
  have hsq : a * a ≤ (1 : Int) * 1 := int_sq_le_sq_of_bounds_af hlo hhi
  exact int_lt_of_le_of_lt_af hsq (by decide)

theorem r3_kamm_forced_negative_nonneg_violates {a : Int} (ha : (0 : Int) ≤ a) :
    (4 : Int) < (mecMP1 1 (-1) (-1) + a) * (mecMP1 1 (-1) (-1) + a) := by
  have h1 : mecMP1 1 (-1) (-1) = (3 : Int) := by decide
  rw [h1]
  have h3 : (3 : Int) ≤ 3 + a := by
    have t := int_add_le_add_left_af ha 3
    rw [int_add_zero_af] at t
    exact t
  have hsq : (3 : Int) * 3 ≤ (3 + a) * (3 + a) :=
    int_le_trans_af (int_mul_le_mul_of_nonneg_left_af (by decide) h3)
                    (int_mul_le_mul_of_nonneg_right_af (int_le_trans_af (by decide) h3) h3)
  exact int_lt_of_lt_of_le_af (by decide) hsq

theorem r3_kamm_forced_negative_alpha_neg1_feasible :
    let u1 := mecMP1 1 (-1) (-1) + (-1)
    let u2 := mecMP2 1 (-1) (-1) - (-1)
    let u3 := mecMP3 1 (-1) (-1) - (-1)
    let u4 := mecMP4 1 (-1) (-1) + (-1)
    u1 * u1 ≤ 4 ∧ u2 * u2 ≤ 4 ∧ u3 * u3 ≤ 4 ∧ u4 * u4 ≤ 4 ∧
    (0 : Int) < u1 * u1 ∧ (0 : Int) < u2 * u2 ∧ (0 : Int) < u3 * u3 ∧ (0 : Int) < u4 * u4 :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
  (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))))))

theorem r3_kamm_counterexample_zero_feasible :
    mecMP1 11 0 0 * mecMP1 11 0 0 ≤ 144 ∧ (4 : Int) < mecMP1 11 0 0 * mecMP1 11 0 0 ∧
    mecMP2 11 0 0 * mecMP2 11 0 0 ≤ 144 ∧ (4 : Int) < mecMP2 11 0 0 * mecMP2 11 0 0 :=
  And.intro (by decide) (And.intro (by decide) (And.intro (by decide) (by decide)))

theorem r3_kamm_2d_lateral_rejects_scalar_safe :
    (5 : Int) * 5 ≤ 6 * 6 ∧ (6 : Int) * 6 < 5 * 5 + 4 * 4 :=
  And.intro (by decide) (by decide)

/-! ## Section 4 (R4): Programmable Hexagonal Active Roller-Bed Vector-Field Superposition & Overlap Obstruction -/

def hexNormSq (q r : Int) : Int := q * q + q * r + r * r
def hexScaledX (q r : Int) : Int := 2 * q + r
def hexScaledY3 (r : Int) : Int := r

theorem r4_hex_scaled_norm_sq_exact (q r : Int) :
    hexScaledX q r * hexScaledX q r + 3 * hexScaledY3 r * hexScaledY3 r = 4 * hexNormSq q r :=
  zexpr_eq (env2 q r)
    (e1 := Za (Zsq (Za (Zm (Zc 2) (Zv 0)) (Zv 1))) (Zm (Zm (Zc 3) (Zv 1)) (Zv 1)))
    (e2 := Zm (Zc 4) (Za (Za (Zsq (Zv 0)) (Zm (Zv 0) (Zv 1))) (Zsq (Zv 1)))) rfl

theorem r4_hex_eisenstein_nonneg (q r : Int) : (0 : Int) ≤ hexNormSq q r := by
  have h1 : (0 : Int) ≤ hexScaledX q r * hexScaledX q r := int_sq_nonneg_af (hexScaledX q r)
  have h2 : (0 : Int) ≤ 3 * hexScaledY3 r * hexScaledY3 r := by
    have hsq := int_sq_nonneg_af r
    have hm := int_mul_nonneg_af (by decide : (0 : Int) ≤ 3) hsq
    have eq : (3 : Int) * (r * r) = 3 * hexScaledY3 r * hexScaledY3 r :=
      zexpr_eq (env2 r 0) (e1 := Zm (Zc 3) (Zsq (Zv 0))) (e2 := Zm (Zm (Zc 3) (Zv 0)) (Zv 0)) rfl
    rw [eq] at hm
    exact hm
  have hsum := int_add_le_add_both_af h1 h2
  rw [int_add_zero_af, r4_hex_scaled_norm_sq_exact q r] at hsum
  have h4 : (4 : Int) * (0 : Int) ≤ (4 : Int) * hexNormSq q r := by
    rw [int_mul_zero_af]
    exact hsum
  exact int_le_of_mul_pos_le_af (by decide) h4

theorem r4_hex_eisenstein_pos_of_r_ne_zero {q r : Int} (hr : r ≠ (0 : Int)) :
    (0 : Int) < hexNormSq q r := by
  have h1 : (0 : Int) ≤ hexScaledX q r * hexScaledX q r := int_sq_nonneg_af (hexScaledX q r)
  have h2 : (0 : Int) < 3 * hexScaledY3 r * hexScaledY3 r := by
    have hsq := int_sq_pos_of_ne_zero_af hr
    have hm := int_mul_pos_af (by decide : (0 : Int) < 3) hsq
    have eq : (3 : Int) * (r * r) = 3 * hexScaledY3 r * hexScaledY3 r :=
      zexpr_eq (env2 r 0) (e1 := Zm (Zc 3) (Zsq (Zv 0))) (e2 := Zm (Zm (Zc 3) (Zv 0)) (Zv 0)) rfl
    rw [eq] at hm
    exact hm
  have hsum := int_add_lt_add_of_le_of_lt_af h1 h2
  rw [int_add_zero_af, r4_hex_scaled_norm_sq_exact q r] at hsum
  cases int_lt_or_ge_af 0 (hexNormSq q r) with
  | inl hp => exact hp
  | inr hle =>
      have hmul := int_mul_le_mul_of_nonneg_left_af (by decide : (0 : Int) ≤ 4) hle
      rw [int_mul_zero_af] at hmul
      exact False.elim (int_lt_irrefl_af 0 (int_lt_of_lt_of_le_af hsum hmul))

theorem r4_hex_eisenstein_pos_of_q_ne_zero {q r : Int} (hq : q ≠ (0 : Int)) :
    (0 : Int) < hexNormSq q r := by
  cases int_lt_or_ge_af 0 r with
  | inl hp => exact r4_hex_eisenstein_pos_of_r_ne_zero (int_ne_zero_of_pos_af hp)
  | inr hle =>
      cases int_lt_or_ge_af r 0 with
      | inl hn => exact r4_hex_eisenstein_pos_of_r_ne_zero (int_ne_zero_of_neg_af hn)
      | inr hge =>
          have hr0 : r = (0 : Int) := int_le_antisymm_af hle hge
          rw [hr0]
          have heq : hexNormSq q 0 = q * q :=
            zexpr_eq (env2 q 0) (e1 := Za (Za (Zsq (Zv 0)) (Zm (Zv 0) (Zc 0))) (Zsq (Zc 0))) (e2 := Zsq (Zv 0)) rfl
          rw [heq]
          exact int_sq_pos_of_ne_zero_af hq

theorem r4_hex_eisenstein_norm_mult (q1 r1 q2 r2 : Int) :
    hexNormSq q1 r1 * hexNormSq q2 r2 =
    hexNormSq (q1 * q2 - r1 * r2) (q1 * r2 + q2 * r1 + r1 * r2) :=
  zexpr_eq (env4 q1 r1 q2 r2)
    (e1 := Zm (Za (Za (Zsq (Zv 0)) (Zm (Zv 0) (Zv 1))) (Zsq (Zv 1)))
              (Za (Za (Zsq (Zv 2)) (Zm (Zv 2) (Zv 3))) (Zsq (Zv 3))))
    (e2 := Za (Za (Zsq (Zs (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3))))
                  (Zm (Zs (Zm (Zv 0) (Zv 2)) (Zm (Zv 1) (Zv 3)))
                      (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) (Zm (Zv 1) (Zv 3)))))
              (Zsq (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 2) (Zv 1))) (Zm (Zv 1) (Zv 3))))) rfl

theorem r4_hex_rot60_isometry (q r : Int) :
    hexNormSq (-r) (q + r) = hexNormSq q r :=
  zexpr_eq (env2 q r)
    (e1 := Za (Za (Zsq (Zn (Zv 1))) (Zm (Zn (Zv 1)) (Za (Zv 0) (Zv 1)))) (Zsq (Za (Zv 0) (Zv 1))))
    (e2 := Za (Za (Zsq (Zv 0)) (Zm (Zv 0) (Zv 1))) (Zsq (Zv 1))) rfl

theorem r4_hex_rosette_centroid_zero :
    ((1 : Int) + 0 + (-1) + (-1) + 0 + 1) = (0 : Int) ∧
    ((0 : Int) + 1 + 1 + 0 + (-1) + (-1)) = (0 : Int) :=
  And.intro (by decide) (by decide)

theorem r4_hex_rosette_inertia_24 :
    4 * hexNormSq 0 0 + 4 * hexNormSq 1 0 + 4 * hexNormSq 0 1 +
    4 * hexNormSq (-1) 1 + 4 * hexNormSq (-1) 0 + 4 * hexNormSq 0 (-1) +
    4 * hexNormSq 1 (-1) = (24 : Int) := by decide

def affineVx (vpX w _x _cx y cy : Int) : Int := vpX - w * (y - cy)
def affineVy (vpY w x cx _y _cy : Int) : Int := vpY + w * (x - cx)

theorem r4_affine_zero_radial_stretch (vpX vpY w cx cy x1 y1 x2 y2 : Int) :
    (affineVx vpX w x1 cx y1 cy - affineVx vpX w x2 cx y2 cy) * (x1 - x2) +
    (affineVy vpY w x1 cx y1 cy - affineVy vpY w x2 cx y2 cy) * (y1 - y2) = (0 : Int) :=
  zexpr_eq (env9 vpX vpY w cx cy x1 y1 x2 y2)
    (e1 := Za (Zm (Zs (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 6) (Zv 4))))
                      (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 8) (Zv 4)))))
                  (Zs (Zv 5) (Zv 7)))
              (Zm (Zs (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 5) (Zv 3))))
                      (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 7) (Zv 3)))))
                  (Zs (Zv 6) (Zv 8))))
    (e2 := Zc 0) rfl

theorem r4_affine_zsqrt3_zero_radial_stretch (w dq dr : Int) :
    (-(w * dr)) * (2 * dq + dr) + (w * (2 * dq + dr)) * dr = (0 : Int) :=
  zexpr_eq (env3 w dq dr)
    (e1 := Za (Zm (Zn (Zm (Zv 0) (Zv 2))) (Za (Zm (Zc 2) (Zv 1)) (Zv 2)))
              (Zm (Zm (Zv 0) (Za (Zm (Zc 2) (Zv 1)) (Zv 2))) (Zv 2)))
    (e2 := Zc 0) rfl

theorem r4_affine_tangential_identity (vpX vpY w cx cy x1 y1 x2 y2 : Int) :
    (affineVx vpX w x1 cx y1 cy - affineVx vpX w x2 cx y2 cy) * (-(y1 - y2)) +
    (affineVy vpY w x1 cx y1 cy - affineVy vpY w x2 cx y2 cy) * (x1 - x2) =
    w * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) :=
  zexpr_eq (env9 vpX vpY w cx cy x1 y1 x2 y2)
    (e1 := Za (Zm (Zs (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 6) (Zv 4))))
                      (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 8) (Zv 4)))))
                  (Zn (Zs (Zv 6) (Zv 8))))
              (Zm (Zs (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 5) (Zv 3))))
                      (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 7) (Zv 3)))))
                  (Zs (Zv 5) (Zv 7))))
    (e2 := Zm (Zv 2) (Za (Zsq (Zs (Zv 5) (Zv 7))) (Zsq (Zs (Zv 6) (Zv 8))))) rfl

theorem r4_affine_zsqrt3_tangential_identity (w dq dr : Int) :
    3 * (-(w * dr)) * (-dr) + (w * (2 * dq + dr)) * (2 * dq + dr) = 4 * w * hexNormSq dq dr :=
  zexpr_eq (env3 w dq dr)
    (e1 := Za (Zm (Zm (Zc 3) (Zn (Zm (Zv 0) (Zv 2)))) (Zn (Zv 2)))
              (Zm (Zm (Zv 0) (Za (Zm (Zc 2) (Zv 1)) (Zv 2))) (Za (Zm (Zc 2) (Zv 1)) (Zv 2))))
    (e2 := Zm (Zm (Zc 4) (Zv 0)) (Za (Za (Zsq (Zv 1)) (Zm (Zv 1) (Zv 2))) (Zsq (Zv 2)))) rfl

theorem r4_affine_relative_speed_sq (vpX vpY w cx cy x1 y1 x2 y2 : Int) :
    (affineVx vpX w x1 cx y1 cy - affineVx vpX w x2 cx y2 cy) *
    (affineVx vpX w x1 cx y1 cy - affineVx vpX w x2 cx y2 cy) +
    (affineVy vpY w x1 cx y1 cy - affineVy vpY w x2 cx y2 cy) *
    (affineVy vpY w x1 cx y1 cy - affineVy vpY w x2 cx y2 cy) =
    w * w * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) :=
  zexpr_eq (env9 vpX vpY w cx cy x1 y1 x2 y2)
    (e1 := Za (Zsq (Zs (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 6) (Zv 4))))
                       (Zs (Zv 0) (Zm (Zv 2) (Zs (Zv 8) (Zv 4))))))
              (Zsq (Zs (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 5) (Zv 3))))
                       (Za (Zv 1) (Zm (Zv 2) (Zs (Zv 7) (Zv 3)))))))
    (e2 := Zm (Zsq (Zv 2)) (Za (Zsq (Zs (Zv 5) (Zv 7))) (Zsq (Zs (Zv 6) (Zv 8))))) rfl

theorem r4_affine_zsqrt3_relative_speed_sq (w dq dr : Int) :
    3 * (-(w * dr)) * (-(w * dr)) + (w * (2 * dq + dr)) * (w * (2 * dq + dr)) =
    4 * w * w * hexNormSq dq dr :=
  zexpr_eq (env3 w dq dr)
    (e1 := Za (Zm (Zm (Zc 3) (Zn (Zm (Zv 0) (Zv 2)))) (Zn (Zm (Zv 0) (Zv 2))))
              (Zsq (Zm (Zv 0) (Za (Zm (Zc 2) (Zv 1)) (Zv 2)))))
    (e2 := Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Za (Za (Zsq (Zv 1)) (Zm (Zv 1) (Zv 2))) (Zsq (Zv 2)))) rfl

theorem r4_rosette_sum_velocity_exact (vpX vpY w : Int) :
    (affineVx vpX w 0 0 0 0 + affineVx vpX w 2 0 0 0 + affineVx vpX w 1 0 1 0 +
     affineVx vpX w (-1) 0 1 0 + affineVx vpX w (-2) 0 0 0 + affineVx vpX w (-1) 0 (-1) 0 +
     affineVx vpX w 1 0 (-1) 0 = 7 * vpX) ∧
    (affineVy vpY w 0 0 0 0 + affineVy vpY w 2 0 0 0 + affineVy vpY w 1 0 1 0 +
     affineVy vpY w (-1) 0 1 0 + affineVy vpY w (-2) 0 0 0 + affineVy vpY w (-1) 0 (-1) 0 +
     affineVy vpY w 1 0 (-1) 0 = 7 * vpY) :=
  And.intro
    (zexpr_eq (env3 vpX vpY w)
      (e1 := Za (Za (Za (Za (Za (Za (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc 0) (Zc 0))))
                                    (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc 0) (Zc 0)))))
                                (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc 1) (Zc 0)))))
                            (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc 1) (Zc 0)))))
                        (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc 0) (Zc 0)))))
                    (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc (-1)) (Zc 0)))))
                (Zs (Zv 0) (Zm (Zv 2) (Zs (Zc (-1)) (Zc 0)))))
      (e2 := Zm (Zc 7) (Zv 0)) rfl)
    (zexpr_eq (env3 vpX vpY w)
      (e1 := Za (Za (Za (Za (Za (Za (Za (Zv 1) (Zm (Zv 2) (Zs (Zc 0) (Zc 0))))
                                    (Za (Zv 1) (Zm (Zv 2) (Zs (Zc 2) (Zc 0)))))
                                (Za (Zv 1) (Zm (Zv 2) (Zs (Zc 1) (Zc 0)))))
                            (Za (Zv 1) (Zm (Zv 2) (Zs (Zc (-1)) (Zc 0)))))
                        (Za (Zv 1) (Zm (Zv 2) (Zs (Zc (-2)) (Zc 0)))))
                    (Za (Zv 1) (Zm (Zv 2) (Zs (Zc (-1)) (Zc 0)))))
                (Za (Zv 1) (Zm (Zv 2) (Zs (Zc 1) (Zc 0)))))
      (e2 := Zm (Zc 7) (Zv 1)) rfl)

theorem r4_rosette_torque_inertia_exact (vpX vpY w : Int) :
    (0 * (vpY + w * 0) - 3 * 0 * (vpX - w * 0)) +
    (2 * (vpY + w * 2) - 3 * 0 * (vpX - w * 0)) +
    (1 * (vpY + w * 1) - 3 * 1 * (vpX - w * 1)) +
    ((-1) * (vpY + w * (-1)) - 3 * 1 * (vpX - w * 1)) +
    ((-2) * (vpY + w * (-2)) - 3 * 0 * (vpX - w * 0)) +
    ((-1) * (vpY + w * (-1)) - 3 * (-1) * (vpX - w * (-1))) +
    (1 * (vpY + w * 1) - 3 * (-1) * (vpX - w * (-1))) = 24 * w :=
  zexpr_eq (env3 vpX vpY w)
    (e1 := Za (Za (Za (Za (Za (Za
      (Zs (Zm (Zc 0) (Za (Zv 1) (Zm (Zv 2) (Zc 0)))) (Zm (Zm (Zc 3) (Zc 0)) (Zs (Zv 0) (Zm (Zv 2) (Zc 0)))))
      (Zs (Zm (Zc 2) (Za (Zv 1) (Zm (Zv 2) (Zc 2)))) (Zm (Zm (Zc 3) (Zc 0)) (Zs (Zv 0) (Zm (Zv 2) (Zc 0))))))
      (Zs (Zm (Zc 1) (Za (Zv 1) (Zm (Zv 2) (Zc 1)))) (Zm (Zm (Zc 3) (Zc 1)) (Zs (Zv 0) (Zm (Zv 2) (Zc 1))))))
      (Zs (Zm (Zc (-1)) (Za (Zv 1) (Zm (Zv 2) (Zc (-1))))) (Zm (Zm (Zc 3) (Zc 1)) (Zs (Zv 0) (Zm (Zv 2) (Zc 1))))))
      (Zs (Zm (Zc (-2)) (Za (Zv 1) (Zm (Zv 2) (Zc (-2))))) (Zm (Zm (Zc 3) (Zc 0)) (Zs (Zv 0) (Zm (Zv 2) (Zc 0))))))
      (Zs (Zm (Zc (-1)) (Za (Zv 1) (Zm (Zv 2) (Zc (-1))))) (Zm (Zm (Zc 3) (Zc (-1))) (Zs (Zv 0) (Zm (Zv 2) (Zc (-1)))))))
      (Zs (Zm (Zc 1) (Za (Zv 1) (Zm (Zv 2) (Zc 1)))) (Zm (Zm (Zc 3) (Zc (-1))) (Zs (Zv 0) (Zm (Zv 2) (Zc (-1)))))))
    (e2 := Zm (Zc 24) (Zv 2)) rfl

theorem r4_centroid_offset_torque_leak (dx dy vpX vpY w x1 y1 x2 y2 : Int)
    (hx : x1 + x2 = dx) (hy : y1 + y2 = dy) :
    (x1 * (vpY + w * x1) - y1 * (vpX - w * y1)) +
    (x2 * (vpY + w * x2) - y2 * (vpX - w * y2)) =
    w * (x1 * x1 + y1 * y1 + x2 * x2 + y2 * y2) + (dx * vpY - dy * vpX) := by
  have h1 : (x1 * (vpY + w * x1) - y1 * (vpX - w * y1)) +
            (x2 * (vpY + w * x2) - y2 * (vpX - w * y2)) =
            w * (x1 * x1 + y1 * y1 + x2 * x2 + y2 * y2) + ((x1 + x2) * vpY - (y1 + y2) * vpX) :=
    zexpr_eq (env7 vpX vpY w x1 y1 x2 y2)
      (e1 := Za (Zs (Zm (Zv 3) (Za (Zv 1) (Zm (Zv 2) (Zv 3)))) (Zm (Zv 4) (Zs (Zv 0) (Zm (Zv 2) (Zv 4)))))
                (Zs (Zm (Zv 5) (Za (Zv 1) (Zm (Zv 2) (Zv 5)))) (Zm (Zv 6) (Zs (Zv 0) (Zm (Zv 2) (Zv 6))))))
      (e2 := Za (Zm (Zv 2) (Za (Za (Za (Zsq (Zv 3)) (Zsq (Zv 4))) (Zsq (Zv 5))) (Zsq (Zv 6))))
                (Zs (Zm (Za (Zv 3) (Zv 5)) (Zv 1)) (Zm (Za (Zv 4) (Zv 6)) (Zv 0)))) rfl
  rw [h1, hx, hy]

def indVec (flag : Bool) (v : Int) : Int := match flag with | true => v | false => 0

theorem r4_disjoint_superposition_selects_A {bA bB : Bool} (hA : bA = true) (hdisj : bA = true → bB = false)
    (vA vB : Int) :
    indVec bA vA + indVec bB vB = vA := by
  rw [hA, hdisj hA]
  exact int_add_zero_af vA

theorem r4_disjoint_superposition_selects_B {bA bB : Bool} (hB : bB = true) (hdisj : bB = true → bA = false)
    (vA vB : Int) :
    indVec bA vA + indVec bB vB = vB := by
  rw [hB, hdisj hB]
  exact int_zero_add_af vB

theorem r4_overlap_apollonius_1d (w v1 v2 : Int) :
    2 * ((w - v1) * (w - v1) + (w - v2) * (w - v2)) =
    (2 * w - v1 - v2) * (2 * w - v1 - v2) + (v1 - v2) * (v1 - v2) :=
  zexpr_eq (env3 w v1 v2)
    (e1 := Zm (Zc 2) (Za (Zsq (Zs (Zv 0) (Zv 1))) (Zsq (Zs (Zv 0) (Zv 2)))))
    (e2 := Za (Zsq (Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2))) (Zsq (Zs (Zv 1) (Zv 2)))) rfl

theorem r4_overlap_apollonius_2d (wx wy v1x v1y v2x v2y : Int) :
    2 * (((wx - v1x) * (wx - v1x) + (wy - v1y) * (wy - v1y)) +
         ((wx - v2x) * (wx - v2x) + (wy - v2y) * (wy - v2y))) =
    ((2 * wx - v1x - v2x) * (2 * wx - v1x - v2x) + (2 * wy - v1y - v2y) * (2 * wy - v1y - v2y)) +
    ((v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y)) :=
  zexpr_eq (env6 wx wy v1x v1y v2x v2y)
    (e1 := Zm (Zc 2) (Za (Za (Zsq (Zs (Zv 0) (Zv 2))) (Zsq (Zs (Zv 1) (Zv 3))))
                         (Za (Zsq (Zs (Zv 0) (Zv 4))) (Zsq (Zs (Zv 1) (Zv 5))))))
    (e2 := Za (Za (Zsq (Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 2)) (Zv 4)))
                  (Zsq (Zs (Zs (Zm (Zc 2) (Zv 1)) (Zv 3)) (Zv 5))))
              (Za (Zsq (Zs (Zv 2) (Zv 4))) (Zsq (Zs (Zv 3) (Zv 5))))) rfl

theorem r4_overlap_scrub_lower_bound_2d (wx wy v1x v1y v2x v2y : Int) :
    (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) ≤
    2 * (((wx - v1x) * (wx - v1x) + (wy - v1y) * (wy - v1y)) +
         ((wx - v2x) * (wx - v2x) + (wy - v2y) * (wy - v2y))) := by
  rw [r4_overlap_apollonius_2d wx wy v1x v1y v2x v2y]
  have hnonneg := int_sum_two_sq_nonneg_af (2 * wx - v1x - v2x) (2 * wy - v1y - v2y)
  have t := int_add_le_add_right_af hnonneg ((v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y))
  rw [int_zero_add_af] at t
  exact t

theorem r4_overlap_scrub_strict_of_conflict_x {wx wy v1x v1y v2x v2y : Int} (hne : v1x ≠ v2x) :
    (0 : Int) < 2 * (((wx - v1x) * (wx - v1x) + (wy - v1y) * (wy - v1y)) +
                     ((wx - v2x) * (wx - v2x) + (wy - v2y) * (wy - v2y))) := by
  have hd : v1x - v2x ≠ (0 : Int) := fun h => hne (int_eq_zero_of_sub_eq_zero_af h)
  have hp : (0 : Int) < (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y) := by
    have h1 := int_sq_pos_of_ne_zero_af hd
    have h2 := int_sq_nonneg_af (v1y - v2y)
    have t := int_add_lt_add_of_lt_of_le_af h1 h2
    rw [int_add_zero_af] at t
    exact t
  exact int_lt_of_lt_of_le_af hp (r4_overlap_scrub_lower_bound_2d wx wy v1x v1y v2x v2y)

theorem r4_overlap_midpoint_uniquely_minimizes {wx wy v1x v1y v2x v2y : Int}
    (heq : 2 * (((wx - v1x) * (wx - v1x) + (wy - v1y) * (wy - v1y)) +
                ((wx - v2x) * (wx - v2x) + (wy - v2y) * (wy - v2y))) =
           (v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y)) :
    2 * wx = v1x + v2x ∧ 2 * wy = v1y + v2y := by
  rw [r4_overlap_apollonius_2d wx wy v1x v1y v2x v2y] at heq
  have h0 : ((2 * wx - v1x - v2x) * (2 * wx - v1x - v2x) + (2 * wy - v1y - v2y) * (2 * wy - v1y - v2y)) +
            ((v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y)) =
            (0 : Int) + ((v1x - v2x) * (v1x - v2x) + (v1y - v2y) * (v1y - v2y)) := by
    rw [int_zero_add_af]
    exact heq
  have hsum0 := int_add_right_cancel_af h0
  have hx0 := int_sum_two_sq_eq_zero_left_af hsum0
  have hy0 := int_sum_two_sq_eq_zero_right_af hsum0
  have hx' : 2 * wx - (v1x + v2x) = (0 : Int) := by
    have eq : 2 * wx - (v1x + v2x) = 2 * wx - v1x - v2x :=
      zexpr_eq (env3 wx v1x v2x)
        (e1 := Zs (Zm (Zc 2) (Zv 0)) (Za (Zv 1) (Zv 2)))
        (e2 := Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2)) rfl
    rw [eq]
    exact hx0
  have hy' : 2 * wy - (v1y + v2y) = (0 : Int) := by
    have eq : 2 * wy - (v1y + v2y) = 2 * wy - v1y - v2y :=
      zexpr_eq (env3 wy v1y v2y)
        (e1 := Zs (Zm (Zc 2) (Zv 0)) (Za (Zv 1) (Zv 2)))
        (e2 := Zs (Zs (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zv 2)) rfl
    rw [eq]
    exact hy0
  exact And.intro (int_eq_zero_of_sub_eq_zero_af hx') (int_eq_zero_of_sub_eq_zero_af hy')

theorem r4_overlap_k3_variance_1d (w v1 v2 v3 : Int) :
    3 * ((w - v1) * (w - v1) + (w - v2) * (w - v2) + (w - v3) * (w - v3)) =
    (3 * w - v1 - v2 - v3) * (3 * w - v1 - v2 - v3) +
    ((v1 - v2) * (v1 - v2) + (v2 - v3) * (v2 - v3) + (v3 - v1) * (v3 - v1)) :=
  zexpr_eq (env4 w v1 v2 v3)
    (e1 := Zm (Zc 3) (Za (Za (Zsq (Zs (Zv 0) (Zv 1))) (Zsq (Zs (Zv 0) (Zv 2)))) (Zsq (Zs (Zv 0) (Zv 3)))))
    (e2 := Za (Zsq (Zs (Zs (Zs (Zm (Zc 3) (Zv 0)) (Zv 1)) (Zv 2)) (Zv 3)))
              (Za (Za (Zsq (Zs (Zv 1) (Zv 2))) (Zsq (Zs (Zv 2) (Zv 3)))) (Zsq (Zs (Zv 3) (Zv 1))))) rfl

theorem r4_nonrigid_radial_shear_stretch_pos {g dx dy : Int} (hg : (0 : Int) < g) (hd : (0 : Int) < dx * dx + dy * dy) :
    (0 : Int) < (g * dx) * dx + (g * dy) * dy := by
  have eq : (g * dx) * dx + (g * dy) * dy = g * (dx * dx + dy * dy) :=
    zexpr_eq (env3 g dx dy)
      (e1 := Za (Zm (Zm (Zv 0) (Zv 1)) (Zv 1)) (Zm (Zm (Zv 0) (Zv 2)) (Zv 2)))
      (e2 := Zm (Zv 0) (Za (Zsq (Zv 1)) (Zsq (Zv 2)))) rfl
  rw [eq]
  exact int_mul_pos_af hg hd

theorem r4_1dof_bed_lateral_residual_pos {vx vy : Int} (hvy : vy ≠ (0 : Int)) :
    (0 : Int) < (vx - vx) * (vx - vx) + (0 - vy) * (0 - vy) := by
  have eq : (vx - vx) * (vx - vx) + (0 - vy) * (0 - vy) = vy * vy :=
    zexpr_eq (env2 vx vy)
      (e1 := Za (Zsq (Zs (Zv 0) (Zv 0))) (Zsq (Zs (Zc 0) (Zv 1))))
      (e2 := Zsq (Zv 1)) rfl
  rw [eq]
  exact int_sq_pos_of_ne_zero_af hvy

/-! ## Section 5 (R5): Exact Cayley Spherical/SE(2) Holonomy -/

theorem r5_cayley_2d_rot_norm_exact (t x y : Int) :
    ((1 - t * t) * x - 2 * t * y) * ((1 - t * t) * x - 2 * t * y) +
    (2 * t * x + (1 - t * t) * y) * (2 * t * x + (1 - t * t) * y) =
    (1 + t * t) * (1 + t * t) * (x * x + y * y) :=
  zexpr_eq (env3 t x y)
    (e1 := Za (Zsq (Zs (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 2))))
              (Zsq (Za (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)))))
    (e2 := Zm (Zsq (Za (Zc 1) (Zsq (Zv 0)))) (Za (Zsq (Zv 1)) (Zsq (Zv 2)))) rfl

theorem r5_cayley_2d_pairwise_dist_invariant (t x1 y1 x2 y2 : Int) :
    (((1 - t * t) * x1 - 2 * t * y1) - ((1 - t * t) * x2 - 2 * t * y2)) *
    (((1 - t * t) * x1 - 2 * t * y1) - ((1 - t * t) * x2 - 2 * t * y2)) +
    ((2 * t * x1 + (1 - t * t) * y1) - (2 * t * x2 + (1 - t * t) * y2)) *
    ((2 * t * x1 + (1 - t * t) * y1) - (2 * t * x2 + (1 - t * t) * y2)) =
    (1 + t * t) * (1 + t * t) * ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) :=
  zexpr_eq (env5 t x1 y1 x2 y2)
    (e1 := Za (Zsq (Zs (Zs (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 2)))
                       (Zs (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 3)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 4)))))
              (Zsq (Zs (Za (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)))
                       (Za (Zm (Zm (Zc 2) (Zv 0)) (Zv 3)) (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 4))))))
    (e2 := Zm (Zsq (Za (Zc 1) (Zsq (Zv 0)))) (Za (Zsq (Zs (Zv 1) (Zv 3))) (Zsq (Zs (Zv 2) (Zv 4))))) rfl

theorem r5_cayley_2d_det_exact (t : Int) :
    (1 - t * t) * (1 - t * t) - (-(2 * t)) * (2 * t) = (1 + t * t) * (1 + t * t) :=
  zexpr_eq (env2 t 0)
    (e1 := Zs (Zsq (Zs (Zc 1) (Zsq (Zv 0)))) (Zm (Zn (Zm (Zc 2) (Zv 0))) (Zm (Zc 2) (Zv 0))))
    (e2 := Zsq (Za (Zc 1) (Zsq (Zv 0)))) rfl

theorem r5_cayley_2d_det_pos (t : Int) :
    (0 : Int) < (1 + t * t) * (1 + t * t) := by
  have h1 : (0 : Int) < 1 + t * t := by
    have t1 := int_add_lt_add_of_lt_of_le_af (by decide : (0 : Int) < 1) (int_sq_nonneg_af t)
    rw [int_add_zero_af] at t1
    exact t1
  exact int_mul_pos_af h1 h1

theorem r5_cayley_3d_expand (t x1 x2 x3 v1 v2 v3 : Int) :
    normSq3 ((1 - t * t) * x1 + 2 * t * v1)
            ((1 - t * t) * x2 + 2 * t * v2)
            ((1 - t * t) * x3 + 2 * t * v3) =
    (1 - t * t) * (1 - t * t) * normSq3 x1 x2 x3 +
    4 * t * (1 - t * t) * (x1 * v1 + x2 * v2 + x3 * v3) +
    4 * t * t * normSq3 v1 v2 v3 :=
  zexpr_eq (env7 t x1 x2 x3 v1 v2 v3)
    (e1 := Za (Za (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 4))))
                  (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 5)))))
              (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 3)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 6)))))
    (e2 := Za (Za (Zm (Zsq (Zs (Zc 1) (Zsq (Zv 0)))) (Za (Za (Zsq (Zv 1)) (Zsq (Zv 2))) (Zsq (Zv 3))))
                  (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zs (Zc 1) (Zsq (Zv 0))))
                      (Za (Za (Zm (Zv 1) (Zv 4)) (Zm (Zv 2) (Zv 5))) (Zm (Zv 3) (Zv 6)))))
              (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Za (Za (Zsq (Zv 4)) (Zsq (Zv 5))) (Zsq (Zv 6))))) rfl

theorem r5_cayley_3d_sphere_homogeneous {t x1 x2 x3 v1 v2 v3 : Int}
    (horth : x1 * v1 + x2 * v2 + x3 * v3 = (0 : Int))
    (hnorm : normSq3 v1 v2 v3 = normSq3 x1 x2 x3) :
    normSq3 ((1 - t * t) * x1 + 2 * t * v1)
            ((1 - t * t) * x2 + 2 * t * v2)
            ((1 - t * t) * x3 + 2 * t * v3) =
    (1 + t * t) * (1 + t * t) * normSq3 x1 x2 x3 := by
  rw [r5_cayley_3d_expand t x1 x2 x3 v1 v2 v3, horth, hnorm]
  exact zexpr_eq (env2 t (normSq3 x1 x2 x3))
    (e1 := Za (Za (Zm (Zsq (Zs (Zc 1) (Zsq (Zv 0)))) (Zv 1))
                  (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zs (Zc 1) (Zsq (Zv 0)))) (Zc 0)))
              (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zv 1)))
    (e2 := Zm (Zsq (Za (Zc 1) (Zsq (Zv 0)))) (Zv 1)) rfl

theorem r5_cayley_4d_expand (t x1 x2 x3 x4 v1 v2 v3 v4 : Int) :
    normSq4 ((1 - t * t) * x1 + 2 * t * v1)
            ((1 - t * t) * x2 + 2 * t * v2)
            ((1 - t * t) * x3 + 2 * t * v3)
            ((1 - t * t) * x4 + 2 * t * v4) =
    (1 - t * t) * (1 - t * t) * normSq4 x1 x2 x3 x4 +
    4 * t * (1 - t * t) * dot4 x1 x2 x3 x4 v1 v2 v3 v4 +
    4 * t * t * normSq4 v1 v2 v3 v4 :=
  zexpr_eq (env9 t x1 x2 x3 x4 v1 v2 v3 v4)
    (e1 := Za (Za (Za (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 5))))
                      (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 6)))))
                  (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 3)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 7)))))
              (Zsq (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 4)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 8)))))
    (e2 := Za (Za (Zm (Zsq (Zs (Zc 1) (Zsq (Zv 0)))) (Za (Za (Za (Zsq (Zv 1)) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zsq (Zv 4))))
                  (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zs (Zc 1) (Zsq (Zv 0))))
                      (Za (Za (Za (Zm (Zv 1) (Zv 5)) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zm (Zv 4) (Zv 8)))))
              (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Za (Za (Za (Zsq (Zv 5)) (Zsq (Zv 6))) (Zsq (Zv 7))) (Zsq (Zv 8))))) rfl

theorem r5_cayley_4d_sphere_homogeneous {t x1 x2 x3 x4 v1 v2 v3 v4 : Int}
    (horth : dot4 x1 x2 x3 x4 v1 v2 v3 v4 = (0 : Int))
    (hnorm : normSq4 v1 v2 v3 v4 = normSq4 x1 x2 x3 x4) :
    normSq4 ((1 - t * t) * x1 + 2 * t * v1)
            ((1 - t * t) * x2 + 2 * t * v2)
            ((1 - t * t) * x3 + 2 * t * v3)
            ((1 - t * t) * x4 + 2 * t * v4) =
    (1 + t * t) * (1 + t * t) * normSq4 x1 x2 x3 x4 := by
  rw [r5_cayley_4d_expand t x1 x2 x3 x4 v1 v2 v3 v4, horth, hnorm]
  exact zexpr_eq (env2 t (normSq4 x1 x2 x3 x4))
    (e1 := Za (Za (Zm (Zsq (Zs (Zc 1) (Zsq (Zv 0)))) (Zv 1))
                  (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zs (Zc 1) (Zsq (Zv 0)))) (Zc 0)))
              (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zv 1)))
    (e2 := Zm (Zsq (Za (Zc 1) (Zsq (Zv 0)))) (Zv 1)) rfl

theorem r5_cayley_3d_tangent_alignment {t x1 x2 x3 v1 v2 v3 : Int}
    (horth : x1 * v1 + x2 * v2 + x3 * v3 = (0 : Int)) :
    ((1 - t * t) * x1 + 2 * t * v1) * v1 +
    ((1 - t * t) * x2 + 2 * t * v2) * v2 +
    ((1 - t * t) * x3 + 2 * t * v3) * v3 =
    2 * t * normSq3 v1 v2 v3 := by
  have h1 : ((1 - t * t) * x1 + 2 * t * v1) * v1 +
            ((1 - t * t) * x2 + 2 * t * v2) * v2 +
            ((1 - t * t) * x3 + 2 * t * v3) * v3 =
            (1 - t * t) * (x1 * v1 + x2 * v2 + x3 * v3) + 2 * t * normSq3 v1 v2 v3 :=
    zexpr_eq (env7 t x1 x2 x3 v1 v2 v3)
      (e1 := Za (Za (Zm (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 4))) (Zv 4))
                    (Zm (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 5))) (Zv 5)))
                (Zm (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 3)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 6))) (Zv 6)))
      (e2 := Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Za (Za (Zm (Zv 1) (Zv 4)) (Zm (Zv 2) (Zv 5))) (Zm (Zv 3) (Zv 6))))
                (Zm (Zm (Zc 2) (Zv 0)) (Za (Za (Zsq (Zv 4)) (Zsq (Zv 5))) (Zsq (Zv 6))))) rfl
  rw [h1, horth]
  exact zexpr_eq (env2 t (normSq3 v1 v2 v3))
    (e1 := Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zc 0)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 1)))
    (e2 := Zm (Zm (Zc 2) (Zv 0)) (Zv 1)) rfl

theorem r5_cayley_3d_chord_sq {t x1 x2 x3 v1 v2 v3 : Int}
    (horth : x1 * v1 + x2 * v2 + x3 * v3 = (0 : Int))
    (hnorm : normSq3 v1 v2 v3 = normSq3 x1 x2 x3) :
    normSq3 (((1 - t * t) * x1 + 2 * t * v1) - (1 + t * t) * x1)
            (((1 - t * t) * x2 + 2 * t * v2) - (1 + t * t) * x2)
            (((1 - t * t) * x3 + 2 * t * v3) - (1 + t * t) * x3) =
    4 * t * t * (1 + t * t) * normSq3 x1 x2 x3 := by
  have h1 : normSq3 (((1 - t * t) * x1 + 2 * t * v1) - (1 + t * t) * x1)
                    (((1 - t * t) * x2 + 2 * t * v2) - (1 + t * t) * x2)
                    (((1 - t * t) * x3 + 2 * t * v3) - (1 + t * t) * x3) =
            4 * t * t * t * t * normSq3 x1 x2 x3 -
            8 * t * t * t * (x1 * v1 + x2 * v2 + x3 * v3) +
            4 * t * t * normSq3 v1 v2 v3 :=
    zexpr_eq (env7 t x1 x2 x3 v1 v2 v3)
      (e1 := Za (Za (Zsq (Zs (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 1)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 4)))
                             (Zm (Za (Zc 1) (Zsq (Zv 0))) (Zv 1))))
                    (Zsq (Zs (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 2)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 5)))
                             (Zm (Za (Zc 1) (Zsq (Zv 0))) (Zv 2)))))
                (Zsq (Zs (Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zv 3)) (Zm (Zm (Zc 2) (Zv 0)) (Zv 6)))
                         (Zm (Za (Zc 1) (Zsq (Zv 0))) (Zv 3)))))
      (e2 := Za (Zs (Zm (Zm (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0))
                        (Za (Za (Zsq (Zv 1)) (Zsq (Zv 2))) (Zsq (Zv 3))))
                    (Zm (Zm (Zm (Zm (Zc 8) (Zv 0)) (Zv 0)) (Zv 0))
                        (Za (Za (Zm (Zv 1) (Zv 4)) (Zm (Zv 2) (Zv 5))) (Zm (Zv 3) (Zv 6)))))
                (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0))
                    (Za (Za (Zsq (Zv 4)) (Zsq (Zv 5))) (Zsq (Zv 6))))) rfl
  rw [h1, horth, hnorm]
  exact zexpr_eq (env2 t (normSq3 x1 x2 x3))
    (e1 := Za (Zs (Zm (Zm (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 0)) (Zv 1))
                  (Zm (Zm (Zm (Zm (Zc 8) (Zv 0)) (Zv 0)) (Zv 0)) (Zc 0)))
              (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zv 1)))
    (e2 := Zm (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Za (Zc 1) (Zsq (Zv 0)))) (Zv 1)) rfl

theorem r5_cayley_3d_north_pole_reach (t c s : Int) (hcs : c * c + s * s = (1 : Int)) :
    normSq3 (2 * t * c) (2 * t * s) (1 - t * t) = (1 + t * t) * (1 + t * t) := by
  have h1 : normSq3 (2 * t * c) (2 * t * s) (1 - t * t) =
            4 * t * t * (c * c + s * s) + (1 - t * t) * (1 - t * t) :=
    zexpr_eq (env3 t c s)
      (e1 := Za (Za (Zsq (Zm (Zm (Zc 2) (Zv 0)) (Zv 1))) (Zsq (Zm (Zm (Zc 2) (Zv 0)) (Zv 2))))
                (Zsq (Zs (Zc 1) (Zsq (Zv 0)))))
      (e2 := Za (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Za (Zsq (Zv 1)) (Zsq (Zv 2))))
                (Zsq (Zs (Zc 1) (Zsq (Zv 0))))) rfl
  rw [h1, hcs]
  exact zexpr_eq (env2 t 0)
    (e1 := Za (Zm (Zm (Zm (Zc 4) (Zv 0)) (Zv 0)) (Zc 1)) (Zsq (Zs (Zc 1) (Zsq (Zv 0)))))
    (e2 := Zsq (Za (Zc 1) (Zsq (Zv 0)))) rfl

theorem r5_sphere_nonholonomic_plane_obstruction (t vx : Int) :
    ((1 - t * t) * 0 + 2 * t * 0 = (0 : Int)) ∧ (2 * t * vx = 2 * t * vx) :=
  And.intro
    (zexpr_eq (env2 t 0) (e1 := Za (Zm (Zs (Zc 1) (Zsq (Zv 0))) (Zc 0)) (Zm (Zm (Zc 2) (Zv 0)) (Zc 0))) (e2 := Zc 0) rfl)
    rfl

theorem r5_sphere_tangent_projector_ortho (x1 x2 x3 g1 g2 g3 : Int) :
    let nx := normSq3 x1 x2 x3
    let d  := x1 * g1 + x2 * g2 + x3 * g3
    x1 * (nx * g1 - d * x1) + x2 * (nx * g2 - d * x2) + x3 * (nx * g3 - d * x3) = (0 : Int) :=
  zexpr_eq (env6 x1 x2 x3 g1 g2 g3)
    (e1 := Za (Za (Zm (Zv 0) (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 3))
                                 (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 0))))
                  (Zm (Zv 1) (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 4))
                                 (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 1)))))
              (Zm (Zv 2) (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 5))
                             (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 2)))))
    (e2 := Zc 0) rfl

theorem r5_sphere_tangent_projector_pythagoras (x1 x2 x3 g1 g2 g3 : Int) :
    let nx := normSq3 x1 x2 x3
    let d  := x1 * g1 + x2 * g2 + x3 * g3
    normSq3 (nx * g1 - d * x1) (nx * g2 - d * x2) (nx * g3 - d * x3) + nx * d * d =
    nx * nx * normSq3 g1 g2 g3 :=
  zexpr_eq (env6 x1 x2 x3 g1 g2 g3)
    (e1 := Za (Za (Za (Zsq (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 3))
                               (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 0))))
                      (Zsq (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 4))
                               (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 1)))))
                  (Zsq (Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zv 5))
                           (Zm (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))) (Zv 2)))))
              (Zm (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2)))
                      (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5))))
                  (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5)))))
    (e2 := Zm (Zsq (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))))
              (Za (Za (Zsq (Zv 3)) (Zsq (Zv 4))) (Zsq (Zv 5)))) rfl

theorem r5_sphere_cauchy_schwarz_3d (x1 x2 x3 g1 g2 g3 : Int) :
    (x1 * g1 + x2 * g2 + x3 * g3) * (x1 * g1 + x2 * g2 + x3 * g3) ≤
    normSq3 x1 x2 x3 * normSq3 g1 g2 g3 := by
  have hlag : normSq3 x1 x2 x3 * normSq3 g1 g2 g3 -
              (x1 * g1 + x2 * g2 + x3 * g3) * (x1 * g1 + x2 * g2 + x3 * g3) =
              (x1 * g2 - x2 * g1) * (x1 * g2 - x2 * g1) +
              (x2 * g3 - x3 * g2) * (x2 * g3 - x3 * g2) +
              (x3 * g1 - x1 * g3) * (x3 * g1 - x1 * g3) :=
    zexpr_eq (env6 x1 x2 x3 g1 g2 g3)
      (e1 := Zs (Zm (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2)))
                    (Za (Za (Zsq (Zv 3)) (Zsq (Zv 4))) (Zsq (Zv 5))))
                (Zsq (Za (Za (Zm (Zv 0) (Zv 3)) (Zm (Zv 1) (Zv 4))) (Zm (Zv 2) (Zv 5)))))
      (e2 := Za (Za (Zsq (Zs (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 3))))
                    (Zsq (Zs (Zm (Zv 1) (Zv 5)) (Zm (Zv 2) (Zv 4)))))
                (Zsq (Zs (Zm (Zv 2) (Zv 3)) (Zm (Zv 0) (Zv 5))))) rfl
  have hnonneg : (0 : Int) ≤ (x1 * g2 - x2 * g1) * (x1 * g2 - x2 * g1) +
                             (x2 * g3 - x3 * g2) * (x2 * g3 - x3 * g2) +
                             (x3 * g1 - x1 * g3) * (x3 * g1 - x1 * g3) := by
    have h12 := int_sum_two_sq_nonneg_af (x1 * g2 - x2 * g1) (x2 * g3 - x3 * g2)
    have h3 := int_sq_nonneg_af (x3 * g1 - x1 * g3)
    have t := int_add_le_add_both_af h12 h3
    rw [int_add_zero_af] at t
    exact t
  rw [← hlag] at hnonneg
  exact int_le_of_sub_nonneg_af hnonneg

theorem r5_cauchy_schwarz_4d (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    dot4 a1 a2 a3 a4 b1 b2 b3 b4 * dot4 a1 a2 a3 a4 b1 b2 b3 b4 ≤
    normSq4 a1 a2 a3 a4 * normSq4 b1 b2 b3 b4 := by
  have hlag : normSq4 a1 a2 a3 a4 * normSq4 b1 b2 b3 b4 -
              dot4 a1 a2 a3 a4 b1 b2 b3 b4 * dot4 a1 a2 a3 a4 b1 b2 b3 b4 =
              ((a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) + (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1)) +
              ((a1 * b4 - a4 * b1) * (a1 * b4 - a4 * b1) + (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2)) +
              ((a2 * b4 - a4 * b2) * (a2 * b4 - a4 * b2) + (a3 * b4 - a4 * b3) * (a3 * b4 - a4 * b3)) :=
    zexpr_eq (env8 a1 a2 a3 a4 b1 b2 b3 b4)
      (e1 := Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3)))
                    (Za (Za (Za (Zsq (Zv 4)) (Zsq (Zv 5))) (Zsq (Zv 6))) (Zsq (Zv 7))))
                (Zsq (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7)))))
      (e2 := Za (Za (Za (Zsq (Zs (Zm (Zv 0) (Zv 5)) (Zm (Zv 1) (Zv 4))))
                        (Zsq (Zs (Zm (Zv 0) (Zv 6)) (Zm (Zv 2) (Zv 4)))))
                    (Za (Zsq (Zs (Zm (Zv 0) (Zv 7)) (Zm (Zv 3) (Zv 4))))
                        (Zsq (Zs (Zm (Zv 1) (Zv 6)) (Zm (Zv 2) (Zv 5))))))
                (Za (Zsq (Zs (Zm (Zv 1) (Zv 7)) (Zm (Zv 3) (Zv 5))))
                    (Zsq (Zs (Zm (Zv 2) (Zv 7)) (Zm (Zv 3) (Zv 6)))))) rfl
  have h1 := int_sum_two_sq_nonneg_af (a1 * b2 - a2 * b1) (a1 * b3 - a3 * b1)
  have h2 := int_sum_two_sq_nonneg_af (a1 * b4 - a4 * b1) (a2 * b3 - a3 * b2)
  have h3 := int_sum_two_sq_nonneg_af (a2 * b4 - a4 * b2) (a3 * b4 - a4 * b3)
  have h12 := int_add_le_add_both_af h1 h2
  rw [int_add_zero_af] at h12
  have h123 := int_add_le_add_both_af h12 h3
  rw [int_add_zero_af] at h123
  rw [← hlag] at h123
  exact int_le_of_sub_nonneg_af h123

theorem r5_mecanum_l2_vs_linf_norm_bound (u1 u2 u3 u4 F : Int)
    (h1 : u1 * u1 ≤ F * F) (h2 : u2 * u2 ≤ F * F) (h3 : u3 * u3 ≤ F * F) (h4 : u4 * u4 ≤ F * F) :
    normSq4 u1 u2 u3 u4 ≤ 4 * (F * F) := by
  have s12 := int_add_le_add_both_af h1 h2
  have s34 := int_add_le_add_both_af h3 h4
  have s := int_add_le_add_both_af s12 s34
  have eqL : (u1 * u1 + u2 * u2) + (u3 * u3 + u4 * u4) = normSq4 u1 u2 u3 u4 :=
    zexpr_eq (env4 u1 u2 u3 u4)
      (e1 := Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Za (Zsq (Zv 2)) (Zsq (Zv 3))))
      (e2 := Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) rfl
  have eqR : (F * F + F * F) + (F * F + F * F) = 4 * (F * F) :=
    zexpr_eq (env2 F 0)
      (e1 := Za (Za (Zsq (Zv 0)) (Zsq (Zv 0))) (Za (Zsq (Zv 0)) (Zsq (Zv 0))))
      (e2 := Zm (Zc 4) (Zsq (Zv 0))) rfl
  rw [eqL, eqR] at s
  exact s

theorem r5_pcwsc_dual_gram_4d_scaled_iso (u1 u2 u3 u4 : Int) :
    let pb1 := mecProw1 u1 u2 u3 u4
    let pb2 := mecProw2 u1 u2 u3 u4
    let pb3 := mecProw3 u1 u2 u3 u4
    let pb4 := mecProw4 u1 u2 u3 u4
    let pn1 := mecPker1 u1 u2 u3 u4
    let pn2 := mecPker2 u1 u2 u3 u4
    let pn3 := mecPker3 u1 u2 u3 u4
    let pn4 := mecPker4 u1 u2 u3 u4
    dot4 pb1 pb2 pb3 pb4 pn1 pn2 pn3 pn4 = (0 : Int) ∧
    normSq4 pb1 pb2 pb3 pb4 + normSq4 pn1 pn2 pn3 pn4 = 16 * normSq4 u1 u2 u3 u4 ∧
    mecFwdVx pn1 pn2 pn3 pn4 = (0 : Int) ∧
    mecFwdVy pn1 pn2 pn3 pn4 = (0 : Int) ∧
    mecFwdW  pn1 pn2 pn3 pn4 = (0 : Int) :=
  And.intro (r2_mec_proj_orthogonal_dot u1 u2 u3 u4)
  (And.intro (r2_mec_proj_parseval_sq u1 u2 u3 u4)
             (r2_mec_proj_ker_zero_forward u1 u2 u3 u4))

theorem r5_pcwsc_benign_invariance_under_nullspace (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    mecFwdVx (u1 + mecPker1 v1 v2 v3 v4) (u2 + mecPker2 v1 v2 v3 v4)
             (u3 + mecPker3 v1 v2 v3 v4) (u4 + mecPker4 v1 v2 v3 v4) = mecFwdVx u1 u2 u3 u4 ∧
    mecFwdVy (u1 + mecPker1 v1 v2 v3 v4) (u2 + mecPker2 v1 v2 v3 v4)
             (u3 + mecPker3 v1 v2 v3 v4) (u4 + mecPker4 v1 v2 v3 v4) = mecFwdVy u1 u2 u3 u4 ∧
    mecFwdW  (u1 + mecPker1 v1 v2 v3 v4) (u2 + mecPker2 v1 v2 v3 v4)
             (u3 + mecPker3 v1 v2 v3 v4) (u4 + mecPker4 v1 v2 v3 v4) = mecFwdW  u1 u2 u3 u4 := by
  have h1 : mecPker2 v1 v2 v3 v4 = -(mecNullDot v1 v2 v3 v4) := rfl
  have h2 : mecPker3 v1 v2 v3 v4 = -(mecNullDot v1 v2 v3 v4) := rfl
  have h3 : mecPker1 v1 v2 v3 v4 = mecNullDot v1 v2 v3 v4 := rfl
  have h4 : mecPker4 v1 v2 v3 v4 = mecNullDot v1 v2 v3 v4 := rfl
  rw [h1, h2, h3, h4]
  exact And.intro (r2_mec_nullspace_invariance_vx u1 u2 u3 u4 (mecNullDot v1 v2 v3 v4))
       (And.intro (r2_mec_nullspace_invariance_vy u1 u2 u3 u4 (mecNullDot v1 v2 v3 v4))
                  (r2_mec_nullspace_invariance_w  u1 u2 u3 u4 (mecNullDot v1 v2 v3 v4)))

theorem r5_general_orthonormal_rank1_projector_pythagoras {c1 c2 c3 c4 u1 u2 u3 u4 N : Int}
    (hN : normSq4 c1 c2 c3 c4 = N) :
    let d := dot4 c1 c2 c3 c4 u1 u2 u3 u4
    normSq4 (N * u1 - d * c1) (N * u2 - d * c2) (N * u3 - d * c3) (N * u4 - d * c4) +
    N * d * d = N * N * normSq4 u1 u2 u3 u4 := by
  rw [← hN]
  exact zexpr_eq (env8 c1 c2 c3 c4 u1 u2 u3 u4)
    (e1 := Za (Za (Za (Za
      (Zsq (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 4))
               (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 0))))
      (Zsq (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 5))
               (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 1)))))
      (Zsq (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 6))
               (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 2)))))
      (Zsq (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 7))
               (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 3)))))
      (Zm (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3)))
              (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))))
          (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7)))))
    (e2 := Zm (Zsq (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))))
              (Za (Za (Za (Zsq (Zv 4)) (Zsq (Zv 5))) (Zsq (Zv 6))) (Zsq (Zv 7)))) rfl

theorem r5_general_orthonormal_rank1_projector_ortho {c1 c2 c3 c4 u1 u2 u3 u4 N : Int}
    (hN : normSq4 c1 c2 c3 c4 = N) :
    let d := dot4 c1 c2 c3 c4 u1 u2 u3 u4
    dot4 c1 c2 c3 c4 (N * u1 - d * c1) (N * u2 - d * c2) (N * u3 - d * c3) (N * u4 - d * c4) = (0 : Int) := by
  rw [← hN]
  exact zexpr_eq (env8 c1 c2 c3 c4 u1 u2 u3 u4)
    (e1 := Za (Za (Za
      (Zm (Zv 0) (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 4))
                     (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 0))))
      (Zm (Zv 1) (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 5))
                     (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 1)))))
      (Zm (Zv 2) (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 6))
                     (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 2)))))
      (Zm (Zv 3) (Zs (Zm (Za (Za (Za (Zsq (Zv 0)) (Zsq (Zv 1))) (Zsq (Zv 2))) (Zsq (Zv 3))) (Zv 7))
                     (Zm (Za (Za (Za (Zm (Zv 0) (Zv 4)) (Zm (Zv 1) (Zv 5))) (Zm (Zv 2) (Zv 6))) (Zm (Zv 3) (Zv 7))) (Zv 3)))))
    (e2 := Zc 0) rfl

end OmniRollerOperators
