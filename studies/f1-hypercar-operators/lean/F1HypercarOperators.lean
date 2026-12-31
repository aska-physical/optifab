/-
SPDX-License-Identifier: Apache-2.0
Exact F1 and hypercar operators and counterexamples over Nat and Int.
-/

namespace F1HypercarOperators

/-! ## Section 0: Axiom-Free Pure-Init Arithmetic Core (`Nat` & `Int`) -/

def D (p n : Nat) : Int := Int.subNatNat p n

def natMin (a b : Nat) : Nat := match Nat.ble a b with | true => a | false => b

def natMax (a b : Nat) : Nat := match Nat.ble a b with | true => b | false => a

theorem core_natLeB_true_of_le {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b => exact ih (Nat.le_of_succ_le_succ h)

theorem core_natLeB_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  induction a generalizing b with
  | zero => exact False.elim (Nat.not_lt_zero b h)
  | succ a ih =>
      cases b with
      | zero => rfl
      | succ b => exact ih (Nat.lt_of_succ_lt_succ h)

theorem core_nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem core_nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem core_nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem core_nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), core_nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem core_nat_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem core_nat_add_sub_cancel_left (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm a b]
  exact core_nat_add_sub_cancel b a

theorem core_nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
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

theorem core_nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  rw [Nat.add_comm (a - b) b]
  exact core_nat_add_sub_of_le h

theorem core_nat_add_left_cancel {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem core_nat_add_right_cancel {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact core_nat_add_left_cancel h

theorem core_nat_le_of_add_le_add_left {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem core_nat_le_of_add_le_add_right {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact core_nat_le_of_add_le_add_left h

theorem core_nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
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

theorem core_natMin_eq_left {a b : Nat} (h : a ≤ b) : natMin a b = a := by
  unfold natMin
  rw [core_natLeB_true_of_le h]

theorem core_natMin_eq_right {a b : Nat} (h : b ≤ a) : natMin a b = b := by
  unfold natMin
  cases core_nat_lt_or_ge b a with
  | inl hlt => rw [core_natLeB_false_of_gt hlt]
  | inr hge =>
      have heq : a = b := Nat.le_antisymm hge h
      rw [heq, core_natLeB_true_of_le (Nat.le_refl b)]

theorem core_natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  cases core_nat_lt_or_ge a b with
  | inl hlt =>
      rw [core_natMin_eq_left (Nat.le_of_lt hlt)]
      exact Nat.le_refl a
  | inr hge =>
      rw [core_natMin_eq_right hge]
      exact hge

theorem core_natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  cases core_nat_lt_or_ge a b with
  | inl hlt =>
      rw [core_natMin_eq_left (Nat.le_of_lt hlt)]
      exact Nat.le_of_lt hlt
  | inr hge =>
      rw [core_natMin_eq_right hge]
      exact Nat.le_refl b

theorem core_natMax_eq_left {a b : Nat} (h : b ≤ a) : natMax a b = a := by
  unfold natMax
  cases core_nat_lt_or_ge b a with
  | inl hlt => rw [core_natLeB_false_of_gt hlt]
  | inr hge =>
      have heq : a = b := Nat.le_antisymm hge h
      rw [heq, core_natLeB_true_of_le (Nat.le_refl b)]

theorem core_nat_le_add_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem core_nat_lt_add_both {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d := by
  have hs : (a + 1) + c ≤ b + c := Nat.add_le_add_right h1 c
  rw [Nat.succ_add] at hs
  exact Nat.le_trans hs (Nat.add_le_add_left h2 b)

theorem core_nat_add_lt_add_left {a b c : Nat} (h : a < b) : c + a < c + b := by
  rw [Nat.add_comm c a, Nat.add_comm c b]
  exact core_nat_lt_add_both h (Nat.le_refl c)

theorem core_nat_zero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (0 - b).pred = 0
      rw [ih]
      rfl

theorem core_nat_mul_le_mul_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem core_nat_mul_lt_mul_pos_right {a b c : Nat} (h1 : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => exact False.elim (Nat.not_lt_zero 0 hc)
  | succ c =>
      have hle : (a + 1) * (c + 1) ≤ b * (c + 1) := Nat.mul_le_mul_right (c + 1) h1
      rw [core_nat_add_mul a 1 (c + 1), Nat.one_mul] at hle
      have hstep : a * (c + 1) + 1 ≤ a * (c + 1) + (c + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) (a * (c + 1))
      exact Nat.le_trans hstep hle

theorem core_nat_mul_lt_mul_pos_left {a b c : Nat} (hc : 0 < c) (h1 : a < b) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact core_nat_mul_lt_mul_pos_right h1 hc

theorem core_nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b := by
  cases core_nat_lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
      have hle : c * b ≤ c * a := Nat.mul_le_mul_left c hge
      exact False.elim (Nat.not_lt_of_ge hle h)

theorem core_nat_le_of_ble_true {a b : Nat} (hb : Nat.ble a b = true) : a ≤ b := by
  cases core_nat_lt_or_ge b a with
  | inl hlt =>
      rw [core_natLeB_false_of_gt hlt] at hb
      cases hb
  | inr hge => exact hge

theorem core_nat_not_le_of_ble_false {a b : Nat} (hb : Nat.ble a b = false) (h : a ≤ b) : False := by
  rw [core_natLeB_true_of_le h] at hb
  cases hb

theorem core_nat_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact core_nat_zero_sub b
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem core_list_length_append (u v : List Nat) : (u ++ v).length = u.length + v.length := by
  induction u with
  | nil =>
      rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
      rw [List.cons_append]
      change (xs ++ v).length + 1 = (xs.length + 1) + v.length
      rw [ih, Nat.add_assoc xs.length v.length 1, Nat.add_comm v.length 1, ← Nat.add_assoc]

theorem core_nat_sub_mul (a b c : Nat) : (a - b) * c = a * c - b * c := by
  cases core_nat_lt_or_ge a b with
  | inl hlt =>
      have h1 : a - b = 0 := core_nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)
      have h2 : a * c - b * c = 0 := core_nat_sub_eq_zero_of_le (Nat.mul_le_mul_right c (Nat.le_of_lt hlt))
      rw [h1, h2, Nat.zero_mul]
  | inr hge =>
      have hadd : (a - b) * c + b * c = a * c := by
        rw [← core_nat_add_mul (a - b) b c, core_nat_sub_add_cancel hge]
      rw [← hadd, core_nat_add_sub_cancel]

theorem core_nat_mul_sub (c a b : Nat) : c * (a - b) = c * a - c * b := by
  rw [Nat.mul_comm c (a - b), core_nat_sub_mul a b c, Nat.mul_comm a c, Nat.mul_comm b c]

theorem core_nat_sub_le_iff_le_add {a b c : Nat} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    cases core_nat_lt_or_ge a b with
    | inl hlt => exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_left b c)
    | inr hge =>
        have h1 : (a - b) + b ≤ c + b := Nat.add_le_add_right h b
        rw [core_nat_sub_add_cancel hge] at h1
        exact h1
  · intro h
    cases core_nat_lt_or_ge a b with
    | inl hlt =>
        rw [core_nat_sub_eq_zero_of_le (Nat.le_of_lt hlt)]
        exact Nat.zero_le c
    | inr hge =>
        apply core_nat_le_of_add_le_add_right (k := b)
        rw [core_nat_sub_add_cancel hge]
        exact h

theorem core_nat_sub_lt_of_pos {r M : Nat} (hM : 0 < M) : r + 1 - M ≤ r := by
  cases M with
  | zero => exact False.elim (Nat.not_lt_zero 0 hM)
  | succ m =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact Nat.sub_le r m

theorem core_d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [core_nat_zero_sub p]
  rfl

theorem core_d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem core_d_add_add (k p n : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k, core_d_succ_succ]
      exact ih

theorem core_d_pos_shift (k n : Nat) : D (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := core_d_add_add n k 0
  rw [Nat.zero_add, core_d_pos] at h
  exact h

theorem core_d_neg_shift (p k : Nat) : D p (p + (k + 1)) = Int.negSucc k := by
  have h := core_d_add_add p 0 (k + 1)
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  exact h

theorem core_d_self_zero (n : Nat) : D n n = 0 := by
  have h := core_d_pos_shift 0 n
  rw [Nat.add_zero] at h
  exact h

theorem core_d_eq_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  have h1 : D (p1 + n2) (n1 + n2) = D p1 n1 := core_d_add_add n2 p1 n1
  have h2 : D (p2 + n1) (n2 + n1) = D p2 n2 := core_d_add_add n1 p2 n2
  rw [← h1, ← h2, h, Nat.add_comm n1 n2]

theorem core_d_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ D p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ D p n = Int.negSucc k) := by
  cases core_nat_lt_or_ge p n with
  | inl hlt =>
      have hsub : p + (n - p) = n := core_nat_add_sub_of_le (Nat.le_of_lt hlt)
      cases hd : n - p with
      | zero =>
          rw [hd, Nat.add_zero] at hsub
          rw [hsub] at hlt
          exact False.elim (Nat.lt_irrefl n hlt)
      | succ k =>
          rw [hd] at hsub
          refine Or.inr ⟨k, hsub.symm, ?_⟩
          have h1 := core_d_neg_shift p k
          rw [hsub] at h1
          exact h1
  | inr hge =>
      have hsub : n + (p - n) = p := core_nat_add_sub_of_le hge
      refine Or.inl ⟨p - n, hsub.symm, ?_⟩
      have h1 := core_d_pos_shift (p - n) n
      rw [hsub] at h1
      exact h1

theorem core_int_eq_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat k => exact ⟨k, 0, (core_d_pos k).symm⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem core_d_cross_of_eq {p1 n1 p2 n2 : Nat} (h : D p1 n1 = D p2 n2) : p1 + n2 = p2 + n1 := by
  cases core_d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.ofNat.inj h
          rw [hp1, hp2, hk]
          rw [Nat.add_assoc n1 k2 n2, Nat.add_comm k2 n2, ← Nat.add_assoc n1 n2 k2,
              Nat.add_comm n1 n2, Nat.add_assoc n2 n1 k2, Nat.add_comm n1 k2, ← Nat.add_assoc n2 k2 n1]
      | inr h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.negSucc.inj h
          rw [hn1, hn2, hk]
          rw [Nat.add_comm p1 (p2 + (k2 + 1)), Nat.add_assoc p2 (k2 + 1) p1,
              Nat.add_comm (k2 + 1) p1, ← Nat.add_assoc p2 p1 (k2 + 1), Nat.add_assoc p2 p1 (k2 + 1)]

theorem core_d_add (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases core_d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hsum : (n1 + k1) + (n2 + k2) = (n1 + n2) + (k1 + k2) := core_nat_add_four_swap n1 k1 n2 k2
          rw [hsum, core_d_pos_shift (k1 + k2) (n1 + n2)]
          rfl
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          change D k1 (k2 + 1) = D (n1 + k1 + p2) (n1 + (p2 + (k2 + 1)))
          apply core_d_eq_of_cross
          rw [← Nat.add_assoc k1 n1 (p2 + (k2 + 1)), Nat.add_comm k1 n1,
              ← Nat.add_assoc (n1 + k1) p2 (k2 + 1)]
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          change D k2 (k1 + 1) = D (p1 + (n2 + k2)) (p1 + (k1 + 1) + n2)
          apply core_d_eq_of_cross
          rw [Nat.add_comm k2 (p1 + (k1 + 1) + n2), Nat.add_assoc (p1 + (k1 + 1)) n2 k2,
              Nat.add_assoc p1 (k1 + 1) (n2 + k2), Nat.add_comm (k1 + 1) (n2 + k2),
              ← Nat.add_assoc p1 (n2 + k2) (k1 + 1)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hsum : (p1 + (k1 + 1)) + (p2 + (k2 + 1)) = (p1 + p2) + ((k1 + k2 + 1) + 1) := by
            rw [core_nat_add_four_swap p1 (k1 + 1) p2 (k2 + 1)]
            rw [Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1), ← Nat.add_assoc k1 (k2 + 1) 1,
                ← Nat.add_assoc k1 k2 1]
          rw [hsum, core_d_neg_shift (p1 + p2) (k1 + k2 + 1)]
          rfl

theorem core_d_neg (p n : Nat) : -(D p n) = D n p := by
  cases core_d_decomp p n with
  | inl h1 =>
      rcases h1 with ⟨k, hp, hd⟩
      rw [hd, hp]
      cases k with
      | zero =>
          rw [Nat.add_zero, core_d_self_zero]
          rfl
      | succ k =>
          rw [core_d_neg_shift n k]
          rfl
  | inr h1 =>
      rcases h1 with ⟨k, hn, hd⟩
      rw [hd, hn, core_d_pos_shift (k + 1) p]
      rfl

theorem core_d_sub (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  change D p1 n1 + -(D p2 n2) = D (p1 + n2) (n1 + p2)
  rw [core_d_neg p2 n2, core_d_add p1 n1 n2 p2]

theorem core_d_mul (p1 n1 p2 n2 : Nat) : D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases core_d_decomp p1 n1 with
  | inl h1 =>
      rcases h1 with ⟨k1, hp1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hp1, hp2]
          have hmul : Int.ofNat k1 * Int.ofNat k2 = D (k1 * k2) 0 := (core_d_pos (k1 * k2)).symm
          rw [hmul]
          apply core_d_eq_of_cross
          rw [Nat.add_zero, core_nat_add_mul n1 k1 (n2 + k2), Nat.mul_add n1 n2 k2,
              Nat.mul_add k1 n2 k2, core_nat_add_mul n1 k1 n2]
          rw [Nat.add_assoc (n1 * n2) (n1 * k2) (k1 * n2 + k1 * k2),
              ← Nat.add_assoc (n1 * k2) (k1 * n2) (k1 * k2),
              Nat.add_assoc (n1 * n2) ((n1 * k2 + k1 * n2) + k1 * k2) (n1 * n2),
              Nat.add_comm ((n1 * k2 + k1 * n2) + k1 * k2) (n1 * n2),
              ← Nat.add_assoc (n1 * n2) (n1 * n2) ((n1 * k2 + k1 * n2) + k1 * k2),
              ← Nat.add_assoc (n1 * n2 + n1 * n2) (n1 * k2 + k1 * n2) (k1 * k2),
              Nat.add_comm (n1 * n2 + n1 * n2 + (n1 * k2 + k1 * n2)) (k1 * k2)]
          rw [core_nat_add_four_swap (n1 * n2) (k1 * n2) (n1 * n2) (n1 * k2),
              Nat.add_comm (k1 * n2) (n1 * k2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hp1, hn2]
          have hmul : Int.ofNat k1 * Int.negSucc k2 = D 0 (k1 * (k2 + 1)) := by
            cases k1 with
            | zero =>
                rw [Nat.zero_mul]
                change Int.negOfNat (0 * (k2 + 1)) = D 0 0
                rw [Nat.zero_mul]
                rfl
            | succ k1 =>
                change Int.negOfNat ((k1 + 1) * (k2 + 1)) = D 0 ((k1 + 1) * (k2 + 1))
                have hpos : (k1 + 1) * (k2 + 1) = (k1 * (k2 + 1) + k2) + 1 := by
                  rw [core_nat_add_mul k1 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
                rw [hpos]
                rfl
          rw [hmul]
          apply core_d_eq_of_cross
          rw [Nat.zero_add, core_nat_add_mul n1 k1 p2, Nat.mul_add n1 p2 (k2 + 1),
              core_nat_add_mul n1 k1 (p2 + (k2 + 1)), Nat.mul_add n1 p2 (k2 + 1),
              Nat.mul_add k1 p2 (k2 + 1)]
          rw [Nat.add_assoc (n1 * p2) (n1 * (k2 + 1)) (k1 * p2 + k1 * (k2 + 1)),
              ← Nat.add_assoc (n1 * (k2 + 1)) (k1 * p2) (k1 * (k2 + 1)),
              Nat.add_assoc (n1 * p2) ((n1 * (k2 + 1) + k1 * p2) + k1 * (k2 + 1)) (n1 * p2),
              Nat.add_comm ((n1 * (k2 + 1) + k1 * p2) + k1 * (k2 + 1)) (n1 * p2),
              ← Nat.add_assoc (n1 * p2) (n1 * p2) ((n1 * (k2 + 1) + k1 * p2) + k1 * (k2 + 1)),
              ← Nat.add_assoc (n1 * p2 + n1 * p2) (n1 * (k2 + 1) + k1 * p2) (k1 * (k2 + 1))]
          rw [core_nat_add_four_swap (n1 * p2) (k1 * p2) (n1 * p2) (n1 * (k2 + 1)),
              Nat.add_comm (k1 * p2) (n1 * (k2 + 1))]
  | inr h1 =>
      rcases h1 with ⟨k1, hn1, hd1⟩
      cases core_d_decomp p2 n2 with
      | inl h2 =>
          rcases h2 with ⟨k2, hp2, hd2⟩
          rw [hd1, hd2, hn1, hp2]
          have hmul : Int.negSucc k1 * Int.ofNat k2 = D 0 ((k1 + 1) * k2) := by
            cases k2 with
            | zero =>
                rw [Nat.mul_zero]
                rfl
            | succ k2 =>
                change Int.negOfNat ((k1 + 1) * (k2 + 1)) = D 0 ((k1 + 1) * (k2 + 1))
                have hpos : (k1 + 1) * (k2 + 1) = (k1 * (k2 + 1) + k2) + 1 := by
                  rw [core_nat_add_mul k1 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
                rw [hpos]
                rfl
          rw [hmul]
          apply core_d_eq_of_cross
          rw [Nat.zero_add, Nat.mul_add p1 n2 k2, core_nat_add_mul p1 (k1 + 1) n2,
              core_nat_add_mul p1 (k1 + 1) (n2 + k2), Nat.mul_add p1 n2 k2,
              Nat.mul_add (k1 + 1) n2 k2]
          rw [core_nat_add_four_swap (p1 * n2) (p1 * k2) (p1 * n2) ((k1 + 1) * n2)]
          rw [Nat.add_assoc (p1 * n2) (p1 * k2) ((k1 + 1) * n2 + (k1 + 1) * k2),
              ← Nat.add_assoc (p1 * k2) ((k1 + 1) * n2) ((k1 + 1) * k2),
              ← Nat.add_assoc (p1 * n2) (p1 * n2) ((p1 * k2 + (k1 + 1) * n2) + (k1 + 1) * k2),
              ← Nat.add_assoc (p1 * n2 + p1 * n2) (p1 * k2 + (k1 + 1) * n2) ((k1 + 1) * k2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hn2, hd2⟩
          rw [hd1, hd2, hn1, hn2]
          have hmul : Int.negSucc k1 * Int.negSucc k2 = D ((k1 + 1) * (k2 + 1)) 0 :=
            (core_d_pos ((k1 + 1) * (k2 + 1))).symm
          rw [hmul]
          apply core_d_eq_of_cross
          rw [Nat.add_zero, Nat.mul_add p1 p2 (k2 + 1), core_nat_add_mul p1 (k1 + 1) p2,
              core_nat_add_mul p1 (k1 + 1) (p2 + (k2 + 1)), Nat.mul_add p1 p2 (k2 + 1),
              Nat.mul_add (k1 + 1) p2 (k2 + 1)]
          rw [core_nat_add_four_swap (p1 * p2) (p1 * (k2 + 1)) (p1 * p2) ((k1 + 1) * p2)]
          rw [Nat.add_assoc (p1 * p2) (p1 * (k2 + 1)) ((k1 + 1) * p2 + (k1 + 1) * (k2 + 1)),
              ← Nat.add_assoc (p1 * (k2 + 1)) ((k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              ← Nat.add_assoc (p1 * p2) (p1 * p2) ((p1 * (k2 + 1) + (k1 + 1) * p2) + (k1 + 1) * (k2 + 1)),
              ← Nat.add_assoc (p1 * p2 + p1 * p2) (p1 * (k2 + 1) + (k1 + 1) * p2) ((k1 + 1) * (k2 + 1)),
              Nat.add_comm (p1 * p2 + p1 * p2 + (p1 * (k2 + 1) + (k1 + 1) * p2)) ((k1 + 1) * (k2 + 1))]
          exact (Nat.add_zero _).symm

theorem core_int_nonneg_elim {x : Int} (h : Int.NonNeg x) : ∃ k : Nat, x = Int.ofNat k := by
  cases h with
  | mk k => exact ⟨k, rfl⟩

theorem core_int_le_elim {a b : Int} (h : a ≤ b) : ∃ k : Nat, b - a = Int.ofNat k :=
  core_int_nonneg_elim h

theorem core_int_lt_elim {a b : Int} (h : a < b) : ∃ k : Nat, b - (a + 1) = Int.ofNat k :=
  core_int_nonneg_elim h

theorem core_int_le_mk {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  change Int.NonNeg (b - a)
  rw [h]
  exact Int.NonNeg.mk k

theorem core_int_lt_mk {a b : Int} {k : Nat} (h : b - (a + 1) = Int.ofNat k) : a < b := by
  change Int.NonNeg (b - (a + 1))
  rw [h]
  exact Int.NonNeg.mk k

theorem core_d_le_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 ≤ p2 + n1) : D p1 n1 ≤ D p2 n2 := by
  have hsub : D p2 n2 - D p1 n1 = D (p2 + n1) (p1 + n2) := by
    rw [core_d_sub, Nat.add_comm n2 p1]
  have e : (p1 + n2) + ((p2 + n1) - (p1 + n2)) = p2 + n1 := core_nat_add_sub_of_le h
  have hshift : D ((p1 + n2) + ((p2 + n1) - (p1 + n2))) (p1 + n2) = Int.ofNat ((p2 + n1) - (p1 + n2)) :=
    core_d_pos_shift ((p2 + n1) - (p1 + n2)) (p1 + n2)
  rw [e] at hshift
  have hk : D p2 n2 - D p1 n1 = Int.ofNat ((p2 + n1) - (p1 + n2)) := hsub.trans hshift
  exact core_int_le_mk hk

theorem core_d_cross_of_le {p1 n1 p2 n2 : Nat} (h : D p1 n1 ≤ D p2 n2) : p1 + n2 ≤ p2 + n1 := by
  rcases core_int_le_elim h with ⟨k, hk⟩
  have h2 : D (p2 + n1) (n2 + p1) = D k 0 := by
    rw [core_d_pos, ← core_d_sub p2 n2 p1 n1]
    exact hk
  have hc := core_d_cross_of_eq h2
  rw [Nat.add_zero, Nat.add_comm n2 p1] at hc
  rw [hc]
  exact Nat.le_add_left (p1 + n2) k

theorem core_int_add_comm (a b : Int) : a + b = b + a := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rw [core_d_add, core_d_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem core_int_add_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rcases core_int_eq_D c with ⟨p3, n3, rfl⟩
  rw [core_d_add, core_d_add, core_d_add, core_d_add, Nat.add_assoc, Nat.add_assoc]

theorem core_int_add_zero (a : Int) : a + 0 = a := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  have h0 : (0 : Int) = D 0 0 := (core_d_self_zero 0).symm
  rw [h0, core_d_add, Nat.add_zero, Nat.add_zero]

theorem core_int_zero_add (a : Int) : 0 + a = a := by
  rw [core_int_add_comm, core_int_add_zero]

theorem core_int_sub_zero (a : Int) : a - 0 = a := by
  change a + 0 = a
  exact core_int_add_zero a

theorem core_int_neg_add_cancel (a : Int) : -a + a = 0 := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  rw [core_d_neg, core_d_add, Nat.add_comm n p, core_d_self_zero]

theorem core_int_add_neg_cancel (a : Int) : a + (-a) = 0 := by
  rw [core_int_add_comm, core_int_neg_add_cancel]

theorem core_int_sub_self (a : Int) : a - a = 0 := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  rw [core_d_sub, Nat.add_comm n p, core_d_self_zero]

theorem core_int_sub_eq_add_neg (a b : Int) : a - b = a + (-b) := rfl

theorem core_int_neg_sub (a b : Int) : -(a - b) = b - a := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rw [core_d_sub, core_d_neg, core_d_sub, Nat.add_comm n1 p2, Nat.add_comm p1 n2]

theorem core_int_neg_neg (a : Int) : -(-a) = a := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  rw [core_d_neg, core_d_neg]

theorem core_int_mul_comm (a b : Int) : a * b = b * a := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rw [core_d_mul, core_d_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem core_int_mul_zero (a : Int) : a * 0 = 0 := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  have h0 : (0 : Int) = D 0 0 := (core_d_self_zero 0).symm
  rw [h0, core_d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, core_d_self_zero]

theorem core_int_zero_mul (a : Int) : 0 * a = 0 := by
  rw [core_int_mul_comm, core_int_mul_zero]

theorem core_int_mul_one (a : Int) : a * 1 = a := by
  rcases core_int_eq_D a with ⟨p, n, rfl⟩
  have h1 : (1 : Int) = D 1 0 := (core_d_pos 1).symm
  rw [h1, core_d_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.zero_add]

theorem core_int_one_mul (a : Int) : 1 * a = a := by
  rw [core_int_mul_comm, core_int_mul_one]

theorem core_int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rw [core_d_neg, core_d_mul, core_d_mul, core_d_neg]

theorem core_int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rw [core_int_mul_comm, core_int_mul_neg, core_int_mul_comm]

theorem core_int_neg_mul_neg (a b : Int) : (-a) * (-b) = a * b := by
  rw [core_int_neg_mul, core_int_mul_neg, core_int_neg_neg]

theorem core_int_mul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rcases core_int_eq_D c with ⟨p3, n3, rfl⟩
  rw [core_d_add, core_d_mul, core_d_mul, core_d_mul, core_d_add]
  rw [Nat.mul_add p1 p2 p3, Nat.mul_add n1 n2 n3, Nat.mul_add p1 n2 n3, Nat.mul_add n1 p2 p3]
  rw [core_nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3),
      core_nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem core_int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [core_int_mul_comm (a + b) c, core_int_mul_add c a b, core_int_mul_comm c a, core_int_mul_comm c b]

theorem core_int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [core_int_sub_eq_add_neg, core_int_mul_add, core_int_mul_neg, ← core_int_sub_eq_add_neg]

theorem core_int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [core_int_mul_comm (a - b) c, core_int_mul_sub c a b, core_int_mul_comm c a, core_int_mul_comm c b]

theorem core_int_mul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  rcases core_int_eq_D a with ⟨p1, n1, rfl⟩
  rcases core_int_eq_D b with ⟨p2, n2, rfl⟩
  rcases core_int_eq_D c with ⟨p3, n3, rfl⟩
  rw [core_d_mul, core_d_mul, core_d_mul, core_d_mul]
  rw [core_nat_add_mul (p1 * p2) (n1 * n2) p3, core_nat_add_mul (p1 * n2) (n1 * p2) n3,
      core_nat_add_mul (p1 * p2) (n1 * n2) n3, core_nat_add_mul (p1 * n2) (n1 * p2) p3,
      Nat.mul_add p1 (p2 * p3) (n2 * n3), Nat.mul_add n1 (p2 * n3) (n2 * p3),
      Nat.mul_add p1 (p2 * n3) (n2 * p3), Nat.mul_add n1 (p2 * p3) (n2 * n3)]
  rw [core_nat_mul_assoc p1 p2 p3, core_nat_mul_assoc n1 n2 p3,
      core_nat_mul_assoc p1 n2 n3, core_nat_mul_assoc n1 p2 n3,
      core_nat_mul_assoc p1 p2 n3, core_nat_mul_assoc n1 n2 n3,
      core_nat_mul_assoc p1 n2 p3, core_nat_mul_assoc n1 p2 p3]
  rw [core_nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
      Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3)),
      core_nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
      Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]

theorem core_int_ofNat_succ_sub_one (k : Nat) : Int.ofNat (k + 1) - 1 = Int.ofNat k := by
  have h1 : (1 : Int) = D 1 0 := (core_d_pos 1).symm
  rw [← core_d_pos (k + 1), h1, core_d_sub, Nat.add_zero, Nat.zero_add,
      Nat.add_comm k 1, core_d_pos_shift]

theorem core_int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k =>
      apply core_int_le_mk (k := k * k)
      rw [core_int_sub_zero]
      rfl
  | negSucc k =>
      apply core_int_le_mk (k := (k + 1) * (k + 1))
      rw [core_int_sub_zero]
      rfl

theorem core_int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact False.elim (ha rfl)
      | succ k =>
          have h1 : (k + 1) * (k + 1) = (k * (k + 1) + k) + 1 := by
            rw [core_nat_add_mul k 1 (k + 1), Nat.one_mul, ← Nat.add_assoc]
          apply core_int_lt_mk (k := k * (k + 1) + k)
          change Int.ofNat ((k + 1) * (k + 1)) - 1 = Int.ofNat (k * (k + 1) + k)
          rw [h1, core_int_ofNat_succ_sub_one]
  | negSucc k =>
      have h1 : (k + 1) * (k + 1) = (k * (k + 1) + k) + 1 := by
        rw [core_nat_add_mul k 1 (k + 1), Nat.one_mul, ← Nat.add_assoc]
      apply core_int_lt_mk (k := k * (k + 1) + k)
      change Int.ofNat ((k + 1) * (k + 1)) - 1 = Int.ofNat (k * (k + 1) + k)
      rw [h1, core_int_ofNat_succ_sub_one]

theorem core_int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases core_int_le_elim ha with ⟨ka, hka⟩
  rcases core_int_le_elim hb with ⟨kb, hkb⟩
  rw [core_int_sub_zero] at hka hkb
  rw [hka, hkb]
  apply core_int_le_mk (k := ka * kb)
  rw [core_int_sub_zero]
  rfl

theorem core_int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases core_int_lt_elim ha with ⟨ka, hka⟩
  rcases core_int_lt_elim hb with ⟨kb, hkb⟩
  have h1 : a = Int.ofNat (ka + 1) := by
    have e : a = (a - (0 + 1)) + (0 + 1) := by
      rw [core_int_sub_eq_add_neg, core_int_add_assoc, core_int_neg_add_cancel, core_int_add_zero]
    rw [e, hka]
    rfl
  have h2 : b = Int.ofNat (kb + 1) := by
    have e : b = (b - (0 + 1)) + (0 + 1) := by
      rw [core_int_sub_eq_add_neg, core_int_add_assoc, core_int_neg_add_cancel, core_int_add_zero]
    rw [e, hkb]
    rfl
  rw [h1, h2]
  have hmul : (ka + 1) * (kb + 1) = (ka * (kb + 1) + kb) + 1 := by
    rw [core_nat_add_mul ka 1 (kb + 1), Nat.one_mul, ← Nat.add_assoc]
  apply core_int_lt_mk (k := ka * (kb + 1) + kb)
  change Int.ofNat ((ka + 1) * (kb + 1)) - 1 = Int.ofNat (ka * (kb + 1) + kb)
  rw [hmul, core_int_ofNat_succ_sub_one]

theorem core_int_le_add_nonneg {a b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  rcases core_int_le_elim hb with ⟨k, hk⟩
  rw [core_int_sub_zero] at hk
  apply core_int_le_mk (k := k)
  rw [core_int_sub_eq_add_neg, core_int_add_comm a b, core_int_add_assoc,
      core_int_add_neg_cancel, core_int_add_zero, hk]

theorem core_int_add_le_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases core_int_eq_D a with ⟨pa, na, rfl⟩
  rcases core_int_eq_D b with ⟨pb, nb, rfl⟩
  rcases core_int_eq_D c with ⟨pc, nc, rfl⟩
  rcases core_int_eq_D d with ⟨pd, nd, rfl⟩
  rw [core_d_add, core_d_add]
  apply core_d_le_of_cross
  have c1 := core_d_cross_of_le h1
  have c2 := core_d_cross_of_le h2
  have s := core_nat_le_add_both c1 c2
  rw [core_nat_add_four_swap pa nb pc nd, core_nat_add_four_swap pb na pd nc] at s
  exact s

theorem core_int_le_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases core_int_eq_D a with ⟨pa, na, rfl⟩
  rcases core_int_eq_D b with ⟨pb, nb, rfl⟩
  rcases core_int_eq_D c with ⟨pc, nc, rfl⟩
  have c1 : pa + nb ≤ pb + na := core_d_cross_of_le h1
  have c2 : pb + nc ≤ pc + nb := core_d_cross_of_le h2
  have c3 : (pa + nc) + (pb + nb) ≤ (pc + na) + (pb + nb) := by
    have s := core_nat_le_add_both c1 c2
    have e1 : (pa + nb) + (pb + nc) = (pa + nc) + (pb + nb) := by
      rw [core_nat_add_four_swap pa nb pb nc, core_nat_add_four_swap pa nc pb nb,
          Nat.add_comm nb nc]
    have e2 : (pb + na) + (pc + nb) = (pc + na) + (pb + nb) := by
      rw [core_nat_add_four_swap pb na pc nb, core_nat_add_four_swap pc na pb nb,
          Nat.add_comm pb pc]
    rw [← e1, ← e2]
    exact s
  exact core_d_le_of_cross (core_nat_le_of_add_le_add_right c3)

theorem core_int_le_refl (a : Int) : a ≤ a :=
  core_int_le_mk (k := 0) (core_int_sub_self a)

theorem core_int_lt_of_add_pos_le {a b c : Int} (h : a + b ≤ c) (hb : 0 < b) : a < c := by
  have hb1 : (1 : Int) ≤ b := hb
  have h1 : a + 1 ≤ a + b := core_int_add_le_add_both (core_int_le_refl a) hb1
  exact core_int_le_trans h1 h

theorem core_int_sub_pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := by
  rcases core_int_lt_elim h with ⟨k, hk⟩
  apply core_int_lt_mk (k := k)
  have e2 : (b - a) - (0 + 1) = b - (a + 1) := by
    rcases core_int_eq_D a with ⟨pa, na, rfl⟩
    rcases core_int_eq_D b with ⟨pb, nb, rfl⟩
    have h1 : (0 + 1 : Int) = D 1 0 := (core_d_pos 1).symm
    have h1b : (1 : Int) = D 1 0 := (core_d_pos 1).symm
    rw [h1, h1b, core_d_sub, core_d_sub, core_d_add, core_d_sub,
        Nat.add_zero (pb + na), Nat.add_zero na, Nat.add_assoc]
  rw [e2, hk]

theorem core_int_ne_of_lt {a b : Int} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  rcases core_int_lt_elim (core_int_sub_pos_of_lt h) with ⟨k, hk⟩
  rw [core_int_sub_self] at hk
  have e : (0 : Int) - (0 + 1) = Int.negSucc 0 := rfl
  rw [e] at hk
  cases hk

theorem core_int_add_lt_add_left {a b c : Int} (h : a < b) : c + a < c + b := by
  change (c + a) + 1 ≤ c + b
  rw [core_int_add_assoc c a 1]
  exact core_int_add_le_add_both (core_int_le_refl c) h

theorem core_int_mul_le_mul_of_nonneg_left {c a b : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := by
    rcases core_int_le_elim h with ⟨k, hk⟩
    apply core_int_le_mk (k := k)
    rw [core_int_sub_zero, hk]
  have hp : 0 ≤ c * (b - a) := core_int_mul_nonneg hc hdiff
  rw [core_int_mul_sub] at hp
  rcases core_int_le_elim hp with ⟨k, hk⟩
  rw [core_int_sub_zero] at hk
  exact core_int_le_mk hk

theorem core_int_sub_shift_cancel (a b d : Int) : (a + d) - (b + d) = a - b := by
  rcases core_int_eq_D a with ⟨pa, na, rfl⟩
  rcases core_int_eq_D b with ⟨pb, nb, rfl⟩
  rcases core_int_eq_D d with ⟨pd, nd, rfl⟩
  rw [core_d_add, core_d_add, core_d_sub, core_d_sub]
  apply core_d_eq_of_cross
  rw [core_nat_add_four_swap pa pd nb nd, core_nat_add_four_swap na nd pb pd]
  rw [Nat.add_assoc (pa + nb) (pd + nd) (na + pb), Nat.add_comm (pd + nd) (na + pb),
      Nat.add_comm pd nd]

/-! ## Section 1 (F1): Pre-Chamber Turbulent Jet Ignition (TJI) — Multi-Jet Covering & Knock Survival -/

def ceilDivAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | fuel + 1, r + 1, M => 1 + ceilDivAux fuel (r + 1 - M) M

def ceilDiv (R M : Nat) : Nat := ceilDivAux R R M

def survivesKnock (radius tau : Nat) : Prop := radius ≤ tau

def dist1D (x s : Nat) : Nat := match Nat.ble x s with | true => s - x | false => x - s

def minDistToJets (x : Nat) : List Nat → Nat
  | [] => 0
  | s :: [] => dist1D x s
  | s :: t :: ss => natMin (dist1D x s) (minDistToJets x (t :: ss))

def maxCoverPow2 (jets : List Nat) (lo : Nat) : Nat → Nat
  | 0 => minDistToJets lo jets
  | d + 1 => natMax (maxCoverPow2 jets lo d) (maxCoverPow2 jets (lo + 2 ^ d) d)

def maxCoverDist96 (jets : List Nat) : Nat :=
  natMax (maxCoverPow2 jets 0 6) (maxCoverPow2 jets 64 5)

theorem core_ceilDivAux_eq_of_le_fuel (f1 f2 r M : Nat) (hM : 0 < M) (h1 : r ≤ f1) (h2 : r ≤ f2) :
    ceilDivAux f1 r M = ceilDivAux f2 r M := by
  induction f1 generalizing f2 r with
  | zero =>
      cases r with
      | zero =>
          cases f2 with
          | zero => rfl
          | succ _ => rfl
      | succ r => exact False.elim (Nat.not_lt_zero r h1)
  | succ f1 ih =>
      cases r with
      | zero =>
          cases f2 with
          | zero => rfl
          | succ _ => rfl
      | succ r =>
          cases f2 with
          | zero => exact False.elim (Nat.not_lt_zero r h2)
          | succ f2 =>
              change 1 + ceilDivAux f1 (r + 1 - M) M = 1 + ceilDivAux f2 (r + 1 - M) M
              have hrem : r + 1 - M ≤ r := core_nat_sub_lt_of_pos hM
              have hr1 : r + 1 - M ≤ f1 := Nat.le_trans hrem (Nat.le_of_succ_le_succ h1)
              have hr2 : r + 1 - M ≤ f2 := Nat.le_trans hrem (Nat.le_of_succ_le_succ h2)
              exact congrArg (fun k => 1 + k) (ih f2 (r + 1 - M) hr1 hr2)

theorem tji_ceilDiv_zero (M : Nat) : ceilDiv 0 M = 0 := rfl

theorem tji_ceilDiv_succ {r M : Nat} (hM : 0 < M) :
    ceilDiv (r + 1) M = 1 + ceilDiv (r + 1 - M) M := by
  unfold ceilDiv
  change 1 + ceilDivAux r (r + 1 - M) M = 1 + ceilDivAux (r + 1 - M) (r + 1 - M) M
  have hrem : r + 1 - M ≤ r := core_nat_sub_lt_of_pos hM
  exact congrArg (fun k => 1 + k)
    (core_ceilDivAux_eq_of_le_fuel r (r + 1 - M) (r + 1 - M) M hM hrem (Nat.le_refl _))

theorem tji_ceilDiv_one (R : Nat) : ceilDiv R 1 = R := by
  induction R with
  | zero => rfl
  | succ r ih =>
      rw [tji_ceilDiv_succ (Nat.zero_lt_succ 0), core_nat_add_sub_cancel, ih, Nat.add_comm]

theorem tji_ceilDiv_le_iff {R M q : Nat} (hM : 0 < M) : ceilDiv R M ≤ q ↔ R ≤ q * M := by
  induction q generalizing R with
  | zero =>
      rw [Nat.zero_mul]
      cases R with
      | zero => exact ⟨fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
      | succ r =>
          rw [tji_ceilDiv_succ hM]
          constructor
          · intro h
            have hpos : 0 < 1 + ceilDiv (r + 1 - M) M := by
              rw [Nat.add_comm]
              exact Nat.zero_lt_succ _
            exact False.elim (Nat.not_lt_of_ge h hpos)
          · intro h
            exact False.elim (Nat.not_lt_zero r h)
  | succ q ih =>
      cases R with
      | zero =>
          rw [tji_ceilDiv_zero]
          exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
      | succ r =>
          rw [tji_ceilDiv_succ hM, Nat.add_comm 1 (ceilDiv (r + 1 - M) M),
              core_nat_add_mul q 1 M, Nat.one_mul]
          constructor
          · intro h
            have hq : ceilDiv (r + 1 - M) M ≤ q := Nat.le_of_succ_le_succ h
            have hsub : r + 1 - M ≤ q * M := (ih (R := r + 1 - M)).1 hq
            exact core_nat_sub_le_iff_le_add.1 hsub
          · intro h
            have hsub : r + 1 - M ≤ q * M := core_nat_sub_le_iff_le_add.2 h
            have hq : ceilDiv (r + 1 - M) M ≤ q := (ih (R := r + 1 - M)).2 hsub
            exact Nat.succ_le_succ hq

theorem tji_mul_ceilDiv_ge (R M : Nat) (hM : 0 < M) : R ≤ M * ceilDiv R M := by
  rw [Nat.mul_comm M (ceilDiv R M)]
  exact (tji_ceilDiv_le_iff hM).1 (Nat.le_refl (ceilDiv R M))

theorem tji_ceilDiv_self {R : Nat} (hR : 0 < R) : ceilDiv R R = 1 := by
  have hle : ceilDiv R R ≤ 1 := (tji_ceilDiv_le_iff hR).2 (by rw [Nat.one_mul]; exact Nat.le_refl R)
  have hge : 1 ≤ ceilDiv R R := by
    cases R with
    | zero => exact False.elim (Nat.not_lt_zero 0 hR)
    | succ r =>
        rw [tji_ceilDiv_succ hR, Nat.add_comm]
        exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.le_antisymm hle hge

theorem tji_ceilDiv_exact_mul (k M : Nat) (hM : 0 < M) : ceilDiv (k * M) M = k := by
  have hle : ceilDiv (k * M) M ≤ k := (tji_ceilDiv_le_iff hM).2 (Nat.le_refl (k * M))
  have hge : k ≤ ceilDiv (k * M) M := by
    cases core_nat_lt_or_ge (ceilDiv (k * M) M) k with
    | inl hlt =>
        have hmul : ceilDiv (k * M) M * M < k * M := core_nat_mul_lt_mul_pos_right hlt hM
        have hcov := tji_mul_ceilDiv_ge (k * M) M hM
        rw [Nat.mul_comm M (ceilDiv (k * M) M)] at hcov
        exact False.elim (Nat.not_lt_of_ge hcov hmul)
    | inr h => exact h
  exact Nat.le_antisymm hle hge

theorem tji_ceilDiv_le_self {R M : Nat} (hM : 0 < M) : ceilDiv R M ≤ R :=
  (tji_ceilDiv_le_iff hM).2 (by
    have h1 : R * 1 ≤ R * M := Nat.mul_le_mul_left R hM
    rw [Nat.mul_one] at h1
    exact h1)

theorem tji_ceilDiv_strict_lt_single {R M : Nat} (hR : 1 < R) (hM : 1 < M) : ceilDiv R M < R := by
  have hMpos : 0 < M := Nat.lt_trans (Nat.zero_lt_succ 0) hM
  cases R with
  | zero => exact False.elim (Nat.not_lt_zero 1 hR)
  | succ r =>
      have hrpos : 0 < r := Nat.lt_of_succ_lt_succ hR
      have hle : ceilDiv (r + 1) M ≤ r := (tji_ceilDiv_le_iff hMpos).2 (by
        have h2 : r * 2 ≤ r * M := Nat.mul_le_mul_left r hM
        have h2eq : r * 2 = r + r := by
          rw [Nat.mul_succ, Nat.mul_one]
        rw [h2eq] at h2
        have hstep : r + 1 ≤ r + r := Nat.add_le_add_left hrpos r
        exact Nat.le_trans hstep h2)
      exact Nat.lt_succ_of_le hle

theorem tji_ceilDiv_mono_radius {R1 R2 M : Nat} (hM : 0 < M) (h : R1 ≤ R2) :
    ceilDiv R1 M ≤ ceilDiv R2 M :=
  (tji_ceilDiv_le_iff hM).2 (by
    have hc := tji_mul_ceilDiv_ge R2 M hM
    rw [Nat.mul_comm M (ceilDiv R2 M)] at hc
    exact Nat.le_trans h hc)

theorem tji_ceilDiv_antitone_jets {R M1 M2 : Nat} (hM1 : 0 < M1) (h : M1 ≤ M2) :
    ceilDiv R M2 ≤ ceilDiv R M1 := by
  have hM2 : 0 < M2 := Nat.lt_of_lt_of_le hM1 h
  exact (tji_ceilDiv_le_iff hM2).2 (by
    have h1 := tji_mul_ceilDiv_ge R M1 hM1
    rw [Nat.mul_comm M1 (ceilDiv R M1)] at h1
    have h2 : ceilDiv R M1 * M1 ≤ ceilDiv R M1 * M2 := Nat.mul_le_mul_left (ceilDiv R M1) h
    exact Nat.le_trans h1 h2)

theorem tji_knock_survival_iff {R M tau : Nat} (hM : 0 < M) :
    survivesKnock (ceilDiv R M) tau ↔ R ≤ tau * M :=
  tji_ceilDiv_le_iff hM

theorem tji_single_seed_knocks {R tau : Nat} (h : tau < R) : ¬ survivesKnock (ceilDiv R 1) tau := by
  unfold survivesKnock
  rw [tji_ceilDiv_one]
  exact Nat.not_le_of_gt h

theorem tji_knock_rescue_exists {R tau : Nat} (hR : 0 < R) (ht : 0 < tau) :
    ∃ M : Nat, 0 < M ∧ survivesKnock (ceilDiv R M) tau := by
  refine ⟨R, hR, ?_⟩
  unfold survivesKnock
  rw [tji_ceilDiv_self hR]
  exact ht

theorem tji_saturation_floor {R M : Nat} (hR : 0 < R) (hM : R ≤ M) : ceilDiv R M = 1 := by
  have hMpos : 0 < M := Nat.lt_of_lt_of_le hR hM
  have hle : ceilDiv R M ≤ 1 := (tji_ceilDiv_le_iff hMpos).2 (by rw [Nat.one_mul]; exact hM)
  have hge : 1 ≤ ceilDiv R M := by
    cases hz : ceilDiv R M with
    | zero =>
        have hc := tji_mul_ceilDiv_ge R M hMpos
        rw [hz, Nat.mul_zero] at hc
        exact False.elim (Nat.not_lt_of_ge hc hR)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  exact Nat.le_antisymm hle hge

theorem tji_double_jets_halves_exact (k : Nat) : ceilDiv (2 * k) 2 = k := by
  rw [Nat.mul_comm 2 k]
  exact tji_ceilDiv_exact_mul k 2 (Nat.zero_lt_succ 1)

theorem tji_quad_jets_quarters_exact (k : Nat) : ceilDiv (4 * k) 4 = k := by
  rw [Nat.mul_comm 4 k]
  exact tji_ceilDiv_exact_mul k 4 (Nat.zero_lt_succ 3)

theorem tji_octa_jets_eighths_exact (k : Nat) : ceilDiv (8 * k) 8 = k := by
  rw [Nat.mul_comm 8 k]
  exact tji_ceilDiv_exact_mul k 8 (Nat.zero_lt_succ 7)

theorem tji_dist1D_self (x : Nat) : dist1D x x = 0 := by
  unfold dist1D
  rw [core_natLeB_true_of_le (Nat.le_refl x), Nat.sub_self]

theorem tji_dist1D_symm (x s : Nat) : dist1D x s = dist1D s x := by
  unfold dist1D
  cases core_nat_lt_or_ge x s with
  | inl hlt =>
      rw [core_natLeB_true_of_le (Nat.le_of_lt hlt), core_natLeB_false_of_gt hlt]
  | inr hge =>
      cases core_nat_lt_or_ge s x with
      | inl hlt2 =>
          rw [core_natLeB_false_of_gt hlt2, core_natLeB_true_of_le (Nat.le_of_lt hlt2)]
      | inr hge2 =>
          have heq : x = s := Nat.le_antisymm hge2 hge
          rw [heq, core_natLeB_true_of_le (Nat.le_refl s)]

theorem tji_dist1D_triangle (x y z : Nat) : dist1D x z ≤ dist1D x y + dist1D y z := by
  unfold dist1D
  cases core_nat_lt_or_ge x z with
  | inl hxz =>
      rw [core_natLeB_true_of_le (Nat.le_of_lt hxz)]
      cases core_nat_lt_or_ge x y with
      | inl hxy =>
          rw [core_natLeB_true_of_le (Nat.le_of_lt hxy)]
          cases core_nat_lt_or_ge y z with
          | inl hyz =>
              rw [core_natLeB_true_of_le (Nat.le_of_lt hyz)]
              have h1 : (y - x) + (z - y) = z - x := by
                apply core_nat_add_right_cancel (k := x)
                rw [core_nat_sub_add_cancel (Nat.le_of_lt hxz),
                    Nat.add_comm (y - x) (z - y), Nat.add_assoc (z - y) (y - x) x,
                    core_nat_sub_add_cancel (Nat.le_of_lt hxy),
                    core_nat_sub_add_cancel (Nat.le_of_lt hyz)]
              rw [h1]
              exact Nat.le_refl (z - x)
          | inr hzy =>
              have hzx : z - x ≤ y - x := by
                have h1 : x + (z - x) = z := core_nat_add_sub_of_le (Nat.le_of_lt hxz)
                have h2 : x + (y - x) = y := core_nat_add_sub_of_le (Nat.le_of_lt hxy)
                apply core_nat_le_of_add_le_add_left (k := x)
                rw [h1, h2]
                exact hzy
              exact Nat.le_trans hzx (Nat.le_add_right (y - x) _)
      | inr hyx =>
          have hyz : y < z := Nat.lt_of_le_of_lt hyx hxz
          have hzx : z - x ≤ z - y := by
            have h1 : x + (z - x) = z := core_nat_add_sub_of_le (Nat.le_of_lt hxz)
            have h2 : y + (z - y) = z := core_nat_add_sub_of_le (Nat.le_of_lt hyz)
            apply core_nat_le_of_add_le_add_left (k := y)
            have hle : y + (z - x) ≤ x + (z - x) := Nat.add_le_add_right hyx (z - x)
            rw [h1] at hle
            rw [h2]
            exact hle
          rw [core_natLeB_true_of_le (Nat.le_of_lt hyz)]
          exact Nat.le_trans hzx (Nat.le_add_left (z - y) _)
  | inr hzx =>
      cases core_nat_lt_or_ge z x with
      | inl hlt =>
          rw [core_natLeB_false_of_gt hlt]
          cases core_nat_lt_or_ge y x with
          | inl hyx =>
              rw [core_natLeB_false_of_gt hyx]
              cases core_nat_lt_or_ge z y with
              | inl hzy =>
                  rw [core_natLeB_false_of_gt hzy]
                  have h1 : (x - y) + (y - z) = x - z := by
                    apply core_nat_add_right_cancel (k := z)
                    rw [core_nat_sub_add_cancel hzx, Nat.add_assoc (x - y) (y - z) z,
                        core_nat_sub_add_cancel (Nat.le_of_lt hzy),
                        core_nat_sub_add_cancel (Nat.le_of_lt hyx)]
                  rw [h1]
                  exact Nat.le_refl (x - z)
              | inr hyz =>
                  rw [core_natLeB_true_of_le hyz]
                  have hle : x - z ≤ x - y := by
                    have h1 : z + (x - z) = x := core_nat_add_sub_of_le hzx
                    have h2 : y + (x - y) = x := core_nat_add_sub_of_le (Nat.le_of_lt hyx)
                    apply core_nat_le_of_add_le_add_left (k := y)
                    have hs : y + (x - z) ≤ z + (x - z) := Nat.add_le_add_right hyz (x - z)
                    rw [h1] at hs
                    rw [h2]
                    exact hs
                  exact Nat.le_trans hle (Nat.le_add_right (x - y) (z - y))
          | inr hxy =>
              have hzy : z < y := Nat.lt_of_lt_of_le hlt hxy
              rw [core_natLeB_true_of_le hxy, core_natLeB_false_of_gt hzy]
              have hle : x - z ≤ y - z := by
                have h1 : z + (x - z) = x := core_nat_add_sub_of_le hzx
                have h2 : z + (y - z) = y := core_nat_add_sub_of_le (Nat.le_of_lt hzy)
                apply core_nat_le_of_add_le_add_left (k := z)
                rw [h1, h2]
                exact hxy
              exact Nat.le_trans hle (Nat.le_add_left (y - z) (y - x))
      | inr hxz =>
          have heq : x = z := Nat.le_antisymm hxz hzx
          rw [heq, core_natLeB_true_of_le (Nat.le_refl z), Nat.sub_self]
          exact Nat.zero_le _

theorem tji_grid96_center_single_dist : maxCoverDist96 [48] = 48 := rfl

theorem tji_grid96_equi2_dist : maxCoverDist96 [24, 72] = 24 := rfl

theorem tji_grid96_equi4_dist : maxCoverDist96 [12, 36, 60, 84] = 12 := rfl

theorem tji_grid96_equi8_dist : maxCoverDist96 [6, 18, 30, 42, 54, 66, 78, 90] = 6 := rfl

theorem tji_grid96_clustered8_obstruction :
    maxCoverDist96 [0, 1, 2, 3, 4, 5, 6, 7] = 88 ∧ 12 < maxCoverDist96 [0, 1, 2, 3, 4, 5, 6, 7] := by
  have h1 : maxCoverDist96 [0, 1, 2, 3, 4, 5, 6, 7] = 88 := rfl
  rw [h1]
  exact ⟨rfl, core_nat_le_of_ble_true rfl⟩

/-! ## Section 2 (F2): Camless Freevalve Bang-Bang Integral Dominance & Pneumatic Mass-Resonance Bound -/

def sumProfile : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumProfile xs

def peakBounded (H : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ H ∧ peakBounded H xs

def hasSubPeak (H : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => x < H ∨ hasSubPeak H xs

def rampUp : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rampUp n

def rampDown : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: rampDown n

def triangleProfile (n : Nat) : List Nat := rampUp n ++ rampDown n

def freqSqOrder (k1 m1 k2 m2 : Nat) : Prop := k1 * m2 < k2 * m1

theorem fv_sumProfile_append (u v : List Nat) : sumProfile (u ++ v) = sumProfile u + sumProfile v := by
  induction u with
  | nil =>
      rw [List.nil_append]
      change sumProfile v = 0 + sumProfile v
      rw [Nat.zero_add]
  | cons x xs ih =>
      rw [List.cons_append]
      change x + sumProfile (xs ++ v) = (x + sumProfile xs) + sumProfile v
      rw [ih, Nat.add_assoc]

theorem fv_bangbang_area_exact (T H : Nat) : sumProfile (List.replicate T H) = T * H := by
  induction T with
  | zero =>
      rw [Nat.zero_mul]
      rfl
  | succ t ih =>
      change H + sumProfile (List.replicate t H) = (t + 1) * H
      rw [ih, core_nat_add_mul t 1 H, Nat.one_mul, Nat.add_comm]

theorem fv_peakBounded_le_bangbang (H : Nat) (u : List Nat) (hb : peakBounded H u) :
    sumProfile u ≤ u.length * H := by
  induction u with
  | nil =>
      rw [List.length_nil, Nat.zero_mul]
      exact Nat.le_refl 0
  | cons x xs ih =>
      rcases hb with ⟨hx, hxs⟩
      change x + sumProfile xs ≤ (xs.length + 1) * H
      rw [core_nat_add_mul xs.length 1 H, Nat.one_mul, Nat.add_comm (xs.length * H) H]
      exact core_nat_le_add_both hx (ih hxs)

theorem fv_strict_deficit_if_subpeak (H : Nat) (u : List Nat) (hb : peakBounded H u)
    (hsub : hasSubPeak H u) : sumProfile u < u.length * H := by
  induction u with
  | nil => exact False.elim hsub
  | cons x xs ih =>
      rcases hb with ⟨hx, hxs⟩
      change x + sumProfile xs < (xs.length + 1) * H
      rw [core_nat_add_mul xs.length 1 H, Nat.one_mul, Nat.add_comm (xs.length * H) H]
      cases hsub with
      | inl hxlt =>
          exact core_nat_lt_add_both hxlt (fv_peakBounded_le_bangbang H xs hxs)
      | inr htail =>
          rw [Nat.add_comm x (sumProfile xs), Nat.add_comm H (xs.length * H)]
          exact core_nat_lt_add_both (ih hxs htail) hx

theorem fv_rampUp_length (n : Nat) : (rampUp n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (rampUp n).length + 1 = n + 1
      rw [ih]

theorem fv_rampDown_length (n : Nat) : (rampDown n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (rampDown n).length + 1 = n + 1
      rw [ih]

theorem fv_triangle_length (n : Nat) : (triangleProfile n).length = 2 * n := by
  unfold triangleProfile
  rw [core_list_length_append, fv_rampUp_length, fv_rampDown_length, Nat.mul_comm 2 n,
      Nat.mul_succ, Nat.mul_one]

theorem fv_rampUp_sum_plus_rampDown_sum (n : Nat) : sumProfile (rampUp n) + sumProfile (rampDown n) = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (n + sumProfile (rampUp n)) + ((n + 1) + sumProfile (rampDown n)) = (n + 1) * (n + 1)
      rw [core_nat_add_four_swap n (sumProfile (rampUp n)) (n + 1) (sumProfile (rampDown n)), ih]
      rw [core_nat_add_mul n 1 (n + 1), Nat.mul_add n n 1, Nat.mul_one, Nat.one_mul]
      rw [Nat.add_comm (n + (n + 1)) (n * n), Nat.add_assoc (n * n) n (n + 1)]

theorem fv_triangle_sum_exact (n : Nat) : sumProfile (triangleProfile n) = n * n := by
  unfold triangleProfile
  rw [fv_sumProfile_append]
  exact fv_rampUp_sum_plus_rampDown_sum n

theorem fv_rampUp_peakBounded (n m : Nat) (h : n ≤ m) : peakBounded m (rampUp n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      exact ⟨Nat.le_trans (Nat.le_succ n) h, ih (Nat.le_trans (Nat.le_succ n) h)⟩

theorem fv_rampDown_peakBounded (n m : Nat) (h : n ≤ m) : peakBounded m (rampDown n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
      exact ⟨h, ih (Nat.le_trans (Nat.le_succ n) h)⟩

theorem fv_peakBounded_append {H : Nat} {u v : List Nat} (hu : peakBounded H u) (hv : peakBounded H v) :
    peakBounded H (u ++ v) := by
  induction u with
  | nil => exact hv
  | cons x xs ih =>
      rcases hu with ⟨hx, hxs⟩
      exact ⟨hx, ih hxs⟩

theorem fv_triangle_peakBounded (n : Nat) : peakBounded n (triangleProfile n) :=
  fv_peakBounded_append (fv_rampUp_peakBounded n n (Nat.le_refl n)) (fv_rampDown_peakBounded n n (Nat.le_refl n))

theorem fv_bangbang_exact_double_triangle (n : Nat) :
    sumProfile (List.replicate (2 * n) n) = 2 * sumProfile (triangleProfile n) := by
  rw [fv_bangbang_area_exact, fv_triangle_sum_exact, core_nat_mul_assoc]

theorem fv_bangbang_strictly_dominates_triangle {n : Nat} (hn : 0 < n) :
    sumProfile (triangleProfile n) < sumProfile (List.replicate (2 * n) n) := by
  rw [fv_bangbang_exact_double_triangle]
  have hsq : 0 < sumProfile (triangleProfile n) := by
    rw [fv_triangle_sum_exact]
    have h1 := core_nat_mul_lt_mul_pos_right hn hn
    rw [Nat.zero_mul] at h1
    exact h1
  have h2 : 2 * sumProfile (triangleProfile n) = sumProfile (triangleProfile n) + sumProfile (triangleProfile n) := by
    rw [Nat.mul_comm 2 _, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  have hlt := core_nat_add_lt_add_left (c := sumProfile (triangleProfile n)) hsq
  rw [Nat.add_zero] at hlt
  exact hlt

theorem fv_trapezoid_slew_loss {T H r : Nat} (hr : r ≤ T) : (T - r) * H + r * H = T * H := by
  rw [← core_nat_add_mul (T - r) r H, core_nat_sub_add_cancel hr]

theorem fv_trapezoid_strictly_below_bangbang {T H r : Nat} (hr0 : 0 < r) (hrT : r ≤ T) (hH : 0 < H) :
    (T - r) * H < T * H := by
  rw [← fv_trapezoid_slew_loss hrT]
  have hpos : 0 < r * H := by
    have h1 := core_nat_mul_lt_mul_pos_right hr0 hH
    rw [Nat.zero_mul] at h1
    exact h1
  have hlt := core_nat_add_lt_add_left (c := (T - r) * H) hpos
  rw [Nat.add_zero] at hlt
  exact hlt

theorem fv_trapezoid_strictly_above_triangle {h H r : Nat} (hr : r < h) (hH : 0 < H) :
    h * H < (2 * h - r) * H := by
  apply core_nat_mul_lt_mul_pos_right _ hH
  have h2 : 2 * h = h + h := by
    rw [Nat.mul_comm 2 h, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  have hrle : r ≤ h + h := Nat.le_trans (Nat.le_of_lt hr) (Nat.le_add_right h h)
  have hadd : h + r < h + h := core_nat_add_lt_add_left hr
  have hsub : (h + h - r) + r = h + h := core_nat_sub_add_cancel hrle
  rw [← hsub] at hadd
  cases core_nat_lt_or_ge h (h + h - r) with
  | inl hlt => exact hlt
  | inr hge =>
      have hbad : (h + h - r) + r ≤ h + r := Nat.add_le_add_right hge r
      exact False.elim (Nat.not_lt_of_ge hbad hadd)

theorem fv_pneumatic_lighter_mass_higher_freq {k m1 m2 : Nat} (hk : 0 < k) (hm : m2 < m1) :
    freqSqOrder k m1 k m2 :=
  core_nat_mul_lt_mul_pos_left hk hm

theorem fv_pneumatic_stiffer_spring_higher_freq {k1 k2 m : Nat} (hm : 0 < m) (hk : k1 < k2) :
    freqSqOrder k1 m k2 m :=
  core_nat_mul_lt_mul_pos_right hk hm

theorem fv_pneumatic_joint_stiffer_lighter {k1 k2 m1 m2 : Nat} (hk : k1 ≤ k2) (hm : m2 < m1) (hk1 : 0 < k1) :
    freqSqOrder k1 m1 k2 m2 := by
  unfold freqSqOrder
  have h1 : k1 * m2 < k1 * m1 := core_nat_mul_lt_mul_pos_left hk1 hm
  have h2 : k1 * m1 ≤ k2 * m1 := Nat.mul_le_mul_right m1 hk
  exact Nat.lt_of_lt_of_le h1 h2

theorem fv_pneumatic_quarter_mass_quadruples_freqSq (k m : Nat) : k * (4 * m) = (4 * k) * m := by
  rw [← core_nat_mul_assoc, Nat.mul_comm k 4]

theorem fv_pneumatic_equal_mass_no_gain (k m : Nat) : ¬ freqSqOrder k m k m :=
  Nat.lt_irrefl (k * m)

theorem fv_concrete_24x12_bangbang_vs_tri :
    sumProfile (List.replicate 24 12) = 288 ∧ sumProfile (triangleProfile 12) = 144 :=
  ⟨rfl, rfl⟩

theorem fv_concrete_24x12_slew_obstruction :
    (24 - 2) * 12 = 264 ∧ 264 < 288 ∧ 144 < 264 :=
  ⟨rfl, core_nat_le_of_ble_true rfl, core_nat_le_of_ble_true rfl⟩

/-! ## Section 3 (F3): F1 Hybrid Dual-Reservoir Co-State `lambda*` KKT Optimality & Harvest Deadband -/

def totalGain : List Nat → List Nat → Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | w :: ws, u :: us => w * u + totalGain ws us

def totalBudget : List Nat → Nat
  | [] => 0
  | u :: us => u + totalBudget us

def isFeasible : List Nat → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | u :: us, c :: cs => u ≤ c ∧ isFeasible us cs

def isCoStateOptimal (lam : Nat) : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | w :: ws, u :: us, c :: cs =>
      u ≤ c ∧ (lam < w → u = c) ∧ (w < lam → u = 0) ∧ isCoStateOptimal lam ws us cs

def allEqualWeight (w0 : Nat) : List Nat → Prop
  | [] => True
  | w :: ws => w = w0 ∧ allEqualWeight w0 ws

theorem kkt_single_segment_lagrangian {lam w u v c : Nat}
    (hv : v ≤ c) (hhigh : lam < w → u = c) (hlow : w < lam → u = 0) :
    w * v + lam * u ≤ w * u + lam * v := by
  cases core_nat_lt_or_ge lam w with
  | inl hlt =>
      have hu : u = c := hhigh hlt
      rw [hu]
      have hdiff : (c - v) * lam ≤ (c - v) * w := Nat.mul_le_mul_left (c - v) (Nat.le_of_lt hlt)
      rw [Nat.mul_comm (c - v) lam, Nat.mul_comm (c - v) w,
          core_nat_mul_sub lam c v, core_nat_mul_sub w c v] at hdiff
      have hle1 : lam * v ≤ lam * c := Nat.mul_le_mul_left lam hv
      have hle2 : w * v ≤ w * c := Nat.mul_le_mul_left w hv
      have hadd := core_nat_le_add_both hdiff (Nat.le_refl (lam * v + w * v))
      have lhs_e : (lam * c - lam * v) + (lam * v + w * v) = w * v + lam * c := by
        rw [← Nat.add_assoc, core_nat_sub_add_cancel hle1, Nat.add_comm]
      have rhs_e : (w * c - w * v) + (lam * v + w * v) = w * c + lam * v := by
        rw [Nat.add_comm (lam * v) (w * v), ← Nat.add_assoc, core_nat_sub_add_cancel hle2]
      rw [lhs_e, rhs_e] at hadd
      exact hadd
  | inr hge =>
      cases core_nat_lt_or_ge w lam with
      | inl hlt2 =>
          have hu : u = 0 := hlow hlt2
          rw [hu, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
          exact Nat.mul_le_mul_right v (Nat.le_of_lt hlt2)
      | inr hge2 =>
          have heq : w = lam := Nat.le_antisymm hge hge2
          rw [heq, Nat.add_comm]
          exact Nat.le_refl _

theorem kkt_lagrangian_sum_bound (lam : Nat) (ws us vs caps : List Nat)
    (hopt : isCoStateOptimal lam ws us caps) (hfeas : isFeasible vs caps) :
    totalGain ws vs + lam * totalBudget us ≤ totalGain ws us + lam * totalBudget vs := by
  induction ws generalizing us vs caps with
  | nil =>
      cases us with
      | nil =>
          cases caps with
          | nil =>
              cases vs with
              | nil => exact Nat.le_refl 0
              | cons _ _ => exact False.elim hfeas
          | cons _ _ => exact False.elim hopt
      | cons _ _ => exact False.elim hopt
  | cons w ws ih =>
      cases us with
      | nil => exact False.elim hopt
      | cons u us =>
          cases caps with
          | nil => exact False.elim hopt
          | cons c cs =>
              cases vs with
              | nil => exact False.elim hfeas
              | cons v vs =>
                  rcases hopt with ⟨_, hhigh, hlow, hopt_tail⟩
                  rcases hfeas with ⟨hv, hfeas_tail⟩
                  have hhead := kkt_single_segment_lagrangian hv hhigh hlow
                  have htail := ih us vs cs hopt_tail hfeas_tail
                  have hsum := core_nat_le_add_both hhead htail
                  change (w * v + totalGain ws vs) + lam * (u + totalBudget us) ≤
                         (w * u + totalGain ws us) + lam * (v + totalBudget vs)
                  rw [Nat.mul_add lam u (totalBudget us), Nat.mul_add lam v (totalBudget vs)]
                  rw [core_nat_add_four_swap (w * v) (totalGain ws vs) (lam * u) (lam * totalBudget us),
                      core_nat_add_four_swap (w * u) (totalGain ws us) (lam * v) (lam * totalBudget vs)]
                  exact hsum

theorem kkt_costate_global_optimality (lam : Nat) (ws us vs caps : List Nat)
    (hopt : isCoStateOptimal lam ws us caps) (hfeas : isFeasible vs caps)
    (hbud : totalBudget vs ≤ totalBudget us) :
    totalGain ws vs ≤ totalGain ws us := by
  have hlag := kkt_lagrangian_sum_bound lam ws us vs caps hopt hfeas
  have hlb : lam * totalBudget vs ≤ lam * totalBudget us := Nat.mul_le_mul_left lam hbud
  have hcomb : totalGain ws vs + lam * totalBudget vs ≤ totalGain ws us + lam * totalBudget vs :=
    Nat.le_trans (Nat.add_le_add_left hlb (totalGain ws vs)) hlag
  exact core_nat_le_of_add_le_add_right hcomb

theorem kkt_costate_equal_budget_optimality (lam : Nat) (ws us vs caps : List Nat)
    (hopt : isCoStateOptimal lam ws us caps) (hfeas : isFeasible vs caps)
    (hbud : totalBudget vs = totalBudget us) :
    totalGain ws vs ≤ totalGain ws us :=
  kkt_costate_global_optimality lam ws us vs caps hopt hfeas (by rw [hbud]; exact Nat.le_refl _)

theorem kkt_exchange_preserves_budget {u1 u2 d : Nat} (hd : d ≤ u1) :
    (u1 - d) + (u2 + d) = u1 + u2 := by
  rw [Nat.add_comm u2 d, ← Nat.add_assoc (u1 - d) d u2, core_nat_sub_add_cancel hd]

theorem kkt_exchange_exact_delta {w1 w2 u1 u2 d : Nat} (hw : w1 ≤ w2) (hd : d ≤ u1) :
    w1 * (u1 - d) + w2 * (u2 + d) = (w1 * u1 + w2 * u2) + d * (w2 - w1) := by
  rw [core_nat_mul_sub w1 u1 d, Nat.mul_add w2 u2 d, core_nat_mul_sub d w2 w1,
      Nat.mul_comm d w2, Nat.mul_comm d w1]
  have h1 : w1 * d ≤ w1 * u1 := Nat.mul_le_mul_left w1 hd
  have h2 : w1 * d ≤ w2 * d := Nat.mul_le_mul_right d hw
  apply core_nat_add_right_cancel (k := w1 * d)
  rw [Nat.add_assoc (w1 * u1 - w1 * d) (w2 * u2 + w2 * d) (w1 * d),
      Nat.add_comm (w2 * u2 + w2 * d) (w1 * d),
      ← Nat.add_assoc (w1 * u1 - w1 * d) (w1 * d) (w2 * u2 + w2 * d),
      core_nat_sub_add_cancel h1]
  rw [Nat.add_assoc (w1 * u1 + w2 * u2) (w2 * d - w1 * d) (w1 * d),
      core_nat_sub_add_cancel h2, Nat.add_assoc (w1 * u1) (w2 * u2) (w2 * d)]

theorem kkt_exchange_strictly_improves {w1 w2 u1 u2 d : Nat} (hw : w1 < w2) (hd0 : 0 < d) (hd : d ≤ u1) :
    w1 * u1 + w2 * u2 < w1 * (u1 - d) + w2 * (u2 + d) := by
  rw [kkt_exchange_exact_delta (Nat.le_of_lt hw) hd]
  have hdw : 0 < w2 - w1 := by
    have hsub := core_nat_add_sub_of_le (Nat.le_of_lt hw)
    cases hdiff : w2 - w1 with
    | zero =>
        rw [hdiff, Nat.add_zero] at hsub
        rw [hsub] at hw
        exact False.elim (Nat.lt_irrefl w2 hw)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hpos : 0 < d * (w2 - w1) := by
    have h1 := core_nat_mul_lt_mul_pos_right hd0 hdw
    rw [Nat.zero_mul] at h1
    exact h1
  have hlt := core_nat_add_lt_add_left (c := w1 * u1 + w2 * u2) hpos
  rw [Nat.add_zero] at hlt
  exact hlt

theorem kkt_two_segment_optimal_saturates_higher {w1 w2 u1 u2 : Nat} (hw : w1 < w2) :
    w1 * u1 + w2 * u2 ≤ w2 * (u1 + u2) := by
  rw [Nat.mul_add w2 u1 u2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right u1 (Nat.le_of_lt hw)) (w2 * u2)

theorem kkt_two_segment_strict_gain_over_split {w1 w2 u1 u2 : Nat} (hw : w1 < w2) (hu1 : 0 < u1) :
    w1 * u1 + w2 * u2 < w2 * (u1 + u2) := by
  rw [Nat.mul_add w2 u1 u2]
  exact core_nat_lt_add_both (core_nat_mul_lt_mul_pos_right hw hu1) (Nat.le_refl (w2 * u2))

theorem kkt_homogeneous_gain_eq_weight_times_budget (w0 : Nat) (ws us : List Nat)
    (heq : allEqualWeight w0 ws) (hlen : ws.length = us.length) :
    totalGain ws us = w0 * totalBudget us := by
  induction ws generalizing us with
  | nil =>
      cases us with
      | nil =>
          change 0 = w0 * 0
          rw [Nat.mul_zero]
      | cons _ _ => cases hlen
  | cons w ws ih =>
      cases us with
      | nil => cases hlen
      | cons u us =>
          rcases heq with ⟨hw, hws⟩
          change w * u + totalGain ws us = w0 * (u + totalBudget us)
          rw [hw, ih us hws (Nat.succ.inj hlen), Nat.mul_add]

theorem kkt_homogeneous_zero_reallocation_gain (w0 : Nat) (ws us vs : List Nat)
    (heq : allEqualWeight w0 ws) (hl1 : ws.length = us.length) (hl2 : ws.length = vs.length)
    (hbud : totalBudget us = totalBudget vs) :
    totalGain ws us = totalGain ws vs := by
  rw [kkt_homogeneous_gain_eq_weight_times_budget w0 ws us heq hl1,
      kkt_homogeneous_gain_eq_weight_times_budget w0 ws vs heq hl2, hbud]

theorem kkt_harvest_deploy_profit_iff {etaNum etaDen wh wd d : Nat} (hd : 0 < d) :
    d * etaDen * wh < d * etaNum * wd ↔ etaDen * wh < etaNum * wd := by
  rw [core_nat_mul_assoc d etaDen wh, core_nat_mul_assoc d etaNum wd]
  constructor
  · exact core_nat_lt_of_mul_lt_mul_left
  · exact core_nat_mul_lt_mul_pos_left hd

theorem kkt_harvest_deadband_no_profit {etaNum etaDen wh wd d : Nat}
    (hband : etaNum * wd ≤ etaDen * wh) :
    d * etaNum * wd ≤ d * etaDen * wh := by
  rw [core_nat_mul_assoc d etaNum wd, core_nat_mul_assoc d etaDen wh]
  exact Nat.mul_le_mul_left d hband

theorem kkt_harvest_no_self_arbitrage {etaNum etaDen w d : Nat}
    (heta : etaNum < etaDen) (hw : 0 < w) (hd : 0 < d) :
    d * etaNum * w < d * etaDen * w := by
  have h1 := core_nat_mul_lt_mul_pos_left hd heta
  exact core_nat_mul_lt_mul_pos_right h1 hw

theorem kkt_totalBudget_append (u v : List Nat) :
    totalBudget (u ++ v) = totalBudget u + totalBudget v := by
  induction u with
  | nil =>
      rw [List.nil_append]
      change totalBudget v = 0 + totalBudget v
      rw [Nat.zero_add]
  | cons x xs ih =>
      rw [List.cons_append]
      change x + totalBudget (xs ++ v) = (x + totalBudget xs) + totalBudget v
      rw [ih, Nat.add_assoc]

theorem kkt_totalGain_monotone_alloc (ws us vs : List Nat) (h : isFeasible us vs) :
    totalGain ws us ≤ totalGain ws vs := by
  induction ws generalizing us vs with
  | nil =>
      cases us with
      | nil =>
          cases vs with
          | nil => exact Nat.le_refl 0
          | cons _ _ => exact Nat.le_refl 0
      | cons _ _ =>
          cases vs with
          | nil => exact Nat.le_refl 0
          | cons _ _ => exact Nat.le_refl 0
  | cons w ws ih =>
      cases us with
      | nil => exact Nat.zero_le _
      | cons u us =>
          cases vs with
          | nil => exact False.elim h
          | cons v vs =>
              rcases h with ⟨huv, htail⟩
              change w * u + totalGain ws us ≤ w * v + totalGain ws vs
              exact core_nat_le_add_both (Nat.mul_le_mul_left w huv) (ih us vs htail)

theorem kkt_quantisation_dyadic_step_three_quarters (w : Nat) : 4 * w - w = 3 * w := by
  have h4 : 4 * w = 3 * w + w := by
    rw [core_nat_add_mul 3 1 w, Nat.one_mul]
  rw [h4, core_nat_add_sub_cancel]

theorem kkt_quantisation_higher_weight_higher_bit_drop {w1 w2 : Nat} (h : w1 < w2) :
    3 * w1 < 3 * w2 :=
  core_nat_mul_lt_mul_pos_left (Nat.zero_lt_succ 2) h

theorem kkt_quantisation_bit_shift_quadruples (w : Nat) : 4 * (w * 4) = 16 * w := by
  rw [Nat.mul_comm w 4, ← core_nat_mul_assoc 4 4 w]

theorem kkt_quantisation_32layer_distortion_dominance :
    4 * 64 + 4 * 16 + 8 * 4 + 16 * 1 = 368 ∧
    4 * (4 * 4 + 4 * 4 + 8 * 4 + 16 * 4 - 12) = 464 ∧
    3 * 116 < 368 :=
  ⟨rfl, rfl, core_nat_le_of_ble_true rfl⟩

theorem kkt_quantisation_32layer_exact_ratio_gt_3 :
    3 * 29 < 92 ∧ 368 * 64 = 256 * 92 :=
  ⟨core_nat_le_of_ble_true rfl, rfl⟩

theorem kkt_costate_witness_4seg_optimal :
    isCoStateOptimal 5 [10, 8, 5, 2] [4, 4, 2, 0] [4, 4, 4, 4] ∧
    totalBudget [4, 4, 2, 0] = 10 ∧
    totalGain [10, 8, 5, 2] [4, 4, 2, 0] = 82 := by
  refine ⟨?_, rfl, rfl⟩
  unfold isCoStateOptimal
  refine ⟨Nat.le_refl 4, fun _ => rfl, fun h => False.elim (core_nat_not_le_of_ble_false rfl h),
          Nat.le_refl 4, fun _ => rfl, fun h => False.elim (core_nat_not_le_of_ble_false rfl h),
          core_nat_le_of_ble_true rfl, fun h => False.elim (Nat.lt_irrefl 5 h),
          fun h => False.elim (Nat.lt_irrefl 5 h),
          Nat.zero_le 4, fun h => False.elim (core_nat_not_le_of_ble_false rfl h), fun _ => rfl, trivial⟩

theorem kkt_costate_witness_beats_uniform :
    totalGain [10, 8, 5, 2] [2, 2, 3, 3] = 57 ∧
    totalBudget [2, 2, 3, 3] = 10 ∧
    totalGain [10, 8, 5, 2] [2, 2, 3, 3] < totalGain [10, 8, 5, 2] [4, 4, 2, 0] :=
  ⟨rfl, rfl, core_nat_le_of_ble_true rfl⟩

theorem kkt_harvest_eta_4_5_witness :
    4 * 10 > 5 * 6 ∧ 4 * 5 ≤ 5 * 4 :=
  ⟨core_nat_le_of_ble_true rfl, core_nat_le_of_ble_true rfl⟩

/-! ## Section 4 (F4): Malcolm Smith's Inerter (`J-Damper`) — Relative-Acceleration & Translation Invariance -/

def inerterForce (b a1 a2 : Int) : Int := b * (a1 - a2)

def terminalForce1 (b a1 a2 : Int) : Int := -(b * (a1 - a2))

def terminalForce2 (b a1 a2 : Int) : Int := b * (a1 - a2)

def groundedMassForce (m a : Int) : Int := m * a

def inerterKinetic2 (b v1 v2 : Int) : Int := b * ((v1 - v2) * (v1 - v2))

def relativeDamperPower (c v1 v2 : Int) : Int := c * ((v1 - v2) * (v1 - v2))

theorem inerter_action_reaction (b a1 a2 : Int) :
    terminalForce1 b a1 a2 + terminalForce2 b a1 a2 = 0 :=
  core_int_neg_add_cancel (b * (a1 - a2))

theorem inerter_antisymm_terminals (b a1 a2 : Int) :
    inerterForce b a2 a1 = -(inerterForce b a1 a2) := by
  unfold inerterForce
  rw [← core_int_neg_sub a1 a2, core_int_mul_neg]

theorem inerter_rigid_body_zero (b a : Int) : inerterForce b a a = 0 := by
  unfold inerterForce
  rw [core_int_sub_self, core_int_mul_zero]

theorem inerter_translation_invariant (b a1 a2 d : Int) :
    inerterForce b (a1 + d) (a2 + d) = inerterForce b a1 a2 := by
  unfold inerterForce
  rw [core_int_sub_shift_cancel]

theorem grounded_mass_breaks_translation {m a d : Int} (hm : 0 < m) (hd : 0 < d) :
    groundedMassForce m (a + d) ≠ groundedMassForce m a := by
  unfold groundedMassForce
  rw [core_int_mul_add]
  have hpos : 0 < m * d := core_int_mul_pos hm hd
  have hlt : m * a + 0 < m * a + m * d := core_int_add_lt_add_left hpos
  rw [core_int_add_zero] at hlt
  intro heq
  exact core_int_ne_of_lt hlt heq.symm

theorem grounded_mass_nonzero_common {m a : Int} (hm : 0 < m) (ha : 0 < a) :
    0 < groundedMassForce m a :=
  core_int_mul_pos hm ha

theorem inerter_zero_inertance (a1 a2 : Int) : inerterForce 0 a1 a2 = 0 :=
  core_int_zero_mul (a1 - a2)

theorem inerter_parallel_additive (b1 b2 a1 a2 : Int) :
    inerterForce (b1 + b2) a1 a2 = inerterForce b1 a1 a2 + inerterForce b2 a1 a2 :=
  core_int_add_mul b1 b2 (a1 - a2)

theorem inerter_linear_accel (b a1 a2 c1 c2 : Int) :
    inerterForce b (a1 + c1) (a2 + c2) = inerterForce b a1 a2 + inerterForce b c1 c2 := by
  unfold inerterForce
  have hsub : (a1 + c1) - (a2 + c2) = (a1 - a2) + (c1 - c2) := by
    rcases core_int_eq_D a1 with ⟨p1, n1, rfl⟩
    rcases core_int_eq_D a2 with ⟨p2, n2, rfl⟩
    rcases core_int_eq_D c1 with ⟨q1, m1, rfl⟩
    rcases core_int_eq_D c2 with ⟨q2, m2, rfl⟩
    rw [core_d_add, core_d_add, core_d_sub, core_d_sub, core_d_sub, core_d_add]
    rw [core_nat_add_four_swap p1 q1 n2 m2, core_nat_add_four_swap n1 m1 p2 q2]
  rw [hsub, core_int_mul_add]

theorem inerter_scale_accel (b k a1 a2 : Int) :
    inerterForce b (k * a1) (k * a2) = k * inerterForce b a1 a2 := by
  unfold inerterForce
  rw [← core_int_mul_sub k a1 a2, ← core_int_mul_assoc b k (a1 - a2),
      core_int_mul_comm b k, core_int_mul_assoc k b (a1 - a2)]

theorem inerter_pos_when_rel_accel_pos {b a1 a2 : Int} (hb : 0 < b) (ha : a2 < a1) :
    0 < inerterForce b a1 a2 :=
  core_int_mul_pos hb (core_int_sub_pos_of_lt ha)

theorem inerter_common_mode_decoupling (m1 m2 k0 kc b x1 x2 a1 a2 : Int) :
    (m1 * a1 + k0 * x1 + kc * (x1 - x2) + terminalForce2 b a1 a2) +
    (m2 * a2 + k0 * x2 - kc * (x1 - x2) + terminalForce1 b a1 a2) =
    m1 * a1 + m2 * a2 + k0 * (x1 + x2) := by
  unfold terminalForce1 terminalForce2
  have hcanc_f : b * (a1 - a2) + -(b * (a1 - a2)) = 0 := core_int_add_neg_cancel (b * (a1 - a2))
  have hcanc_k : kc * (x1 - x2) + -(kc * (x1 - x2)) = 0 := core_int_add_neg_cancel (kc * (x1 - x2))
  have hgroup :
      (m1 * a1 + k0 * x1 + kc * (x1 - x2) + b * (a1 - a2)) +
      (m2 * a2 + k0 * x2 - kc * (x1 - x2) + -(b * (a1 - a2))) =
      (m1 * a1 + m2 * a2 + (k0 * x1 + k0 * x2)) +
      ((kc * (x1 - x2) + -(kc * (x1 - x2))) + (b * (a1 - a2) + -(b * (a1 - a2)))) := by
    rw [core_int_sub_eq_add_neg (m2 * a2 + k0 * x2) (kc * (x1 - x2))]
    rw [core_int_add_assoc (m1 * a1 + k0 * x1 + kc * (x1 - x2)) (b * (a1 - a2)),
        core_int_add_comm (b * (a1 - a2)) (m2 * a2 + k0 * x2 + -(kc * (x1 - x2)) + -(b * (a1 - a2))),
        core_int_add_assoc (m2 * a2 + k0 * x2 + -(kc * (x1 - x2))) (-(b * (a1 - a2))) (b * (a1 - a2)),
        core_int_add_comm (-(b * (a1 - a2))) (b * (a1 - a2)),
        ← core_int_add_assoc (m1 * a1 + k0 * x1 + kc * (x1 - x2)) (m2 * a2 + k0 * x2 + -(kc * (x1 - x2))) (b * (a1 - a2) + -(b * (a1 - a2)))]
    rw [core_int_add_assoc (m1 * a1 + k0 * x1) (kc * (x1 - x2)) (m2 * a2 + k0 * x2 + -(kc * (x1 - x2))),
        core_int_add_comm (kc * (x1 - x2)) (m2 * a2 + k0 * x2 + -(kc * (x1 - x2))),
        core_int_add_assoc (m2 * a2 + k0 * x2) (-(kc * (x1 - x2))) (kc * (x1 - x2)),
        core_int_add_comm (-(kc * (x1 - x2))) (kc * (x1 - x2)),
        ← core_int_add_assoc (m1 * a1 + k0 * x1) (m2 * a2 + k0 * x2) (kc * (x1 - x2) + -(kc * (x1 - x2)))]
    rw [core_int_add_assoc (m1 * a1 + k0 * x1 + (m2 * a2 + k0 * x2)) (kc * (x1 - x2) + -(kc * (x1 - x2))) (b * (a1 - a2) + -(b * (a1 - a2)))]
    have hmid : (m1 * a1 + k0 * x1) + (m2 * a2 + k0 * x2) = m1 * a1 + m2 * a2 + (k0 * x1 + k0 * x2) := by
      rw [core_int_add_assoc (m1 * a1) (k0 * x1) (m2 * a2 + k0 * x2),
          ← core_int_add_assoc (k0 * x1) (m2 * a2) (k0 * x2),
          core_int_add_comm (k0 * x1) (m2 * a2),
          core_int_add_assoc (m2 * a2) (k0 * x1) (k0 * x2),
          ← core_int_add_assoc (m1 * a1) (m2 * a2) (k0 * x1 + k0 * x2)]
    rw [hmid]
  rw [hgroup, hcanc_k, hcanc_f, core_int_add_zero, core_int_add_zero, core_int_mul_add]

theorem inerter_relative_mode_inertia_doubling (m b a1 a2 : Int) :
    (m * a1 + inerterForce b a1 a2) - (m * a2 - inerterForce b a1 a2) = (m + (b + b)) * (a1 - a2) := by
  unfold inerterForce
  rw [core_int_add_mul m (b + b) (a1 - a2), core_int_add_mul b b (a1 - a2), core_int_mul_sub m a1 a2]
  rw [core_int_sub_eq_add_neg (m * a1 + b * (a1 - a2)) (m * a2 - b * (a1 - a2))]
  have hneg : -(m * a2 - b * (a1 - a2)) = b * (a1 - a2) + -(m * a2) := by
    rw [core_int_neg_sub, core_int_sub_eq_add_neg]
  rw [hneg, core_int_sub_eq_add_neg (m * a1) (m * a2)]
  rw [core_int_add_assoc (m * a1) (b * (a1 - a2)) (b * (a1 - a2) + -(m * a2)),
      ← core_int_add_assoc (b * (a1 - a2)) (b * (a1 - a2)) (-(m * a2)),
      core_int_add_comm (b * (a1 - a2) + b * (a1 - a2)) (-(m * a2)),
      ← core_int_add_assoc (m * a1) (-(m * a2)) (b * (a1 - a2) + b * (a1 - a2))]

theorem inerter_kinetic_nonneg {b : Int} (hb : 0 ≤ b) (v1 v2 : Int) :
    0 ≤ inerterKinetic2 b v1 v2 :=
  core_int_mul_nonneg hb (core_int_sq_nonneg (v1 - v2))

theorem inerter_kinetic_translation_invariant (b v1 v2 d : Int) :
    inerterKinetic2 b (v1 + d) (v2 + d) = inerterKinetic2 b v1 v2 := by
  unfold inerterKinetic2
  rw [core_int_sub_shift_cancel]

theorem inerter_kinetic_zero_common (b v : Int) : inerterKinetic2 b v v = 0 := by
  unfold inerterKinetic2
  rw [core_int_sub_self, core_int_mul_zero, core_int_mul_zero]

theorem inerter_kinetic_strict_pos {b v1 v2 : Int} (hb : 0 < b) (hv : v1 - v2 ≠ 0) :
    0 < inerterKinetic2 b v1 v2 :=
  core_int_mul_pos hb (core_int_sq_pos_of_ne_zero hv)

theorem inerter_damper_power_nonneg {c : Int} (hc : 0 ≤ c) (v1 v2 : Int) :
    0 ≤ relativeDamperPower c v1 v2 :=
  core_int_mul_nonneg hc (core_int_sq_nonneg (v1 - v2))

theorem inerter_damper_power_zero_undamped (v1 v2 : Int) : relativeDamperPower 0 v1 v2 = 0 :=
  core_int_zero_mul ((v1 - v2) * (v1 - v2))

theorem inerter_damper_power_translation_invariant (c v1 v2 d : Int) :
    relativeDamperPower c (v1 + d) (v2 + d) = relativeDamperPower c v1 v2 := by
  unfold relativeDamperPower
  rw [core_int_sub_shift_cancel]

theorem inerter_effective_mass_lowers_freqSq {k m b : Nat} (hk : 0 < k) (hb : 0 < b) :
    freqSqOrder k (m + 2 * b) k m := by
  unfold freqSqOrder
  apply core_nat_mul_lt_mul_pos_left hk
  have h2b : 0 < 2 * b := by
    have h1 := core_nat_mul_lt_mul_pos_left (Nat.zero_lt_succ 1) hb
    rw [Nat.mul_zero] at h1
    exact h1
  have hlt := core_nat_add_lt_add_left (c := m) h2b
  rw [Nat.add_zero] at hlt
  exact hlt

theorem inerter_series_effective_cross {b1 b2 : Nat} (h1 : 0 < b1) (h2 : 0 < b2) :
    b1 * b2 < (b1 + b2) * b1 ∧ b1 * b2 < (b1 + b2) * b2 := by
  constructor
  · rw [core_nat_add_mul b1 b2 b1, Nat.mul_comm b2 b1]
    have hsq : 0 < b1 * b1 := by
      have t := core_nat_mul_lt_mul_pos_right h1 h1
      rw [Nat.zero_mul] at t
      exact t
    have hlt := core_nat_add_lt_add_left (c := b1 * b2) hsq
    rw [Nat.add_zero, Nat.add_comm (b1 * b2) (b1 * b1)] at hlt
    exact hlt
  · rw [core_nat_add_mul b1 b2 b2]
    have hsq : 0 < b2 * b2 := by
      have t := core_nat_mul_lt_mul_pos_right h2 h2
      rw [Nat.zero_mul] at t
      exact t
    have hlt := core_nat_add_lt_add_left (c := b1 * b2) hsq
    rw [Nat.add_zero] at hlt
    exact hlt

/-! ## Section 5 (F5): Kamm's Friction Circle & Active Torque Vectoring Strict Dominance -/

def inKammCircle (fx fy c : Int) : Prop := fx * fx + fy * fy ≤ c * c

def onKammBoundary (fx fy c : Int) : Prop := fx * fx + fy * fy = c * c

def openDiffCap (rL rR : Nat) : Nat := 2 * natMin rL rR

def torqueVecCap (rL rR : Nat) : Nat := rL + rR

theorem kamm_tv_ge_open_diff (rL rR : Nat) : openDiffCap rL rR ≤ torqueVecCap rL rR := by
  unfold openDiffCap torqueVecCap
  have h2 : 2 * natMin rL rR = natMin rL rR + natMin rL rR := by
    rw [Nat.mul_comm 2 _, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  exact core_nat_le_add_both (core_natMin_le_left rL rR) (core_natMin_le_right rL rR)

theorem kamm_tv_strict_dominates_asymm_L {rL rR : Nat} (h : rR < rL) :
    openDiffCap rL rR < torqueVecCap rL rR := by
  unfold openDiffCap torqueVecCap
  rw [core_natMin_eq_right (Nat.le_of_lt h)]
  have h2 : 2 * rR = rR + rR := by
    rw [Nat.mul_comm 2 rR, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  exact core_nat_lt_add_both h (Nat.le_refl rR)

theorem kamm_tv_strict_dominates_asymm_R {rL rR : Nat} (h : rL < rR) :
    openDiffCap rL rR < torqueVecCap rL rR := by
  unfold openDiffCap torqueVecCap
  rw [core_natMin_eq_left (Nat.le_of_lt h)]
  have h2 : 2 * rL = rL + rL := by
    rw [Nat.mul_comm 2 rL, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  exact core_nat_add_lt_add_left h

theorem kamm_tv_symmetric_null (r : Nat) : torqueVecCap r r = openDiffCap r r := by
  unfold openDiffCap torqueVecCap
  rw [core_natMin_eq_left (Nat.le_refl r), Nat.mul_comm 2 r, Nat.mul_succ, Nat.mul_one]

theorem kamm_tv_strict_iff_ne (rL rR : Nat) : openDiffCap rL rR < torqueVecCap rL rR ↔ rL ≠ rR := by
  constructor
  · intro hlt heq
    rw [heq, kamm_tv_symmetric_null] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro hne
    cases core_nat_lt_or_ge rL rR with
    | inl hlt => exact kamm_tv_strict_dominates_asymm_R hlt
    | inr hge =>
        cases core_nat_lt_or_ge rR rL with
        | inl hlt2 => exact kamm_tv_strict_dominates_asymm_L hlt2
        | inr hge2 => exact False.elim (hne (Nat.le_antisymm hge2 hge))

theorem kamm_tv_exact_excess_L {rL rR : Nat} (h : rR ≤ rL) :
    torqueVecCap rL rR - openDiffCap rL rR = rL - rR := by
  unfold openDiffCap torqueVecCap
  rw [core_natMin_eq_right h]
  have h2 : 2 * rR = rR + rR := by
    rw [Nat.mul_comm 2 rR, Nat.mul_succ, Nat.mul_one]
  rw [h2]
  apply core_nat_add_right_cancel (k := rR + rR)
  have hle : rR + rR ≤ rL + rR := Nat.add_le_add_right h rR
  rw [core_nat_sub_add_cancel hle, ← Nat.add_assoc (rL - rR) rR rR, core_nat_sub_add_cancel h]

theorem kamm_tv_four_wheel_ge_open (r1 r2 r3 r4 : Nat) :
    openDiffCap r1 r2 + openDiffCap r3 r4 ≤ torqueVecCap r1 r2 + torqueVecCap r3 r4 :=
  core_nat_le_add_both (kamm_tv_ge_open_diff r1 r2) (kamm_tv_ge_open_diff r3 r4)

theorem kamm_tv_four_wheel_strict {r1 r2 r3 r4 : Nat} (h : r2 < r1) :
    openDiffCap r1 r2 + openDiffCap r3 r4 < torqueVecCap r1 r2 + torqueVecCap r3 r4 :=
  core_nat_lt_add_both (kamm_tv_strict_dominates_asymm_L h) (kamm_tv_ge_open_diff r3 r4)

theorem kamm_open_diff_chokes_zero_inner (rL : Nat) :
    openDiffCap rL 0 = 0 ∧ torqueVecCap rL 0 = rL := by
  unfold openDiffCap torqueVecCap
  rw [core_natMin_eq_right (Nat.zero_le rL), Nat.mul_zero, Nat.add_zero]
  exact ⟨rfl, rfl⟩

theorem kamm_circle_pure_long (c : Int) : onKammBoundary c 0 c := by
  unfold onKammBoundary
  rw [core_int_mul_zero, core_int_add_zero]

theorem kamm_circle_pure_lat (c : Int) : onKammBoundary 0 c c := by
  unfold onKammBoundary
  rw [core_int_mul_zero, core_int_zero_add]

theorem kamm_circle_sign_inv {fx fy c : Int} (h : inKammCircle fx fy c) :
    inKammCircle (-fx) (-fy) c := by
  unfold inKammCircle at *
  rw [core_int_neg_mul_neg, core_int_neg_mul_neg]
  exact h

theorem kamm_circle_swap_symm {fx fy c : Int} (h : inKammCircle fx fy c) :
    inKammCircle fy fx c := by
  unfold inKammCircle at *
  rw [core_int_add_comm]
  exact h

theorem kamm_circle_lateral_reduces_long {fx fy c : Int} (h : inKammCircle fx fy c) (hy : fy ≠ 0) :
    fx * fx < c * c :=
  core_int_lt_of_add_pos_le h (core_int_sq_pos_of_ne_zero hy)

theorem kamm_circle_lateral_saturation_zero_long {fx c : Int} (h : inKammCircle fx c c) : fx = 0 := by
  unfold inKammCircle at h
  cases fx with
  | ofNat k =>
      cases k with
      | zero => rfl
      | succ k =>
          have hpos : 0 < Int.ofNat (k + 1) * Int.ofNat (k + 1) :=
            core_int_sq_pos_of_ne_zero (fun e => by cases e)
          rw [core_int_add_comm] at h
          have hlt : c * c < c * c := core_int_lt_of_add_pos_le h hpos
          exact False.elim (core_int_ne_of_lt hlt rfl)
  | negSucc k =>
      have hpos : 0 < Int.negSucc k * Int.negSucc k :=
        core_int_sq_pos_of_ne_zero (fun e => by cases e)
      rw [core_int_add_comm] at h
      have hlt : c * c < c * c := core_int_lt_of_add_pos_le h hpos
      exact False.elim (core_int_ne_of_lt hlt rfl)

theorem kamm_circle_scale {fx fy c s : Int} (h : inKammCircle fx fy c) :
    inKammCircle (s * fx) (s * fy) (s * c) := by
  unfold inKammCircle at *
  have h1 : (s * fx) * (s * fx) + (s * fy) * (s * fy) = (s * s) * (fx * fx + fy * fy) := by
    rw [core_int_mul_add]
    have e1 : (s * fx) * (s * fx) = (s * s) * (fx * fx) := by
      rw [core_int_mul_assoc s fx (s * fx), ← core_int_mul_assoc fx s fx,
          core_int_mul_comm fx s, core_int_mul_assoc s fx fx, ← core_int_mul_assoc s s (fx * fx)]
    have e2 : (s * fy) * (s * fy) = (s * s) * (fy * fy) := by
      rw [core_int_mul_assoc s fy (s * fy), ← core_int_mul_assoc fy s fy,
          core_int_mul_comm fy s, core_int_mul_assoc s fy fy, ← core_int_mul_assoc s s (fy * fy)]
    rw [e1, e2]
  have h2 : (s * c) * (s * c) = (s * s) * (c * c) := by
    rw [core_int_mul_assoc s c (s * c), ← core_int_mul_assoc c s c,
        core_int_mul_comm c s, core_int_mul_assoc s c c, ← core_int_mul_assoc s s (c * c)]
  rw [h1, h2]
  exact core_int_mul_le_mul_of_nonneg_left (core_int_sq_nonneg s) h

theorem kamm_circle_norm_coupling_sq (fx fy : Int) :
    fx * fx ≤ fx * fx + fy * fy ∧ fy * fy ≤ fx * fx + fy * fy := by
  constructor
  · exact core_int_le_add_nonneg (core_int_sq_nonneg fy)
  · rw [core_int_add_comm]
    exact core_int_le_add_nonneg (core_int_sq_nonneg fx)

theorem kamm_circle_parallelogram_bound (x1 x2 : Int) :
    (x1 + x2) * (x1 + x2) ≤ 2 * (x1 * x1 + x2 * x2) := by
  have hdiff : 2 * (x1 * x1 + x2 * x2) = (x1 + x2) * (x1 + x2) + (x1 - x2) * (x1 - x2) := by
    rw [core_int_add_mul x1 x2 (x1 + x2), core_int_mul_add x1 x1 x2, core_int_mul_add x2 x1 x2]
    rw [core_int_sub_mul x1 x2 (x1 - x2), core_int_mul_sub x1 x1 x2, core_int_mul_sub x2 x1 x2]
    rw [core_int_mul_comm x2 x1]
    have h2 : (2 : Int) * (x1 * x1 + x2 * x2) = (x1 * x1 + x2 * x2) + (x1 * x1 + x2 * x2) := by
      change (1 + 1) * (x1 * x1 + x2 * x2) = _
      rw [core_int_add_mul, core_int_one_mul]
    rw [h2]
    have hsub : (x1 * x1 - x1 * x2) - (x1 * x2 - x2 * x2) = (x1 * x1 + x2 * x2) + (-(x1 * x2) + -(x1 * x2)) := by
      rw [core_int_sub_eq_add_neg (x1 * x1 - x1 * x2) (x1 * x2 - x2 * x2),
          core_int_neg_sub (x1 * x2) (x2 * x2),
          core_int_sub_eq_add_neg (x1 * x1) (x1 * x2),
          core_int_sub_eq_add_neg (x2 * x2) (x1 * x2)]
      rw [core_int_add_assoc (x1 * x1) (-(x1 * x2)) (x2 * x2 + -(x1 * x2)),
          ← core_int_add_assoc (-(x1 * x2)) (x2 * x2) (-(x1 * x2)),
          core_int_add_comm (-(x1 * x2)) (x2 * x2),
          core_int_add_assoc (x2 * x2) (-(x1 * x2)) (-(x1 * x2)),
          ← core_int_add_assoc (x1 * x1) (x2 * x2) (-(x1 * x2) + -(x1 * x2))]
    have hadd : (x1 * x1 + x1 * x2) + (x1 * x2 + x2 * x2) = (x1 * x1 + x2 * x2) + (x1 * x2 + x1 * x2) := by
      rw [core_int_add_assoc (x1 * x1) (x1 * x2) (x1 * x2 + x2 * x2),
          ← core_int_add_assoc (x1 * x2) (x1 * x2) (x2 * x2),
          core_int_add_comm (x1 * x2 + x1 * x2) (x2 * x2),
          ← core_int_add_assoc (x1 * x1) (x2 * x2) (x1 * x2 + x1 * x2)]
    rw [hsub, hadd]
    have hcancel : (x1 * x2 + x1 * x2) + (-(x1 * x2) + -(x1 * x2)) = 0 := by
      rw [core_int_add_assoc (x1 * x2) (x1 * x2) (-(x1 * x2) + -(x1 * x2)),
          ← core_int_add_assoc (x1 * x2) (-(x1 * x2)) (-(x1 * x2)),
          core_int_add_neg_cancel, core_int_zero_add, core_int_add_neg_cancel]
    rw [core_int_add_assoc (x1 * x1 + x2 * x2) (x1 * x2 + x1 * x2) ((x1 * x1 + x2 * x2) + (-(x1 * x2) + -(x1 * x2))),
        ← core_int_add_assoc (x1 * x2 + x1 * x2) (x1 * x1 + x2 * x2) (-(x1 * x2) + -(x1 * x2)),
        core_int_add_comm (x1 * x2 + x1 * x2) (x1 * x1 + x2 * x2),
        core_int_add_assoc (x1 * x1 + x2 * x2) (x1 * x2 + x1 * x2) (-(x1 * x2) + -(x1 * x2)),
        hcancel, core_int_add_zero]
  rw [hdiff]
  exact core_int_le_add_nonneg (core_int_sq_nonneg (x1 - x2))

theorem kamm_load_transfer_conserves_sum {c0 d : Nat} (hd : d ≤ c0) :
    (c0 + d) + (c0 - d) = 2 * c0 := by
  rw [Nat.add_assoc c0 d (c0 - d), core_nat_add_sub_of_le hd,
      Nat.mul_comm 2 c0, Nat.mul_succ, Nat.mul_one]

theorem kamm_load_transfer_hurts_open_diff {c0 d : Nat} (hd0 : 0 < d) (hd : d ≤ c0) :
    openDiffCap (c0 + d) (c0 - d) < openDiffCap c0 c0 := by
  unfold openDiffCap
  have hle : c0 - d ≤ c0 + d := Nat.le_trans (Nat.sub_le c0 d) (Nat.le_add_right c0 d)
  rw [core_natMin_eq_right hle, core_natMin_eq_left (Nat.le_refl c0)]
  apply core_nat_mul_lt_mul_pos_left (Nat.zero_lt_succ 1)
  have hsub := core_nat_sub_add_cancel hd
  have hlt := core_nat_add_lt_add_left (c := c0 - d) hd0
  rw [Nat.add_zero, hsub] at hlt
  exact hlt

theorem kamm_pythagorean_witness_13_5_vs_5_4 :
    onKammBoundary 12 5 13 ∧ onKammBoundary 3 4 5 ∧
    torqueVecCap 12 3 = 15 ∧ openDiffCap 12 3 = 6 ∧
    2 * torqueVecCap 12 3 = 5 * openDiffCap 12 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kamm_alpha34_witness :
    openDiffCap 7 1 = 2 ∧ torqueVecCap 7 1 = 8 ∧ torqueVecCap 7 1 = 4 * openDiffCap 7 1 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 6 (F6): Venturi Porpoising Bifurcation + Helmholtz Phase-Matching + Axial-Flux `R^3` -/

def venturiStep (hStall h0 hLow h : Nat) : Nat :=
  match Nat.ble h hStall with | true => h0 | false => hLow

def clampedVenturiStep (hStall hClamp h0 hLow h : Nat) : Nat :=
  match Nat.ble h hStall with | true => h0 | false => natMax hClamp hLow

def iterateStep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => f (iterateStep f n x)

def helmholtzSum : List Int → Int
  | [] => 0
  | x :: xs => x + helmholtzSum xs

def alternatingWaves : Nat → Int → List Int
  | 0, _ => []
  | k + 1, A => A :: (-A) :: alternatingWaves k A

def allUnitSigns : List Int → Prop
  | [] => True
  | s :: ss => (s = 1 ∨ s = -1) ∧ allUnitSigns ss

def scaleSigns (A : Nat) : List Int → List Int
  | [] => []
  | s :: ss => (s * Int.ofNat A) :: scaleSigns A ss

def axialTorque (sigma R : Nat) : Nat := sigma * R * R * R

def radialTorque (sigma R L : Nat) : Nat := sigma * R * R * L

theorem venturi_step_from_high {hStall h0 hLow : Nat} (h2 : hStall < h0) :
    venturiStep hStall h0 hLow h0 = hLow := by
  unfold venturiStep
  rw [core_natLeB_false_of_gt h2]

theorem venturi_step_from_low {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) :
    venturiStep hStall h0 hLow hLow = h0 := by
  unfold venturiStep
  rw [core_natLeB_true_of_le h1]

theorem venturi_two_cycle_even {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) (h2 : hStall < h0) (k : Nat) :
    iterateStep (venturiStep hStall h0 hLow) (2 * k) h0 = h0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hstep]
      change venturiStep hStall h0 hLow (venturiStep hStall h0 hLow (iterateStep (venturiStep hStall h0 hLow) (2 * k) h0)) = h0
      rw [ih, venturi_step_from_high h2, venturi_step_from_low h1]

theorem venturi_two_cycle_odd {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) (h2 : hStall < h0) (k : Nat) :
    iterateStep (venturiStep hStall h0 hLow) (2 * k + 1) h0 = hLow := by
  change venturiStep hStall h0 hLow (iterateStep (venturiStep hStall h0 hLow) (2 * k) h0) = hLow
  rw [venturi_two_cycle_even h1 h2 k, venturi_step_from_high h2]

theorem venturi_porpoising_never_converges {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) (h2 : hStall < h0) (k : Nat) :
    iterateStep (venturiStep hStall h0 hLow) (2 * k) h0 ≠
    iterateStep (venturiStep hStall h0 hLow) (2 * k + 1) h0 := by
  rw [venturi_two_cycle_even h1 h2 k, venturi_two_cycle_odd h1 h2 k]
  intro heq
  have hlt : hLow < h0 := Nat.lt_of_le_of_lt h1 h2
  rw [heq] at hlt
  exact Nat.lt_irrefl hLow hlt

theorem venturi_no_fixed_point {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) (h2 : hStall < h0) (h : Nat) :
    venturiStep hStall h0 hLow h ≠ h := by
  unfold venturiStep
  cases core_nat_lt_or_ge hStall h with
  | inl hgt =>
      rw [core_natLeB_false_of_gt hgt]
      intro heq
      change hLow = h at heq
      rw [← heq] at hgt
      exact Nat.not_lt_of_ge h1 hgt
  | inr hle =>
      rw [core_natLeB_true_of_le hle]
      intro heq
      change h0 = h at heq
      rw [heq] at h2
      exact Nat.not_lt_of_ge hle h2

theorem venturi_porpoising_amp_persistent {hStall h0 hLow : Nat} (h1 : hLow ≤ hStall) (h2 : hStall < h0) (k : Nat) :
    dist1D (iterateStep (venturiStep hStall h0 hLow) (2 * k) h0)
           (iterateStep (venturiStep hStall h0 hLow) (2 * k + 1) h0) = h0 - hLow := by
  rw [venturi_two_cycle_even h1 h2 k, venturi_two_cycle_odd h1 h2 k]
  unfold dist1D
  have hlt : hLow < h0 := Nat.lt_of_le_of_lt h1 h2
  rw [core_natLeB_false_of_gt hlt]

theorem venturi_floor_clamp_fixed_point {hStall hClamp h0 hLow : Nat}
    (hc : hStall < hClamp) (hl : hLow ≤ hClamp) :
    clampedVenturiStep hStall hClamp h0 hLow hClamp = hClamp := by
  unfold clampedVenturiStep
  rw [core_natLeB_false_of_gt hc, core_natMax_eq_left hl]

theorem venturi_floor_clamp_converges_from_high {hStall hClamp h0 hLow : Nat}
    (hc : hStall < hClamp) (hl : hLow ≤ hClamp) (h0gt : hStall < h0) (k : Nat) :
    iterateStep (clampedVenturiStep hStall hClamp h0 hLow) (k + 1) h0 = hClamp := by
  induction k with
  | zero =>
      change clampedVenturiStep hStall hClamp h0 hLow h0 = hClamp
      unfold clampedVenturiStep
      rw [core_natLeB_false_of_gt h0gt, core_natMax_eq_left hl]
  | succ k ih =>
      change clampedVenturiStep hStall hClamp h0 hLow (iterateStep (clampedVenturiStep hStall hClamp h0 hLow) (k + 1) h0) = hClamp
      rw [ih]
      exact venturi_floor_clamp_fixed_point hc hl

theorem venturi_floor_clamp_converges_global {hStall hClamp h0 hLow : Nat}
    (hc : hStall < hClamp) (hl : hLow ≤ hClamp) (h0gt : hStall < h0) (h : Nat) (k : Nat) :
    iterateStep (clampedVenturiStep hStall hClamp h0 hLow) (k + 2) h = hClamp := by
  induction k with
  | zero =>
      change clampedVenturiStep hStall hClamp h0 hLow (clampedVenturiStep hStall hClamp h0 hLow h) = hClamp
      cases core_nat_lt_or_ge hStall h with
      | inl hgt =>
          have h1 : clampedVenturiStep hStall hClamp h0 hLow h = hClamp := by
            unfold clampedVenturiStep
            rw [core_natLeB_false_of_gt hgt, core_natMax_eq_left hl]
          rw [h1]
          exact venturi_floor_clamp_fixed_point hc hl
      | inr hle =>
          have h1 : clampedVenturiStep hStall hClamp h0 hLow h = h0 := by
            unfold clampedVenturiStep
            rw [core_natLeB_true_of_le hle]
          rw [h1]
          unfold clampedVenturiStep
          rw [core_natLeB_false_of_gt h0gt, core_natMax_eq_left hl]
  | succ k ih =>
      change clampedVenturiStep hStall hClamp h0 hLow (iterateStep (clampedVenturiStep hStall hClamp h0 hLow) (k + 2) h) = hClamp
      rw [ih]
      exact venturi_floor_clamp_fixed_point hc hl

theorem helmholtz_coherent_sum (N : Nat) (A : Int) :
    helmholtzSum (List.replicate N A) = Int.ofNat N * A := by
  induction N with
  | zero =>
      change (0 : Int) = 0 * A
      rw [core_int_zero_mul]
  | succ n ih =>
      change A + helmholtzSum (List.replicate n A) = Int.ofNat (n + 1) * A
      rw [ih]
      have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hsucc, core_int_add_mul, core_int_one_mul, core_int_add_comm]

theorem helmholtz_coherent_energy (N : Nat) (A : Int) :
    helmholtzSum (List.replicate N A) * helmholtzSum (List.replicate N A) =
    Int.ofNat (N * N) * (A * A) := by
  rw [helmholtz_coherent_sum]
  have hnat : Int.ofNat (N * N) = Int.ofNat N * Int.ofNat N := rfl
  rw [hnat, core_int_mul_assoc (Int.ofNat N) A (Int.ofNat N * A),
      ← core_int_mul_assoc A (Int.ofNat N) A, core_int_mul_comm A (Int.ofNat N),
      core_int_mul_assoc (Int.ofNat N) A A, ← core_int_mul_assoc (Int.ofNat N) (Int.ofNat N) (A * A)]

theorem helmholtz_coherent_vs_incoherent (N : Nat) (A : Int) :
    Int.ofNat (N * N) * (A * A) = Int.ofNat N * (Int.ofNat N * (A * A)) := by
  have hnat : Int.ofNat (N * N) = Int.ofNat N * Int.ofNat N := rfl
  rw [hnat, core_int_mul_assoc]

theorem helmholtz_coherent_strict_gain {N A : Nat} (hN : 1 < N) (hA : 0 < A) :
    N * (A * A) < (N * N) * (A * A) := by
  have hA2 : 0 < A * A := by
    have t := core_nat_mul_lt_mul_pos_right hA hA
    rw [Nat.zero_mul] at t
    exact t
  have hNpos : 0 < N := Nat.lt_trans (Nat.zero_lt_succ 0) hN
  have hNN : N < N * N := by
    have t := core_nat_mul_lt_mul_pos_left hNpos hN
    rw [Nat.mul_one] at t
    exact t
  exact core_nat_mul_lt_mul_pos_right hNN hA2

theorem helmholtz_alternating_cancels (k : Nat) (A : Int) :
    helmholtzSum (alternatingWaves k A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change A + ((-A) + helmholtzSum (alternatingWaves k A)) = 0
      rw [ih, core_int_add_zero, core_int_add_neg_cancel]

theorem helmholtz_alternating_energy_zero (k : Nat) (A : Int) :
    helmholtzSum (alternatingWaves k A) * helmholtzSum (alternatingWaves k A) = 0 := by
  rw [helmholtz_alternating_cancels, core_int_mul_zero]

theorem helmholtz_signed_bound_by_coherent (A : Nat) (signs : List Int) (hs : allUnitSigns signs) :
    helmholtzSum (scaleSigns A signs) ≤ Int.ofNat signs.length * Int.ofNat A := by
  induction signs with
  | nil =>
      change (0 : Int) ≤ 0 * Int.ofNat A
      rw [core_int_zero_mul]
      exact core_int_le_refl 0
  | cons s ss ih =>
      rcases hs with ⟨hunit, htail⟩
      change s * Int.ofNat A + helmholtzSum (scaleSigns A ss) ≤
             Int.ofNat (ss.length + 1) * Int.ofNat A
      have hsucc : Int.ofNat (ss.length + 1) * Int.ofNat A =
          Int.ofNat A + Int.ofNat ss.length * Int.ofNat A := by
        have e : Int.ofNat (ss.length + 1) = Int.ofNat ss.length + 1 := rfl
        rw [e, core_int_add_mul, core_int_one_mul, core_int_add_comm]
      rw [hsucc]
      have hhead : s * Int.ofNat A ≤ Int.ofNat A := by
        cases hunit with
        | inl h1 =>
            rw [h1, core_int_one_mul]
            exact core_int_le_refl (Int.ofNat A)
        | inr hm1 =>
            rw [hm1, core_int_neg_mul, core_int_one_mul]
            apply core_int_le_mk (k := A + A)
            rw [core_int_sub_eq_add_neg, core_int_neg_neg]
            rfl
      exact core_int_add_le_add_both hhead (ih htail)

theorem helmholtz_single_inversion_loss (N : Nat) (A : Int) :
    helmholtzSum (-A :: List.replicate N A) + (A + A) = helmholtzSum (List.replicate (N + 1) A) := by
  change (-A + helmholtzSum (List.replicate N A)) + (A + A) = A + helmholtzSum (List.replicate N A)
  rw [core_int_add_comm (-A) (helmholtzSum (List.replicate N A)),
      core_int_add_assoc (helmholtzSum (List.replicate N A)) (-A) (A + A),
      ← core_int_add_assoc (-A) A A, core_int_neg_add_cancel, core_int_zero_add, core_int_add_comm]

theorem axial_strict_dominates_radial {sigma R L : Nat} (hs : 0 < sigma) (hR : 0 < R) (hRL : L < R) :
    radialTorque sigma R L < axialTorque sigma R := by
  unfold axialTorque radialTorque
  have hbase : 0 < sigma * R * R := by
    have t1 : 0 < sigma * R := by
      have p := core_nat_mul_lt_mul_pos_right hs hR
      rw [Nat.zero_mul] at p
      exact p
    have t2 := core_nat_mul_lt_mul_pos_right t1 hR
    rw [Nat.zero_mul] at t2
    exact t2
  exact core_nat_mul_lt_mul_pos_left hbase hRL

theorem axial_eq_radial_when_square (sigma R : Nat) :
    axialTorque sigma R = radialTorque sigma R R := rfl

theorem radial_strict_dominates_axial_slender {sigma R L : Nat} (hs : 0 < sigma) (hR : 0 < R) (hLR : R < L) :
    axialTorque sigma R < radialTorque sigma R L := by
  unfold axialTorque radialTorque
  have hbase : 0 < sigma * R * R := by
    have t1 : 0 < sigma * R := by
      have p := core_nat_mul_lt_mul_pos_right hs hR
      rw [Nat.zero_mul] at p
      exact p
    have t2 := core_nat_mul_lt_mul_pos_right t1 hR
    rw [Nat.zero_mul] at t2
    exact t2
  exact core_nat_mul_lt_mul_pos_left hbase hLR

theorem axial_iff_radius_gt_length {sigma R L : Nat} (hs : 0 < sigma) (hR : 0 < R) :
    radialTorque sigma R L < axialTorque sigma R ↔ L < R := by
  constructor
  · intro h
    unfold axialTorque radialTorque at h
    exact core_nat_lt_of_mul_lt_mul_left h
  · exact axial_strict_dominates_radial hs hR

theorem axial_cubic_scale_doubling (sigma R : Nat) :
    axialTorque sigma (2 * R) = 8 * axialTorque sigma R := by
  unfold axialTorque
  have h1 : sigma * (2 * R) = 2 * (sigma * R) := by
    rw [← core_nat_mul_assoc sigma 2 R, Nat.mul_comm sigma 2, core_nat_mul_assoc 2 sigma R]
  have h2 : 2 * (sigma * R) * (2 * R) = 4 * (sigma * R * R) := by
    rw [← core_nat_mul_assoc (2 * (sigma * R)) 2 R, Nat.mul_comm (2 * (sigma * R)) 2,
        ← core_nat_mul_assoc 2 2 (sigma * R), core_nat_mul_assoc (2 * 2) (sigma * R) R]
  have h3 : 4 * (sigma * R * R) * (2 * R) = 8 * (sigma * R * R * R) := by
    rw [← core_nat_mul_assoc (4 * (sigma * R * R)) 2 R, Nat.mul_comm (4 * (sigma * R * R)) 2,
        ← core_nat_mul_assoc 2 4 (sigma * R * R), core_nat_mul_assoc (2 * 4) (sigma * R * R) R]
  rw [h1, h2, h3]

theorem radial_quadratic_scale_doubling (sigma R L : Nat) :
    radialTorque sigma (2 * R) L = 4 * radialTorque sigma R L := by
  unfold radialTorque
  have h1 : sigma * (2 * R) = 2 * (sigma * R) := by
    rw [← core_nat_mul_assoc sigma 2 R, Nat.mul_comm sigma 2, core_nat_mul_assoc 2 sigma R]
  have h2 : 2 * (sigma * R) * (2 * R) = 4 * (sigma * R * R) := by
    rw [← core_nat_mul_assoc (2 * (sigma * R)) 2 R, Nat.mul_comm (2 * (sigma * R)) 2,
        ← core_nat_mul_assoc 2 2 (sigma * R), core_nat_mul_assoc (2 * 2) (sigma * R) R]
  rw [h1, h2, core_nat_mul_assoc 4 (sigma * R * R) L]

theorem axial_vs_radial_ratio_exact (sigma R L k : Nat) (h : R = k * L) :
    axialTorque sigma R = k * radialTorque sigma R L := by
  unfold axialTorque radialTorque
  have h1 : sigma * R * R * R = sigma * R * R * (k * L) := by rw [h]
  rw [h1, ← core_nat_mul_assoc (sigma * R * R) k L, Nat.mul_comm (sigma * R * R) k,
      core_nat_mul_assoc k (sigma * R * R) L]

theorem axial_dark_matter_3to1_witness :
    axialTorque 1 3 = 27 ∧ radialTorque 1 3 1 = 9 ∧ axialTorque 1 3 = 3 * radialTorque 1 3 1 :=
  ⟨rfl, rfl, rfl⟩

theorem venturi_concrete_porpoise_vs_clamp_witness :
    iterateStep (venturiStep 10 20 5) 100 20 = 20 ∧
    iterateStep (venturiStep 10 20 5) 101 20 = 5 ∧
    iterateStep (clampedVenturiStep 10 12 20 5) 100 20 = 12 ∧
    iterateStep (clampedVenturiStep 10 12 20 5) 101 20 = 12 := by
  have hlow : 5 ≤ 10 := core_nat_le_of_ble_true rfl
  have hhigh : 10 < 20 := core_nat_le_of_ble_true rfl
  have hclamp : 10 < 12 := core_nat_le_of_ble_true rfl
  have hclow : 5 ≤ 12 := core_nat_le_of_ble_true rfl
  exact ⟨venturi_two_cycle_even hlow hhigh 50,
         venturi_two_cycle_odd hlow hhigh 50,
         venturi_floor_clamp_converges_from_high hclamp hclow hhigh 99,
         venturi_floor_clamp_converges_from_high hclamp hclow hhigh 100⟩

end F1HypercarOperators
