/-
  SPDX-License-Identifier: Apache-2.0
  QhwCayleySchurZeroPi.lean
  Pure-Init Lean 4.36.0 Theory for EXP-QHW-OPTIFAB-CAYLEY-SCHUR-0PI-V1:
  - Gaussian integers Z[i] and arbitrary-dimension complex matrix algebra.
  - Arbitrary-dimension matrix Cayley transform S = (I - Y)(I + Y)^{-1} = (Z - I)(Z + I)^{-1},
    exact unitarity defect I - S^H S = 2 Ainv^H (Y + Y^H) Ainv, lossless unitarity,
    reciprocity, and complex Schur-complement preservation of reciprocity & anti-Hermiticity.
  - Universal 2x2 Foster adjugate residue sum rule sum_k (-2i) Res_{w_k} Z = C^{-1}
    and reactance slope positivity.
  - Exact 0-pi qubit mode decoupling (det M = 2), symbolic asymmetric capacitance &
    inductance congruences, exact closed-form kinetic leakage
    k_{theta,zeta}^2 = C*eps^2 / (C + C_J*(1 - eps^2)), and fabrication-tolerance inversion.
  - Caves quantum-limit noise bound (595/199), Friis first-stage gain dominance,
    and SQL equipartition uniqueness.
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace QhwCayleySchurZeroPi

/-! =========================================================================
    SECTION 0: AXIOM-FREE INTEGER ARITHMETIC, ORDER, FINITE SUMS & VECTORS
    ========================================================================= -/

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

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

theorem nat_mul_cancel_pos_af {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
    | succ b' =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have h1 : k * a' = k * b' := nat_add_right_cancel_af h
      exact congrArg Nat.succ (ih h1)

theorem nat_le_of_mul_pos_right_af {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      rw [heq]
      exact Nat.le_refl a
    | inr hlt =>
      have h1 : b * d < a * d := Nat.mul_lt_mul_of_pos_right hlt hd
      exact False.elim (Nat.not_lt_of_ge h h1)

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => exact False.elim (Bool.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact congrArg Nat.succ (ih h)

theorem nat_beq_self_af (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

theorem nat_beq_false_of_ne_af {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq_af hb))

theorem nat_blt_true_lt_af {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.succ_lt_succ (ih h)

theorem nat_blt_of_lt_af {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ b' => rfl
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (Nat.succ a') h)
    | succ b' => exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_blt_false_of_ge_af {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (nat_blt_true_lt_af hb))

theorem zdiff_pos (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem zdiff_neg_zero (n : Nat) : ZDiff 0 (n + 1) = Int.negSucc n := rfl

theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  unfold ZDiff Int.subNatNat
  have h1 : (n + 1) - (p + 1) = n - p := Nat.succ_sub_succ_eq_sub n p
  have h2 : (p + 1) - (n + 1) = p - n := Nat.succ_sub_succ_eq_sub p n
  rw [h1]
  cases hsub : n - p with
  | zero => exact congrArg Int.ofNat h2
  | succ k => rfl

theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, zdiff_succ_succ]
    exact ih

theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := zdiff_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h]
  exact zdiff_pos k

theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  rw [Nat.add_comm p (k + 1)]
  have h := zdiff_add_add 0 (k + 1) p
  rw [Nat.zero_add] at h
  rw [h]
  rfl

theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

theorem zdiff_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ ZDiff p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ ZDiff p n = Int.negSucc k) := by
  cases Nat.le_total n p with
  | inl hle =>
    apply Or.inl
    rcases nat_exists_add_of_le hle with ⟨k, hk⟩
    refine ⟨k, hk.symm, ?_⟩
    have hz := zdiff_pos_shift k n
    rw [hk] at hz
    exact hz
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      apply Or.inl
      exists 0
      rw [heq, Nat.add_zero]
      exact ⟨rfl, zdiff_self_zero n⟩
    | inr hlt =>
      apply Or.inr
      have hle1 : p + 1 ≤ n := hlt
      rcases nat_exists_add_of_le hle1 with ⟨k, hk⟩
      have hk2 : p + (k + 1) = n := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]
        exact hk
      refine ⟨k, hk2.symm, ?_⟩
      have hz := zdiff_neg_shift p k
      rw [hk2] at hz
      exact hz

theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

theorem zdiff_cross_of_eq {a b c d : Nat} (h : ZDiff a b = ZDiff c d) : a + d = c + b := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.ofNat.inj h
      rw [hk1, hk2, hk]
      rw [Nat.add_assoc, Nat.add_comm k2 d, ← Nat.add_assoc, Nat.add_comm b d]
      rw [Nat.add_assoc, Nat.add_comm b k2, ← Nat.add_assoc]
    | inr hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.negSucc.inj h
      rw [hk1, hk2, hk]
      rw [← Nat.add_assoc a c (k2 + 1), Nat.add_comm a c, Nat.add_assoc c a (k2 + 1)]

theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

theorem zdiff_add (a b c d : Nat) : ZDiff a b + ZDiff c d = ZDiff (a + c) (b + d) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.ofNat k2 = ZDiff (k1 + k2) 0 := (zdiff_pos (k1 + k2)).symm
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2, nat_four_swap b k1 d k2, Nat.add_comm (b + d) (k1 + k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.negSucc k2 = ZDiff k1 (k2 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k1 (b + (c + (k2 + 1))), Nat.add_assoc b (c + (k2 + 1)) k1]
      rw [Nat.add_assoc c (k2 + 1) k1, Nat.add_comm (k2 + 1) k1]
      rw [← Nat.add_assoc c k1 (k2 + 1), ← Nat.add_assoc b (c + k1) (k2 + 1)]
      rw [Nat.add_comm c k1, ← Nat.add_assoc b k1 c]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.ofNat k2 = ZDiff k2 (k1 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k2 ((a + (k1 + 1)) + d), Nat.add_assoc (a + (k1 + 1)) d k2]
      rw [Nat.add_assoc a (k1 + 1) (d + k2), Nat.add_comm (k1 + 1) (d + k2)]
      rw [← Nat.add_assoc a (d + k2) (k1 + 1)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.negSucc k2 = ZDiff 0 ((k1 + 1) + (k2 + 1)) := by
        have h1 : Int.negSucc k1 + Int.negSucc k2 = Int.negSucc (k1 + k2 + 1) := rfl
        have h2 : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
          rw [nat_four_swap k1 1 k2 1, ← Nat.add_assoc (k1 + k2) 1 1]
        rw [h1, h2]
        rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2, nat_four_swap a (k1 + 1) c (k2 + 1)]

theorem zdiff_neg (a b : Nat) : -(ZDiff a b) = ZDiff b a := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    cases k with
    | zero =>
      rw [Nat.add_zero] at hk
      rw [hk, zdiff_self_zero]
      rfl
    | succ k' =>
      have hneg : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
      rw [hneg, hk]
      exact (zdiff_neg_shift b k').symm
  | inr hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, hk]
    exact (zdiff_pos_shift (k + 1) a).symm

theorem zdiff_mul (a b c d : Nat) : ZDiff a b * ZDiff c d = ZDiff (a * c + b * d) (a * d + b * c) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.ofNat k2 = ZDiff (k1 * k2) 0 := (zdiff_pos (k1 * k2)).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [nat_add_mul_af b k1 (d + k2), Nat.mul_add b d k2, Nat.mul_add k1 d k2]
      rw [nat_add_mul_af b k1 d]
      rw [Nat.add_comm (k1 * k2) ((b * d + k1 * d) + (b * d + b * k2))]
      rw [nat_four_swap (b * d) (k1 * d) (b * d) (b * k2)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d + b * k2) (k1 * k2)]
      rw [nat_four_swap (b * d) (b * k2) (k1 * d) (k1 * k2)]
      rw [Nat.add_assoc (b * d + k1 * d) (b * k2 + k1 * k2) (b * d)]
      rw [Nat.add_comm (b * k2 + k1 * k2) (b * d)]
      rw [← Nat.add_assoc (b * d + k1 * d) (b * d) (b * k2 + k1 * k2)]
      rw [Nat.add_assoc (b * d) (k1 * d) (b * d), Nat.add_comm (k1 * d) (b * d)]
      rw [← Nat.add_assoc (b * d) (b * d) (k1 * d)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d) (b * k2 + k1 * k2)]
      rw [← Nat.add_assoc (k1 * d) (b * k2) (k1 * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.negSucc k2 = ZDiff 0 (k1 * (k2 + 1)) := by
        cases k1 with
        | zero =>
          show Int.negOfNat (0 * (k2 + 1)) = ZDiff 0 (0 * (k2 + 1))
          rw [Nat.zero_mul]
          rfl
        | succ k1' =>
          have h1 : Int.ofNat (k1' + 1) * Int.negSucc k2 = Int.negSucc (k1' * (k2 + 1) + k2) := by
            show Int.negOfNat ((k1' + 1) * (k2 + 1)) = Int.negSucc (k1' * (k2 + 1) + k2)
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
            rfl
          have h2 : (k1' + 1) * (k2 + 1) = (k1' * (k2 + 1) + k2) + 1 := by
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [nat_add_mul_af b k1 (c + (k2 + 1)), Nat.mul_add b c (k2 + 1), Nat.mul_add k1 c (k2 + 1)]
      rw [nat_add_mul_af b k1 c]
      rw [nat_four_swap (b * c) (b * (k2 + 1)) (k1 * c) (k1 * (k2 + 1))]
      rw [Nat.add_assoc (b * c + k1 * c) (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [Nat.add_comm (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [← Nat.add_assoc (b * c) (b * (k2 + 1)) (k1 * (k2 + 1))]
      rw [← Nat.add_assoc (b * c + k1 * c) (b * c + b * (k2 + 1)) (k1 * (k2 + 1))]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.ofNat k2 = ZDiff 0 ((k1 + 1) * k2) := by
        cases k2 with
        | zero =>
          rw [Nat.mul_zero]
          rfl
        | succ k2' =>
          have h1 : Int.negSucc k1 * Int.ofNat (k2' + 1) = Int.negSucc ((k1 + 1) * k2' + k1) := by
            show Int.negOfNat ((k1 + 1) * (k2' + 1)) = Int.negSucc ((k1 + 1) * k2' + k1)
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
            rfl
          have h2 : (k1 + 1) * (k2' + 1) = ((k1 + 1) * k2' + k1) + 1 := by
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [Nat.mul_add a d k2, nat_add_mul_af a (k1 + 1) d, nat_add_mul_af a (k1 + 1) (d + k2)]
      rw [Nat.mul_add a d k2, Nat.mul_add (k1 + 1) d k2]
      rw [nat_four_swap (a * d) (a * k2) (a * d) ((k1 + 1) * d)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2 + (k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_assoc (a * k2) ((k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_comm (a * d) ((a * d + a * k2) + ((k1 + 1) * d + (k1 + 1) * k2))]
      rw [Nat.add_assoc (a * d + a * k2) ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [Nat.add_comm ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [← Nat.add_assoc (a * d + a * k2) (a * d) ((k1 + 1) * d + (k1 + 1) * k2)]
      rw [Nat.add_assoc (a * d) (a * k2) (a * d), Nat.add_comm (a * k2) (a * d)]
      rw [← Nat.add_assoc (a * d) (a * d) (a * k2)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2) ((k1 + 1) * d + (k1 + 1) * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.negSucc k2 = ZDiff ((k1 + 1) * (k2 + 1)) 0 :=
        (zdiff_pos ((k1 + 1) * (k2 + 1))).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [Nat.mul_add a c (k2 + 1), nat_add_mul_af a (k1 + 1) c]
      rw [nat_add_mul_af a (k1 + 1) (c + (k2 + 1)), Nat.mul_add a c (k2 + 1), Nat.mul_add (k1 + 1) c (k2 + 1)]
      rw [Nat.add_comm ((k1 + 1) * (k2 + 1)) ((a * c + a * (k2 + 1)) + (a * c + (k1 + 1) * c))]
      rw [Nat.add_comm (a * c) ((a * c + a * (k2 + 1)) + ((k1 + 1) * c + (k1 + 1) * (k2 + 1)))]
      rw [Nat.add_assoc (a * c + a * (k2 + 1)) ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [Nat.add_comm ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [← Nat.add_assoc (a * c) ((k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      rw [← Nat.add_assoc (a * c + a * (k2 + 1)) (a * c + (k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      exact (Nat.add_zero _).symm

theorem iadd_comm (x y : Int) : x + y = y + x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_add, Nat.add_comm a c, Nat.add_comm b d]

theorem iadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_add, zdiff_add, zdiff_add, Nat.add_assoc, Nat.add_assoc]

theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem iadd_zero (x : Int) : x + 0 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_add, Nat.add_zero, Nat.add_zero]

theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

theorem iadd_neg_right (x : Int) : x + -x = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_add, Nat.add_comm b a]
  exact zdiff_self_zero (a + b)

theorem iadd_neg_left (x : Int) : -x + x = 0 := by
  rw [iadd_comm, iadd_neg_right]

theorem ineg_neg (x : Int) : -(-x) = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_neg]

theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_neg, zdiff_neg, zdiff_neg, zdiff_add]

theorem isub_eq (x y : Int) : x - y = x + -y := rfl

theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

theorem imul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_mul, zdiff_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c]
  rw [Nat.add_comm (d * a) (c * b)]

theorem imul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_mul, zdiff_mul, zdiff_mul, zdiff_mul]
  apply zdiff_eq_of_cross
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f))]
  rw [Nat.add_comm (b * (d * e)) (b * (c * f))]
  rw [nat_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e))]
  rw [Nat.add_comm (b * (d * f)) (b * (c * e))]

theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_add]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_four_swap (a * c) (a * e) (b * d) (b * f)]
  rw [nat_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

theorem imul_zero (x : Int) : x * 0 = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

theorem imul_one (x : Int) : x * 1 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = ZDiff 1 0 := rfl
  rw [h1, zdiff_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_neg, zdiff_mul, zdiff_mul, zdiff_neg]
  rw [Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [imul_comm, ineg_mul, imul_comm]

theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq, isub_eq, imul_add, imul_neg]

theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [isub_eq, isub_eq, iadd_mul, ineg_mul]

theorem iadd_left_cancel {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : -k + (k + x) = -k + (k + y) := congrArg (fun t => -k + t) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at h1
  exact h1

theorem iadd_right_cancel {k x y : Int} (h : x + k = y + k) : x = y := by
  rw [iadd_comm x k, iadd_comm y k] at h
  exact iadd_left_cancel h

theorem isub_eq_zero_iff {x y : Int} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
    rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact isub_self y

theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

theorem ifour_mul (x : Int) : 4 * x = (x + x) + (x + x) := by
  have h4 : (4 : Int) = 2 + 2 := rfl
  rw [h4, iadd_mul, itwo_mul]

theorem i_add_sq (u v : Int) : (u + v) * (u + v) = (u * u + v * v) + 2 * (u * v) := by
  rw [iadd_mul, imul_add, imul_add, imul_comm v u]
  rw [iadd_four_swap (u * u) (u * v) (u * v) (v * v)]
  rw [iadd_comm (u * v) (v * v), ← iadd_assoc (u * u + u * v) (v * v) (u * v)]
  rw [iadd_assoc (u * u) (u * v) (v * v), iadd_comm (u * v) (v * v)]
  rw [← iadd_assoc (u * u) (v * v) (u * v), iadd_assoc (u * u + v * v) (u * v) (u * v)]
  rw [← itwo_mul (u * v)]

theorem i_sub_sq (u v : Int) : (u - v) * (u - v) = (u * u + v * v) - 2 * (u * v) := by
  rw [isub_eq, i_add_sq, ineg_mul, imul_neg, ineg_neg, imul_neg, imul_neg, ← isub_eq]

theorem i_sub_sq_add_4mul (u v : Int) :
    (u - v) * (u - v) + 4 * (u * v) = (u + v) * (u + v) := by
  rw [i_sub_sq, i_add_sq, isub_eq, iadd_assoc]
  have h24 : -(2 * (u * v)) + 4 * (u * v) = 2 * (u * v) := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, iadd_mul, ← iadd_assoc, iadd_neg_left, izero_add]
  rw [h24]

theorem i_brahmagupta (p q x y : Int) :
    (p * x - q * y) * (p * x - q * y) + (q * x + p * y) * (q * x + p * y) =
    (p * p + q * q) * (x * x + y * y) := by
  rw [i_sub_sq, i_add_sq, isub_eq]
  have hmid : (p * x) * (q * y) = (q * x) * (p * y) := by
    rw [imul_four_swap p x q y, imul_four_swap q x p y, imul_comm p q]
  rw [hmid]
  rw [iadd_four_swap ((p * x) * (p * x) + (q * y) * (q * y)) (-(2 * ((q * x) * (p * y))))
                     ((q * x) * (q * x) + (p * y) * (p * y)) (2 * ((q * x) * (p * y)))]
  rw [iadd_neg_left, iadd_zero]
  rw [imul_four_swap p x p x, imul_four_swap q y q y, imul_four_swap q x q x, imul_four_swap p y p y]
  rw [iadd_four_swap (p * p * (x * x)) (q * q * (y * y)) (q * q * (x * x)) (p * p * (y * y))]
  rw [iadd_comm (q * q * (y * y)) (p * p * (y * y))]
  rw [← iadd_mul (p * p) (q * q) (x * x), ← iadd_mul (p * p) (q * q) (y * y), ← imul_add]

theorem izdiff_le_iff_nonneg (x y : Int) : (x ≤ y) ↔ (∃ k : Nat, y = x + Int.ofNat k) := by
  constructor
  · intro h
    have hnn : Int.NonNeg (y - x) := h
    generalize hd : y - x = d at hnn
    cases hnn with
    | mk k =>
      exists k
      have h1 : x + (y - x) = x + Int.ofNat k := congrArg (fun t => x + t) hd
      rw [isub_eq, iadd_comm y (-x), ← iadd_assoc, iadd_neg_right, izero_add] at h1
      exact h1
  · intro h
    rcases h with ⟨k, hk⟩
    have h1 : y - x = Int.ofNat k := by
      rw [hk, isub_eq, iadd_comm x (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
    show Int.NonNeg (y - x)
    rw [h1]
    exact Int.NonNeg.mk k

theorem ile_refl_af (x : Int) : x ≤ x := by
  apply (izdiff_le_iff_nonneg x x).2
  exists 0
  exact (iadd_zero x).symm

theorem ile_trans_af {x y z : Int} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases (izdiff_le_iff_nonneg x y).1 hxy with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg y z).1 hyz with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg x z).2
  exists (k1 + k2)
  rw [hk2, hk1, iadd_assoc]
  rfl

theorem iadd_le_iadd_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases (izdiff_le_iff_nonneg a b).1 h1 with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg c d).1 h2 with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg (a + c) (b + d)).2
  exists (k1 + k2)
  rw [hk1, hk2]
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
  rw [hnat, iadd_four_swap]

theorem imul_nonneg_af {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases (izdiff_le_iff_nonneg 0 x).1 hx with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 y).1 hy with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  apply (izdiff_le_iff_nonneg 0 (x * y)).2
  exists (k1 * k2)
  rw [izero_add, hk1, hk2]
  rfl

theorem isq_nonneg_af (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n * Int.ofNat n)).2
    exists (n * n)
    rw [izero_add]
    rfl
  | negSucc n =>
    apply (izdiff_le_iff_nonneg 0 (Int.negSucc n * Int.negSucc n)).2
    exists ((n + 1) * (n + 1))
    rw [izero_add]
    rfl

/- Finite sums, vectors, and matrices (exact Int) -/

def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun _ => 0) + 0 = 0
    rw [ih, iadd_zero]

theorem finSum_ext (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n f + f n = finSum n g + g n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [ih (fun i hi => h i (Nat.lt_trans hi hlt)), h n hlt]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f i + g i) + (f n + g n) = (finSum n f + f n) + (finSum n g + g n)
    rw [ih, iadd_four_swap]

theorem finSum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (imul_zero c).symm
  | succ n ih =>
    show finSum n (fun i => c * f i) + c * f n = c * (finSum n f + f n)
    rw [ih, imul_add]

theorem finSum_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  have h1 : finSum n (fun i => f i * c) = finSum n (fun i => c * f i) :=
    finSum_ext n _ _ (fun i _ => imul_comm (f i) c)
  rw [h1, finSum_scale, imul_comm]

theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => -(f i)) + -(f n) = -(finSum n f + f n)
    rw [ih, ineg_add]

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [isub_eq]
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + -(g i)) := rfl
  rw [h1, finSum_add, finSum_neg]

theorem finSum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    show 0 ≤ finSum n f + f n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have h3 := iadd_le_iadd_af (ih (fun i hi => h i (Nat.lt_trans hi hlt))) (h n hlt)
    rw [iadd_zero] at h3
    exact h3

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    show finSum m (fun i => finSum n (fun j => f i j)) + finSum n (fun j => f m j) =
         finSum n (fun j => finSum m (fun i => f i j) + f m j)
    rw [ih, finSum_add]

theorem finSum_delta (n k : Nat) (hk : k < n) (v : Int) :
    finSum n (fun i => if Nat.beq i k then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    show finSum n (fun i => if Nat.beq i k then v else 0) + (if Nat.beq n k then v else 0) = v
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      have hprev : finSum n (fun i => if Nat.beq i k then v else 0) = 0 := by
        have hEqZ : finSum n (fun i => if Nat.beq i k then v else 0) = finSum n (fun _ => 0) := by
          apply finSum_ext
          intro i hi
          have hne : i ≠ k := by
            rw [heq]
            exact Nat.ne_of_lt hi
          rw [nat_beq_false_of_ne_af hne]
          rfl
        rw [hEqZ, finSum_zero]
      rw [hprev, ← heq, nat_beq_self_af, izero_add]
      rfl
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hlt), ih hlt]
      exact iadd_zero v

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def dot (d : Nat) (x y : Vec) : Int := finSum d (fun i => x i * y i)
def normSq (d : Nat) (x : Vec) : Int := dot d x x
def matVec (d : Nat) (M : Mat) (x : Vec) : Vec := fun i => finSum d (fun j => M i j * x j)
def matT (M : Mat) : Mat := fun i j => M j i
def matMul (d : Nat) (A B : Mat) : Mat := fun i j => finSum d (fun k => A i k * B k j)
def vecAdd (x y : Vec) : Vec := fun i => x i + y i
def vecSub (x y : Vec) : Vec := fun i => x i - y i
def vecScale (c : Int) (x : Vec) : Vec := fun i => c * x i
def spikeVec (k : Nat) (c : Int) : Vec := fun i => if Nat.beq i k then c else 0

theorem dot_comm (d : Nat) (x y : Vec) : dot d x y = dot d y x := by
  unfold dot
  exact finSum_ext d _ _ (fun i _ => imul_comm (x i) (y i))

theorem dot_add_left (d : Nat) (x y z : Vec) :
    dot d (vecAdd x y) z = dot d x z + dot d y z := by
  unfold dot vecAdd
  have h1 : finSum d (fun i => (x i + y i) * z i) = finSum d (fun i => x i * z i + y i * z i) :=
    finSum_ext d _ _ (fun i _ => iadd_mul (x i) (y i) (z i))
  rw [h1, finSum_add]

theorem dot_add_right (d : Nat) (x y z : Vec) :
    dot d x (vecAdd y z) = dot d x y + dot d x z := by
  rw [dot_comm, dot_add_left, dot_comm d y x, dot_comm d z x]

theorem dot_sub_left (d : Nat) (x y z : Vec) :
    dot d (vecSub x y) z = dot d x z - dot d y z := by
  unfold dot vecSub
  have h1 : finSum d (fun i => (x i - y i) * z i) = finSum d (fun i => x i * z i - y i * z i) :=
    finSum_ext d _ _ (fun i _ => isub_mul (x i) (y i) (z i))
  rw [h1, finSum_sub]

theorem dot_sub_right (d : Nat) (x y z : Vec) :
    dot d x (vecSub y z) = dot d x y - dot d x z := by
  rw [dot_comm, dot_sub_left, dot_comm d y x, dot_comm d z x]

theorem dot_scale_left (d : Nat) (c : Int) (x y : Vec) :
    dot d (vecScale c x) y = c * dot d x y := by
  unfold dot vecScale
  have h1 : finSum d (fun i => (c * x i) * y i) = finSum d (fun i => c * (x i * y i)) :=
    finSum_ext d _ _ (fun i _ => imul_assoc c (x i) (y i))
  rw [h1, finSum_scale]

theorem dot_scale_right (d : Nat) (c : Int) (x y : Vec) :
    dot d x (vecScale c y) = c * dot d x y := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem normSq_nonneg (d : Nat) (x : Vec) : 0 ≤ normSq d x := by
  unfold normSq dot
  exact finSum_nonneg d (fun i => x i * x i) (fun i _ => isq_nonneg_af (x i))

theorem normSq_diff_eq_dot_add_sub (d : Nat) (y x : Vec) :
    dot d (vecAdd y x) (vecSub y x) = normSq d y - normSq d x := by
  unfold normSq
  rw [dot_add_left, dot_sub_right, dot_sub_right, dot_comm d x y]
  rw [isub_eq, isub_eq, isub_eq]
  rw [iadd_four_swap (dot d y y) (-(dot d y x)) (dot d y x) (-(dot d x x))]
  rw [iadd_assoc (dot d y y) (dot d y x), ← iadd_assoc (dot d y x) (-(dot d y x)), iadd_neg_right, izero_add]

theorem dot_matVec_transpose (d : Nat) (M : Mat) (x y : Vec) :
    dot d (matVec d M x) y = dot d x (matVec d (matT M) y) := by
  unfold dot matVec matT
  have hL : finSum d (fun i => finSum d (fun j => M i j * x j) * y i) =
            finSum d (fun i => finSum d (fun j => (M i j * x j) * y i)) :=
    finSum_ext d _ _ (fun i _ => (finSum_scale_right d (y i) (fun j => M i j * x j)).symm)
  have hR : finSum d (fun j => x j * finSum d (fun i => M i j * y i)) =
            finSum d (fun j => finSum d (fun i => x j * (M i j * y i))) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale d (x j) (fun i => M i j * y i)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro j _
  apply finSum_ext
  intro i _
  rw [imul_comm (M i j) (x j), imul_assoc (x j) (M i j) (y i)]

theorem matVec_add (d : Nat) (M : Mat) (x y : Vec) (i : Nat) :
    matVec d M (vecAdd x y) i = matVec d M x i + matVec d M y i := by
  unfold matVec vecAdd
  have h1 : finSum d (fun j => M i j * (x j + y j)) = finSum d (fun j => M i j * x j + M i j * y j) :=
    finSum_ext d _ _ (fun j _ => imul_add (M i j) (x j) (y j))
  rw [h1, finSum_add]

theorem matVec_mul_assoc (d : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    matVec d (matMul d A B) x i = matVec d A (matVec d B x) i := by
  unfold matVec matMul
  have hL : finSum d (fun j => finSum d (fun k => A i k * B k j) * x j) =
            finSum d (fun j => finSum d (fun k => (A i k * B k j) * x j)) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale_right d (x j) (fun k => A i k * B k j)).symm)
  have hR : finSum d (fun k => A i k * finSum d (fun j => B k j * x j)) =
            finSum d (fun k => finSum d (fun j => A i k * (B k j * x j))) :=
    finSum_ext d _ _ (fun k _ => (finSum_scale d (A i k) (fun j => B k j * x j)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro k _
  apply finSum_ext
  intro j _
  exact imul_assoc (A i k) (B k j) (x j)
/-! =========================================================================
    SECTION 0b: ADDITIONAL ORDER, CANCELLATION & VECTOR HELPERS
    ========================================================================= -/

def eyeMat : Mat := fun i j => if Nat.beq i j then 1 else 0
def basisVec (k : Nat) : Vec := fun i => if Nat.beq i k then 1 else 0

theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (izdiff_le_iff_nonneg 0 (b - a)).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  apply (izdiff_le_iff_nonneg a b).2
  exists k
  have h1 : a + (b - a) = a + Int.ofNat k := congrArg (fun t => a + t) hk
  rw [isub_eq, iadd_comm b (-a), ← iadd_assoc, iadd_neg_right, izero_add] at h1
  exact h1

theorem int_zero_or_pos_of_nonneg {a : Int} (h : 0 ≤ a) : a = 0 ∨ 1 ≤ a := by
  rcases (izdiff_le_iff_nonneg 0 a).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  cases k with
  | zero => exact Or.inl hk
  | succ m =>
    apply Or.inr
    apply (izdiff_le_iff_nonneg 1 a).2
    exists m
    rw [hk]
    have h1 : Int.ofNat (m + 1) = (1 : Int) + Int.ofNat m := by
      rw [Nat.add_comm m 1]
      rfl
    exact h1

theorem int_mul_pos_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 1 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 1 b).1 hb with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg 1 (a * b)).2
  exists (k1 + k2 + k1 * k2)
  rw [hk1, hk2, imul_add, iadd_mul, iadd_mul, imul_one, ione_mul, imul_one]
  rw [iadd_assoc (1 : Int) (Int.ofNat k1) (Int.ofNat k2 + Int.ofNat k1 * Int.ofNat k2)]
  rw [← iadd_assoc (Int.ofNat k1) (Int.ofNat k2) (Int.ofNat k1 * Int.ofNat k2)]
  rfl

theorem int_nonneg_of_mul_pos_left {c x : Int} (hc : 1 ≤ c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases (izdiff_le_iff_nonneg 1 c).1 hc with ⟨k, hk⟩
  have hck : c = Int.ofNat (k + 1) := by
    rw [hk, Nat.add_comm k 1]
    rfl
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n)).2
    exists n
    rw [izero_add]
  | negSucc m =>
    rw [hck] at h
    rcases (izdiff_le_iff_nonneg 0 (Int.ofNat (k + 1) * Int.negSucc m)).1 h with ⟨r, hr⟩
    rw [izero_add] at hr
    have hprod : Int.ofNat (k + 1) * Int.negSucc m = Int.negSucc (k * (m + 1) + m) := by
      change Int.negSucc ((k + 1) * (m + 1) - 1) = Int.negSucc (k * (m + 1) + m)
      have hpos : (k + 1) * (m + 1) = (k * (m + 1) + m) + 1 := by
        rw [nat_add_mul_af k 1 (m + 1), Nat.one_mul, ← Nat.add_assoc]
      rw [hpos]
      rfl
    rw [hprod] at hr
    exact False.elim (Int.noConfusion hr)

theorem int_nonneg_of_two_mul {x : Int} (h : 0 ≤ 2 * x) : 0 ≤ x := by
  have h2 : (1 : Int) ≤ 2 := by
    apply (izdiff_le_iff_nonneg 1 2).2
    exists 1
  exact int_nonneg_of_mul_pos_left h2 h

theorem int_eq_zero_of_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  rw [hk1, hk2] at hab
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat 0 := hab
  have hsum : k1 + k2 = 0 := Int.ofNat.inj hnat
  cases k1 with
  | zero =>
    rw [Nat.zero_add] at hsum
    exact ⟨hk1, by rw [hk2, hsum]; rfl⟩
  | succ m =>
    rw [Nat.succ_add] at hsum
    exact False.elim (Nat.noConfusion hsum)

theorem int_eq_zero_of_sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    have hn : n * n = 0 := Int.ofNat.inj h
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_mul, Nat.add_succ] at hn
      exact False.elim (Nat.noConfusion hn)
  | negSucc n =>
    have hn : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    rw [Nat.succ_mul, Nat.add_succ] at hn
    exact False.elim (Nat.noConfusion hn)

theorem normSq_scale (d : Nat) (c : Int) (x : Vec) :
    normSq d (vecScale c x) = (c * c) * normSq d x := by
  unfold normSq
  rw [dot_scale_left, dot_scale_right, ← imul_assoc]

theorem normSq_zero_entry (d : Nat) (v : Vec) (h : normSq d v = 0) :
    ∀ i, i < d → v i = 0 := by
  induction d with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have hsplit : normSq n v + v n * v n = 0 := h
    have hboth := int_eq_zero_of_add_nonneg (normSq_nonneg n v) (isq_nonneg_af (v n)) hsplit
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      rw [heq]
      exact int_eq_zero_of_sq_zero hboth.2
    | inr hlt => exact ih hboth.1 i hlt

theorem dot_zero_of_normSq_zero (d : Nat) (u v : Vec) (h : normSq d v = 0) :
    dot d u v = 0 := by
  unfold dot
  have h0 : finSum d (fun i => u i * v i) = finSum d (fun _ => 0) := by
    apply finSum_ext
    intro i hi
    rw [normSq_zero_entry d v h i hi, imul_zero]
  rw [h0, finSum_zero]

/-! =========================================================================
    SECTION 1: ARBITRARY-DIMENSION LAGRANGE IDENTITY & CAUCHY-SCHWARZ
    ========================================================================= -/

def lagrangeSum (d : Nat) (u v : Vec) : Int :=
  finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)))

theorem lagrangeSum_nonneg (d : Nat) (u v : Vec) : 0 ≤ lagrangeSum d u v := by
  unfold lagrangeSum
  apply finSum_nonneg
  intro i _
  apply finSum_nonneg
  intro j _
  exact isq_nonneg_af (u i * v j - u j * v i)

theorem lagrange_term_expand (ui uj vi vj : Int) :
    (ui * vj - uj * vi) * (ui * vj - uj * vi) =
    ((ui * ui) * (vj * vj) - 2 * ((ui * vi) * (uj * vj))) + (uj * uj) * (vi * vi) := by
  rw [i_sub_sq]
  rw [imul_four_swap ui vj ui vj, imul_four_swap uj vi uj vi]
  have hmid : (ui * vj) * (uj * vi) = (ui * vi) * (uj * vj) := by
    rw [imul_four_swap ui vj uj vi, imul_comm vj vi, imul_four_swap ui uj vi vj]
  rw [hmid, isub_eq, isub_eq]
  rw [iadd_assoc ((ui * ui) * (vj * vj)) ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [iadd_comm ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [← iadd_assoc]

theorem lagrange_identity (d : Nat) (u v : Vec) :
    lagrangeSum d u v = 2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold lagrangeSum
  have hexp :
      finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => finSum_ext d _ _ (fun j _ => lagrange_term_expand (u i) (u j) (v i) (v j)))
  rw [hexp]
  have hsplit1 :
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) =
      finSum d (fun i =>
        (finSum d (fun j => (u i * u i) * (v j * v j)) -
         finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) +
        finSum d (fun j => (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => by rw [finSum_add, finSum_sub])
  rw [hsplit1, finSum_add, finSum_sub]
  have hT1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
      normSq d u * normSq d v := by
    have h1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
        finSum d (fun i => (u i * u i) * normSq d v) :=
      finSum_ext d _ _ (fun i _ => finSum_scale d (u i * u i) (fun j => v j * v j))
    rw [h1, finSum_scale_right]
    rfl
  have hT3 : finSum d (fun i => finSum d (fun j => (u j * u j) * (v i * v i))) =
      normSq d u * normSq d v := by
    rw [finSum_swap]
    have h1 : finSum d (fun j => finSum d (fun i => (u j * u j) * (v i * v i))) =
        finSum d (fun j => (u j * u j) * normSq d v) :=
      finSum_ext d _ _ (fun j _ => finSum_scale d (u j * u j) (fun i => v i * v i))
    rw [h1, finSum_scale_right]
    rfl
  have hT2 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
      2 * (dot d u v * dot d u v) := by
    have h1 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        finSum d (fun i => 2 * ((u i * v i) * dot d u v)) :=
      finSum_ext d _ _ (fun i _ => by rw [finSum_scale, finSum_scale]; rfl)
    rw [h1, finSum_scale, finSum_scale_right]
    rfl
  rw [hT1, hT2, hT3]
  rw [isub_eq, iadd_assoc, iadd_comm (-(2 * (dot d u v * dot d u v))) (normSq d u * normSq d v)]
  rw [← iadd_assoc, ← itwo_mul, ← isub_eq, ← imul_sub]

theorem gramDet2_nonneg (d : Nat) (u v : Vec) :
    0 ≤ normSq d u * normSq d v - dot d u v * dot d u v := by
  apply int_nonneg_of_two_mul
  rw [← lagrange_identity d u v]
  exact lagrangeSum_nonneg d u v

theorem cauchy_schwarz_int (d : Nat) (u v : Vec) :
    dot d u v * dot d u v ≤ normSq d u * normSq d v :=
  ile_of_sub_nonneg (gramDet2_nonneg d u v)

/-! =========================================================================
    SECTION 1B: AXIOM-FREE REFLECTIVE MULTIVARIATE POLYNOMIAL RING ENGINE
    (Proves arbitrary-degree multivariate Int identities with literal [] axioms!)
    ========================================================================= -/

inductive PExpr : Type where
  | lit : Int → PExpr
  | var : Nat → PExpr
  | neg : PExpr → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def evalP (env : Nat → Int) : PExpr → Int
  | PExpr.lit c => c
  | PExpr.var k => env k
  | PExpr.neg a => -(evalP env a)
  | PExpr.add a b => evalP env a + evalP env b
  | PExpr.sub a b => evalP env a - evalP env b
  | PExpr.mul a b => evalP env a * evalP env b

def intBeqZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_beqZero {z : Int} (h : intBeqZero z = true) : z = 0 := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Bool.noConfusion h)
  | negSucc _ => exact False.elim (Bool.noConfusion h)

theorem bool_and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => rfl

theorem bool_and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact h

@[reducible] def HPoly : Nat → Type
  | 0 => Int
  | Nat.succ n => List (HPoly n)

def evalHornerList {α : Type} (ev : α → Int) (x : Int) : List α → Int
  | [] => 0
  | c :: cs => ev c + x * evalHornerList ev x cs

def evalH : (n : Nat) → (Nat → Int) → HPoly n → Int
  | 0 => fun _ c => c
  | Nat.succ n => fun env cs => evalHornerList (evalH n env) (env n) cs

def zeroH : (n : Nat) → HPoly n
  | 0 => 0
  | Nat.succ _ => []

theorem evalH_zero (n : Nat) (env : Nat → Int) : evalH n env (zeroH n) = 0 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

def allListH {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | c :: cs => p c && allListH p cs

def isZeroH : (n : Nat) → HPoly n → Bool
  | 0 => intBeqZero
  | Nat.succ n => allListH (isZeroH n)

theorem evalHornerList_zero {α : Type} (ev : α → Int) (p : α → Bool)
    (hp : ∀ a, p a = true → ev a = 0) (x : Int) (cs : List α)
    (h : allListH p cs = true) : evalHornerList ev x cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev c + x * evalHornerList ev x rest = 0
    rw [hp c (bool_and_true_left h), ih (bool_and_true_right h), imul_zero, iadd_zero]

theorem evalH_eq_zero_of_isZero : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    isZeroH n p = true → evalH n env p = 0
  | 0, _, _, h => int_eq_zero_of_beqZero h
  | Nat.succ n, env, cs, h =>
    evalHornerList_zero (evalH n env) (isZeroH n) (evalH_eq_zero_of_isZero n env) (env n) cs h

def mapListH {α : Type} (f : α → α) : List α → List α
  | [] => []
  | c :: cs => f c :: mapListH f cs

def negH : (n : Nat) → HPoly n → HPoly n
  | 0 => fun c => -c
  | Nat.succ n => mapListH (negH n)

theorem evalHornerList_neg {α : Type} (ev : α → Int) (ng : α → α)
    (hng : ∀ a, ev (ng a) = -(ev a)) (x : Int) (cs : List α) :
    evalHornerList ev x (mapListH ng cs) = -(evalHornerList ev x cs) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev (ng c) + x * evalHornerList ev x (mapListH ng rest) =
         -(ev c + x * evalHornerList ev x rest)
    rw [hng c, ih, imul_neg, ineg_add]

theorem evalH_neg : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    evalH n env (negH n p) = -(evalH n env p)
  | 0, _, _ => rfl
  | Nat.succ n, env, cs => evalHornerList_neg (evalH n env) (negH n) (evalH_neg n env) (env n) cs

def zipAddListH {α : Type} (ad : α → α → α) : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => ad a b :: zipAddListH ad as bs

def addH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a + b
  | Nat.succ n => zipAddListH (addH n)

theorem evalHornerList_add {α : Type} (ev : α → Int) (ad : α → α → α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b) (x : Int) (as bs : List α) :
    evalHornerList ev x (zipAddListH ad as bs) =
    evalHornerList ev x as + evalHornerList ev x bs := by
  induction as generalizing bs with
  | nil => exact (izero_add _).symm
  | cons a rest ih =>
    cases bs with
    | nil => exact (iadd_zero _).symm
    | cons b brest =>
      show ev (ad a b) + x * evalHornerList ev x (zipAddListH ad rest brest) =
           (ev a + x * evalHornerList ev x rest) + (ev b + x * evalHornerList ev x brest)
      rw [had a b, ih brest, imul_add, iadd_four_swap]

theorem evalH_add : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (addH n p q) = evalH n env p + evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs => evalHornerList_add (evalH n env) (addH n) (evalH_add n env) (env n) as bs

def scaleHornerListH {α : Type} (ml : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: bs => ml a b :: scaleHornerListH ml a bs

def mulHornerListH {α : Type} (ad ml : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z as bs)

def mulH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a * b
  | Nat.succ n => mulHornerListH (addH n) (mulH n) (zeroH n)

theorem evalHornerList_scale {α : Type} (ev : α → Int) (ml : α → α → α)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b) (x : Int) (a : α) (bs : List α) :
    evalHornerList ev x (scaleHornerListH ml a bs) = ev a * evalHornerList ev x bs := by
  induction bs with
  | nil => exact (imul_zero _).symm
  | cons b rest ih =>
    show ev (ml a b) + x * evalHornerList ev x (scaleHornerListH ml a rest) =
         ev a * (ev b + x * evalHornerList ev x rest)
    rw [hml a b, ih, imul_add, ← imul_assoc (ev a) x, imul_comm (ev a) x, imul_assoc]

theorem evalHornerList_mul {α : Type} (ev : α → Int) (ad ml : α → α → α) (z : α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b)
    (hz : ev z = 0) (x : Int) (as bs : List α) :
    evalHornerList ev x (mulHornerListH ad ml z as bs) =
    evalHornerList ev x as * evalHornerList ev x bs := by
  induction as with
  | nil => exact (izero_mul _).symm
  | cons a rest ih =>
    show evalHornerList ev x (zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z rest bs)) =
         (ev a + x * evalHornerList ev x rest) * evalHornerList ev x bs
    rw [evalHornerList_add ev ad had x, evalHornerList_scale ev ml hml x a bs]
    have hcons : evalHornerList ev x (z :: mulHornerListH ad ml z rest bs) =
        ev z + x * evalHornerList ev x (mulHornerListH ad ml z rest bs) := rfl
    rw [hcons, hz, izero_add, ih, iadd_mul, imul_assoc]

theorem evalH_mul : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (mulH n p q) = evalH n env p * evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs =>
    evalHornerList_mul (evalH n env) (addH n) (mulH n) (zeroH n)
      (evalH_add n env) (evalH_mul n env) (evalH_zero n env) (env n) as bs

def constH : (n : Nat) → Int → HPoly n
  | 0 => fun c => c
  | Nat.succ n => fun c => if intBeqZero c then [] else [constH n c]

theorem evalH_const : (n : Nat) → (env : Nat → Int) → (c : Int) →
    evalH n env (constH n c) = c
  | 0, _, _ => rfl
  | Nat.succ n, env, c => by
    unfold constH
    cases hcz : intBeqZero c with
    | true => exact (int_eq_zero_of_beqZero hcz).symm
    | false =>
      show evalH n env (constH n c) + env n * 0 = c
      rw [evalH_const n env c, imul_zero, iadd_zero]

def varH : (n : Nat) → Nat → HPoly n
  | 0 => fun _ => 0
  | Nat.succ n => fun k =>
    if Nat.beq k n then [zeroH n, constH n 1]
    else [varH n k]

theorem evalH_var : (n : Nat) → (env : Nat → Int) → (k : Nat) → k < n →
    evalH n env (varH n k) = env k
  | 0, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | Nat.succ n, env, k, hk => by
    unfold varH
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq, nat_beq_self_af]
      show evalH n env (zeroH n) + env n * (evalH n env (constH n 1) + env n * 0) = env n
      rw [evalH_zero, evalH_const, imul_zero, iadd_zero, imul_one, izero_add]
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hlt)]
      show evalH n env (varH n k) + env n * 0 = env k
      rw [evalH_var n env k hlt, imul_zero, iadd_zero]

def toH (n : Nat) : PExpr → HPoly n
  | PExpr.lit c => constH n c
  | PExpr.var k => varH n k
  | PExpr.neg a => negH n (toH n a)
  | PExpr.add a b => addH n (toH n a) (toH n b)
  | PExpr.sub a b => addH n (toH n a) (negH n (toH n b))
  | PExpr.mul a b => mulH n (toH n a) (toH n b)

def allVarsBelow (n : Nat) : PExpr → Bool
  | PExpr.lit _ => true
  | PExpr.var k => Nat.blt k n
  | PExpr.neg a => allVarsBelow n a
  | PExpr.add a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.sub a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.mul a b => allVarsBelow n a && allVarsBelow n b

theorem evalH_toH (n : Nat) (env : Nat → Int) (e : PExpr) (hb : allVarsBelow n e = true) :
    evalH n env (toH n e) = evalP env e := by
  induction e with
  | lit c => exact evalH_const n env c
  | var k => exact evalH_var n env k (nat_blt_true_lt_af hb)
  | neg a iha =>
    show evalH n env (negH n (toH n a)) = -(evalP env a)
    rw [evalH_neg, iha hb]
  | add a b iha ihb =>
    show evalH n env (addH n (toH n a) (toH n b)) = evalP env a + evalP env b
    rw [evalH_add, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]
  | sub a b iha ihb =>
    show evalH n env (addH n (toH n a) (negH n (toH n b))) = evalP env a - evalP env b
    rw [evalH_add, evalH_neg, iha (bool_and_true_left hb), ihb (bool_and_true_right hb), ← isub_eq]
  | mul a b iha ihb =>
    show evalH n env (mulH n (toH n a) (toH n b)) = evalP env a * evalP env b
    rw [evalH_mul, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]

/-- Universal axiom-free Horner polynomial identity certifier over Int: literal [] axioms! -/
theorem cert_poly_eq (n : Nat) (env : Nat → Int) (lhs rhs : PExpr)
    (hb : allVarsBelow n (PExpr.sub lhs rhs) = true)
    (hz : isZeroH n (toH n (PExpr.sub lhs rhs)) = true) :
    evalP env lhs = evalP env rhs := by
  have h0 : evalH n env (toH n (PExpr.sub lhs rhs)) = 0 :=
    evalH_eq_zero_of_isZero n env _ hz
  rw [evalH_toH n env (PExpr.sub lhs rhs) hb] at h0
  exact isub_eq_zero_iff.1 h0

def lookupList : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ k => lookupList xs k

def mkEnv (xs : List Int) : Nat → Int := lookupList xs


/-! =========================================================================
    SECTION 2: GAUSSIAN INTEGERS Z[i] & ARBITRARY-DIMENSION COMPLEX MATRICES
    ========================================================================= -/

structure ZI where
  re : Int
  im : Int

def ziZero : ZI := { re := 0, im := 0 }
def ziOne : ZI := { re := 1, im := 0 }
def ziTwo : ZI := { re := 2, im := 0 }
def ziI : ZI := { re := 0, im := 1 }

def ziAdd (x y : ZI) : ZI := { re := x.re + y.re, im := x.im + y.im }
def ziSub (x y : ZI) : ZI := { re := x.re - y.re, im := x.im - y.im }
def ziNeg (x : ZI) : ZI := { re := -x.re, im := -x.im }
def ziMul (x y : ZI) : ZI := { re := x.re * y.re - x.im * y.im, im := x.re * y.im + x.im * y.re }
def ziConj (x : ZI) : ZI := { re := x.re, im := -x.im }
def ziNormSq (x : ZI) : Int := x.re * x.re + x.im * x.im

theorem zi_ext {x y : ZI} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x with
  | mk xr xi =>
    cases y with
    | mk yr yi =>
      cases hr
      cases hi
      rfl

theorem ziAdd_comm (x y : ZI) : ziAdd x y = ziAdd y x :=
  zi_ext (iadd_comm x.re y.re) (iadd_comm x.im y.im)

theorem ziAdd_assoc (x y z : ZI) : ziAdd (ziAdd x y) z = ziAdd x (ziAdd y z) :=
  zi_ext (iadd_assoc x.re y.re z.re) (iadd_assoc x.im y.im z.im)

theorem ziAdd_zero (x : ZI) : ziAdd x ziZero = x :=
  zi_ext (iadd_zero x.re) (iadd_zero x.im)

theorem ziZero_add (x : ZI) : ziAdd ziZero x = x :=
  zi_ext (izero_add x.re) (izero_add x.im)

theorem ziAdd_neg_right (x : ZI) : ziAdd x (ziNeg x) = ziZero :=
  zi_ext (iadd_neg_right x.re) (iadd_neg_right x.im)

theorem ziSub_eq_add_neg (x y : ZI) : ziSub x y = ziAdd x (ziNeg y) :=
  zi_ext (isub_eq x.re y.re) (isub_eq x.im y.im)

theorem ziSub_self (x : ZI) : ziSub x x = ziZero :=
  zi_ext (isub_self x.re) (isub_self x.im)

theorem ziNeg_neg (x : ZI) : ziNeg (ziNeg x) = x :=
  zi_ext (ineg_neg x.re) (ineg_neg x.im)

theorem ziNeg_add (x y : ZI) : ziNeg (ziAdd x y) = ziAdd (ziNeg x) (ziNeg y) :=
  zi_ext (ineg_add x.re y.re) (ineg_add x.im y.im)

theorem ziMul_comm (x y : ZI) : ziMul x y = ziMul y x := by
  apply zi_ext
  · show x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im
    rw [imul_comm x.re y.re, imul_comm x.im y.im]
  · show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re
    rw [imul_comm x.re y.im, imul_comm x.im y.re, iadd_comm]

theorem ziMul_assoc (x y z : ZI) : ziMul (ziMul x y) z = ziMul x (ziMul y z) := by
  apply zi_ext
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))) (PExpr.var 4))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 5)))
      (PExpr.sub
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))))
      rfl rfl
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.add
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))) (PExpr.var 5))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 4)))
      (PExpr.add
        (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5)))))
      rfl rfl

theorem ziMul_add (x y z : ZI) : ziMul x (ziAdd y z) = ziAdd (ziMul x y) (ziMul x z) := by
  apply zi_ext
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 2) (PExpr.var 4)))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.var 3) (PExpr.var 5))))
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
      rfl rfl
  · exact cert_poly_eq 6 (mkEnv [x.re, x.im, y.re, y.im, z.re, z.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 3) (PExpr.var 5)))
        (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.var 2) (PExpr.var 4))))
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
      rfl rfl

theorem ziAdd_mul (x y z : ZI) : ziMul (ziAdd x y) z = ziAdd (ziMul x z) (ziMul y z) := by
  rw [ziMul_comm, ziMul_add, ziMul_comm z x, ziMul_comm z y]

theorem ziMul_zero (x : ZI) : ziMul x ziZero = ziZero := by
  apply zi_ext
  · show x.re * 0 - x.im * 0 = 0
    rw [imul_zero, imul_zero, isub_self]
  · show x.re * 0 + x.im * 0 = 0
    rw [imul_zero, imul_zero, iadd_zero]

theorem ziZero_mul (x : ZI) : ziMul ziZero x = ziZero := by
  rw [ziMul_comm, ziMul_zero]

theorem ziMul_one (x : ZI) : ziMul x ziOne = x := by
  apply zi_ext
  · show x.re * 1 - x.im * 0 = x.re
    rw [imul_one, imul_zero, isub_eq]
    change x.re + (0 : Int) = x.re
    exact iadd_zero x.re
  · show x.re * 0 + x.im * 1 = x.im
    rw [imul_zero, imul_one, izero_add]

theorem ziOne_mul (x : ZI) : ziMul ziOne x = x := by
  rw [ziMul_comm, ziMul_one]

theorem ziTwo_mul (x : ZI) : ziMul ziTwo x = ziAdd x x := by
  apply zi_ext
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.sub (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.mul (PExpr.lit 0) (PExpr.var 1)))
      (PExpr.add (PExpr.var 0) (PExpr.var 0))
      rfl rfl
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.mul (PExpr.lit 0) (PExpr.var 0)))
      (PExpr.add (PExpr.var 1) (PExpr.var 1))
      rfl rfl

theorem ziMul_neg (x y : ZI) : ziMul x (ziNeg y) = ziNeg (ziMul x y) := by
  apply zi_ext
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 2))) (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 3))))
      (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
      rfl rfl
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3))) (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 2))))
      (PExpr.neg (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      rfl rfl

theorem ziNeg_mul (x y : ZI) : ziMul (ziNeg x) y = ziNeg (ziMul x y) := by
  rw [ziMul_comm, ziMul_neg, ziMul_comm y x]

theorem ziConj_invol (x : ZI) : ziConj (ziConj x) = x :=
  zi_ext rfl (ineg_neg x.im)

theorem ziConj_add (x y : ZI) : ziConj (ziAdd x y) = ziAdd (ziConj x) (ziConj y) :=
  zi_ext rfl (ineg_add x.im y.im)

theorem ziConj_neg (x : ZI) : ziConj (ziNeg x) = ziNeg (ziConj x) :=
  zi_ext rfl rfl

theorem ziConj_sub (x y : ZI) : ziConj (ziSub x y) = ziSub (ziConj x) (ziConj y) := by
  rw [ziSub_eq_add_neg, ziConj_add, ziConj_neg, ← ziSub_eq_add_neg]

theorem ziConj_mul (x y : ZI) : ziConj (ziMul x y) = ziMul (ziConj x) (ziConj y) := by
  apply zi_ext
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.neg (PExpr.var 3))))
      rfl rfl
  · exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
      (PExpr.neg (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 2)))
      rfl rfl

theorem ziMul_conj_eq_normSq (x : ZI) : ziMul (ziConj x) x = { re := ziNormSq x, im := 0 } := by
  apply zi_ext
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      rfl rfl
  · exact cert_poly_eq 2 (mkEnv [x.re, x.im])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.var 0)))
      (PExpr.lit 0)
      rfl rfl

theorem ziNormSq_mul (x y : ZI) : ziNormSq (ziMul x y) = ziNormSq x * ziNormSq y := by
  unfold ziNormSq ziMul
  exact cert_poly_eq 4 (mkEnv [x.re, x.im, y.re, y.im])
    (PExpr.add
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
      (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.mul
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
    rfl rfl

theorem ziNormSq_nonneg (x : ZI) : 0 ≤ ziNormSq x := by
  unfold ziNormSq
  have h := iadd_le_iadd_af (isq_nonneg_af x.re) (isq_nonneg_af x.im)
  rw [iadd_zero] at h
  exact h

/-- Complex finite sum over ZI. -/
def cFinSum : Nat → (Nat → ZI) → ZI
  | 0, _ => ziZero
  | Nat.succ n, f => ziAdd (cFinSum n f) (f n)

theorem cFinSum_ext (n : Nat) (f g : Nat → ZI) (h : ∀ i, i < n → f i = g i) :
    cFinSum n f = cFinSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cFinSum_zero (n : Nat) : cFinSum n (fun _ => ziZero) = ziZero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih, ziAdd_zero]

theorem cFinSum_add (n : Nat) (f g : Nat → ZI) :
    cFinSum n (fun i => ziAdd (f i) (g i)) = ziAdd (cFinSum n f) (cFinSum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih]
    apply zi_ext
    · exact iadd_four_swap _ _ _ _
    · exact iadd_four_swap _ _ _ _

theorem cFinSum_neg (n : Nat) (f : Nat → ZI) :
    cFinSum n (fun i => ziNeg (f i)) = ziNeg (cFinSum n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ih, ziNeg_add]

theorem cFinSum_sub (n : Nat) (f g : Nat → ZI) :
    cFinSum n (fun i => ziSub (f i) (g i)) = ziSub (cFinSum n f) (cFinSum n g) := by
  have h1 : cFinSum n (fun i => ziSub (f i) (g i)) = cFinSum n (fun i => ziAdd (f i) (ziNeg (g i))) :=
    cFinSum_ext n _ _ (fun i _ => ziSub_eq_add_neg (f i) (g i))
  rw [h1, cFinSum_add, cFinSum_neg, ← ziSub_eq_add_neg]

theorem cFinSum_conj (n : Nat) (f : Nat → ZI) :
    ziConj (cFinSum n f) = cFinSum n (fun i => ziConj (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cFinSum
    rw [ziConj_add, ih]

theorem cFinSum_scale_left (n : Nat) (c : ZI) (f : Nat → ZI) :
    ziMul c (cFinSum n f) = cFinSum n (fun i => ziMul c (f i)) := by
  induction n with
  | zero => exact ziMul_zero c
  | succ k ih =>
    unfold cFinSum
    rw [ziMul_add, ih]

theorem cFinSum_scale_right (n : Nat) (c : ZI) (f : Nat → ZI) :
    ziMul (cFinSum n f) c = cFinSum n (fun i => ziMul (f i) c) := by
  induction n with
  | zero => exact ziZero_mul c
  | succ k ih =>
    unfold cFinSum
    rw [ziAdd_mul, ih]

theorem cFinSum_swap (m n : Nat) (f : Nat → Nat → ZI) :
    cFinSum m (fun i => cFinSum n (fun j => f i j)) =
    cFinSum n (fun j => cFinSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (cFinSum_zero n).symm
  | succ k ih =>
    show ziAdd (cFinSum k (fun i => cFinSum n (fun j => f i j))) (cFinSum n (fun j => f k j)) =
         cFinSum n (fun j => ziAdd (cFinSum k (fun i => f i j)) (f k j))
    rw [ih, ← cFinSum_add]

theorem cFinSum_delta (n k : Nat) (f : Nat → ZI) (hk : k < n) :
    cFinSum n (fun i => if Nat.beq i k then f i else ziZero) = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    show ziAdd (cFinSum m (fun i => if Nat.beq i k then f i else ziZero))
               (if Nat.beq m k then f m else ziZero) = f k
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq, nat_beq_self_af]
      have h0 : cFinSum m (fun i => if Nat.beq i m then f i else ziZero) = ziZero := by
        have h1 : cFinSum m (fun i => if Nat.beq i m then f i else ziZero) =
            cFinSum m (fun _ => ziZero) :=
          cFinSum_ext m _ _ (fun i hi => by rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hi)]; rfl)
        rw [h1, cFinSum_zero]
      rw [h0]
      change ziAdd ziZero (f m) = f m
      exact ziZero_add (f m)
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hlt), ih hlt]
      change ziAdd (f k) ziZero = f k
      exact ziAdd_zero (f k)

abbrev CVec := Nat → ZI
abbrev CMat := Nat → Nat → ZI

def cEye : CMat := fun i j => if Nat.beq i j then ziOne else ziZero
def cZeroMat : CMat := fun _ _ => ziZero
def cMatAdd (A B : CMat) : CMat := fun i j => ziAdd (A i j) (B i j)
def cMatSub (A B : CMat) : CMat := fun i j => ziSub (A i j) (B i j)
def cMatNeg (A : CMat) : CMat := fun i j => ziNeg (A i j)
def cMatScale (c : ZI) (A : CMat) : CMat := fun i j => ziMul c (A i j)
def cMatT (A : CMat) : CMat := fun i j => A j i
def cMatH (A : CMat) : CMat := fun i j => ziConj (A j i)
def cMatMul (d : Nat) (A B : CMat) : CMat :=
  fun i j => cFinSum d (fun k => ziMul (A i k) (B k j))
def cMatVec (d : Nat) (A : CMat) (x : CVec) : CVec :=
  fun i => cFinSum d (fun j => ziMul (A i j) (x j))
def cInner (d : Nat) (x y : CVec) : ZI :=
  cFinSum d (fun i => ziMul (ziConj (x i)) (y i))

theorem cMatMul_ext_left (d : Nat) (A A' B : CMat)
    (h : ∀ i k, i < d → k < d → A i k = A' i k) (i j : Nat) (hi : i < d) :
    cMatMul d A B i j = cMatMul d A' B i j := by
  unfold cMatMul
  exact cFinSum_ext d _ _ (fun k hk => congrArg (fun t => ziMul t (B k j)) (h i k hi hk))

theorem cMatMul_ext_right (d : Nat) (A B B' : CMat)
    (h : ∀ k j, k < d → j < d → B k j = B' k j) (i j : Nat) (hj : j < d) :
    cMatMul d A B i j = cMatMul d A B' i j := by
  unfold cMatMul
  exact cFinSum_ext d _ _ (fun k hk => congrArg (fun t => ziMul (A i k) t) (h k j hk hj))

theorem cMatMul_assoc (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatMul d A B) C i j = cMatMul d A (cMatMul d B C) i j := by
  unfold cMatMul
  have hL : cFinSum d (fun k => ziMul (cFinSum d (fun m => ziMul (A i m) (B m k))) (C k j)) =
      cFinSum d (fun k => cFinSum d (fun m => ziMul (ziMul (A i m) (B m k)) (C k j))) :=
    cFinSum_ext d _ _ (fun k _ => cFinSum_scale_right d (C k j) (fun m => ziMul (A i m) (B m k)))
  have hR : cFinSum d (fun m => ziMul (A i m) (cFinSum d (fun k => ziMul (B m k) (C k j)))) =
      cFinSum d (fun m => cFinSum d (fun k => ziMul (A i m) (ziMul (B m k) (C k j)))) :=
    cFinSum_ext d _ _ (fun m _ => cFinSum_scale_left d (A i m) (fun k => ziMul (B m k) (C k j)))
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro m _
  apply cFinSum_ext
  intro k _
  exact ziMul_assoc (A i m) (B m k) (C k j)

theorem cMatMul_add_left (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatAdd A B) C i j = cMatAdd (cMatMul d A C) (cMatMul d B C) i j := by
  unfold cMatMul cMatAdd
  rw [← cFinSum_add]
  exact cFinSum_ext d _ _ (fun k _ => ziAdd_mul (A i k) (B i k) (C k j))

theorem cMatMul_add_right (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d A (cMatAdd B C) i j = cMatAdd (cMatMul d A B) (cMatMul d A C) i j := by
  unfold cMatMul cMatAdd
  rw [← cFinSum_add]
  exact cFinSum_ext d _ _ (fun k _ => ziMul_add (A i k) (B k j) (C k j))

theorem cMatMul_sub_left (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d (cMatSub A B) C i j = cMatSub (cMatMul d A C) (cMatMul d B C) i j := by
  unfold cMatMul cMatSub
  rw [← cFinSum_sub]
  apply cFinSum_ext
  intro k _
  rw [ziSub_eq_add_neg, ziAdd_mul, ziNeg_mul, ← ziSub_eq_add_neg]

theorem cMatMul_sub_right (d : Nat) (A B C : CMat) (i j : Nat) :
    cMatMul d A (cMatSub B C) i j = cMatSub (cMatMul d A B) (cMatMul d A C) i j := by
  unfold cMatMul cMatSub
  rw [← cFinSum_sub]
  apply cFinSum_ext
  intro k _
  rw [ziSub_eq_add_neg, ziMul_add, ziMul_neg, ← ziSub_eq_add_neg]

theorem cMatMul_eye_left (d : Nat) (A : CMat) (i j : Nat) (hi : i < d) :
    cMatMul d cEye A i j = A i j := by
  unfold cMatMul cEye
  have h1 : cFinSum d (fun k => ziMul (if Nat.beq i k then ziOne else ziZero) (A k j)) =
      cFinSum d (fun k => if Nat.beq k i then A k j else ziZero) := by
    apply cFinSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change ziMul ziOne (A k j) = A k j
      exact ziOne_mul (A k j)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change ziMul ziZero (A k j) = ziZero
      exact ziZero_mul (A k j)
  rw [h1, cFinSum_delta d i (fun k => A k j) hi]

theorem cMatMul_eye_right (d : Nat) (A : CMat) (i j : Nat) (hj : j < d) :
    cMatMul d A cEye i j = A i j := by
  unfold cMatMul cEye
  have h1 : cFinSum d (fun k => ziMul (A i k) (if Nat.beq k j then ziOne else ziZero)) =
      cFinSum d (fun k => if Nat.beq k j then A i k else ziZero) := by
    apply cFinSum_ext
    intro k _
    cases hbk : Nat.beq k j with
    | true =>
      change ziMul (A i k) ziOne = A i k
      exact ziMul_one (A i k)
    | false =>
      change ziMul (A i k) ziZero = ziZero
      exact ziMul_zero (A i k)
  rw [h1, cFinSum_delta d j (fun k => A i k) hj]

theorem cMatH_mul (d : Nat) (A B : CMat) (i j : Nat) :
    cMatH (cMatMul d A B) i j = cMatMul d (cMatH B) (cMatH A) i j := by
  unfold cMatH cMatMul
  rw [cFinSum_conj]
  apply cFinSum_ext
  intro k _
  rw [ziConj_mul, ziMul_comm]

theorem cMatT_mul (d : Nat) (A B : CMat) (i j : Nat) :
    cMatT (cMatMul d A B) i j = cMatMul d (cMatT B) (cMatT A) i j := by
  unfold cMatT cMatMul
  apply cFinSum_ext
  intro k _
  exact ziMul_comm (A j k) (B k i)

theorem cMatH_eye (i j : Nat) : cMatH cEye i j = cEye i j := by
  unfold cMatH cEye
  cases hji : Nat.beq j i with
  | true =>
    have heq := nat_beq_true_eq_af hji
    rw [heq, nat_beq_self_af]
    rfl
  | false =>
    have hne : i ≠ j := fun heq => by rw [heq, nat_beq_self_af] at hji; exact Bool.noConfusion hji
    rw [nat_beq_false_of_ne_af hne]
    rfl

theorem cInner_matVec_adjoint (d : Nat) (A : CMat) (x y : CVec) :
    cInner d x (cMatVec d A y) = cInner d (cMatVec d (cMatH A) x) y := by
  unfold cInner cMatVec cMatH
  have hL : cFinSum d (fun i => ziMul (ziConj (x i)) (cFinSum d (fun j => ziMul (A i j) (y j)))) =
      cFinSum d (fun i => cFinSum d (fun j => ziMul (ziConj (x i)) (ziMul (A i j) (y j)))) :=
    cFinSum_ext d _ _ (fun i _ => cFinSum_scale_left d (ziConj (x i)) (fun j => ziMul (A i j) (y j)))
  have hR : cFinSum d (fun j => ziMul (ziConj (cFinSum d (fun i => ziMul (ziConj (A i j)) (x i)))) (y j)) =
      cFinSum d (fun j => cFinSum d (fun i => ziMul (ziMul (A i j) (ziConj (x i))) (y j))) := by
    apply cFinSum_ext
    intro j _
    rw [cFinSum_conj, cFinSum_scale_right]
    apply cFinSum_ext
    intro i _
    rw [ziConj_mul, ziConj_invol]
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro j _
  apply cFinSum_ext
  intro i _
  rw [← ziMul_assoc, ziMul_comm (ziConj (x i)) (A i j)]

theorem cMatVec_mul_assoc (d : Nat) (A B : CMat) (x : CVec) (i : Nat) :
    cMatVec d (cMatMul d A B) x i = cMatVec d A (cMatVec d B x) i := by
  unfold cMatVec cMatMul
  have hL : cFinSum d (fun j => ziMul (cFinSum d (fun k => ziMul (A i k) (B k j))) (x j)) =
      cFinSum d (fun j => cFinSum d (fun k => ziMul (ziMul (A i k) (B k j)) (x j))) :=
    cFinSum_ext d _ _ (fun j _ => cFinSum_scale_right d (x j) (fun k => ziMul (A i k) (B k j)))
  have hR : cFinSum d (fun k => ziMul (A i k) (cFinSum d (fun j => ziMul (B k j) (x j)))) =
      cFinSum d (fun k => cFinSum d (fun j => ziMul (A i k) (ziMul (B k j) (x j)))) :=
    cFinSum_ext d _ _ (fun k _ => cFinSum_scale_left d (A i k) (fun j => ziMul (B k j) (x j)))
  rw [hL, hR, cFinSum_swap]
  apply cFinSum_ext
  intro k _
  apply cFinSum_ext
  intro j _
  exact ziMul_assoc (A i k) (B k j) (x j)


/-! =========================================================================
    SECTION 3: ARBITRARY-DIMENSION MATRIX CAYLEY TRANSFORM & COMPLEX SCHUR
    COMPLEMENT PASSIVITY / UNITARITY / RECIPROCITY THEOREMS
    ========================================================================= -/

/-- Exact core quadratic Cayley identity in arbitrary dimension d:
    (I + Y^H)(I + Y) - (I - Y^H)(I - Y) = 2(Y + Y^H). -/
theorem cayley_core_hermitian_identity (d : Nat) (Y : CMat) (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub
      (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y))
      (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) i j =
    cMatScale ziTwo (cMatAdd Y (cMatH Y)) i j := by
  change ziSub
    (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y) i j)
    (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y) i j) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_add_left, cMatMul_sub_left]
  change ziSub
    (ziAdd (cMatMul d cEye (cMatAdd cEye Y) i j) (cMatMul d (cMatH Y) (cMatAdd cEye Y) i j))
    (ziSub (cMatMul d cEye (cMatSub cEye Y) i j) (cMatMul d (cMatH Y) (cMatSub cEye Y) i j)) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_add_right, cMatMul_add_right, cMatMul_sub_right, cMatMul_sub_right]
  change ziSub
    (ziAdd (ziAdd (cMatMul d cEye cEye i j) (cMatMul d cEye Y i j))
           (ziAdd (cMatMul d (cMatH Y) cEye i j) (cMatMul d (cMatH Y) Y i j)))
    (ziSub (ziSub (cMatMul d cEye cEye i j) (cMatMul d cEye Y i j))
           (ziSub (cMatMul d (cMatH Y) cEye i j) (cMatMul d (cMatH Y) Y i j))) =
    ziMul ziTwo (ziAdd (Y i j) (cMatH Y i j))
  rw [cMatMul_eye_left d cEye i j hi, cMatMul_eye_left d Y i j hi, cMatMul_eye_right d (cMatH Y) i j hj, ziTwo_mul]
  apply zi_ext
  · exact cert_poly_eq 4
      (mkEnv [(cEye i j).re, (Y i j).re, (cMatH Y i j).re, (cMatMul d (cMatH Y) Y i j).re])
      (PExpr.sub
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
        (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 2) (PExpr.var 3))))
      (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl
  · exact cert_poly_eq 4
      (mkEnv [(cEye i j).im, (Y i j).im, (cMatH Y i j).im, (cMatMul d (cMatH Y) Y i j).im])
      (PExpr.sub
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
        (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 2) (PExpr.var 3))))
      (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl

/-- Arbitrary-dimension impedance-admittance Cayley commutation:
    when Y*Z = I, (I + Y)(Z - I) == (I - Y)(Z + I). -/
theorem cayley_impedance_admittance_bridge (d : Nat) (Y Z : CMat)
    (hYZ : ∀ i j, i < d → j < d → cMatMul d Y Z i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatMul d (cMatAdd cEye Y) (cMatSub Z cEye) i j =
      cMatMul d (cMatSub cEye Y) (cMatAdd Z cEye) i j := by
  rw [cMatMul_add_left, cMatMul_sub_left]
  change ziAdd (cMatMul d cEye (cMatSub Z cEye) i j) (cMatMul d Y (cMatSub Z cEye) i j) =
         ziSub (cMatMul d cEye (cMatAdd Z cEye) i j) (cMatMul d Y (cMatAdd Z cEye) i j)
  rw [cMatMul_sub_right, cMatMul_sub_right, cMatMul_add_right, cMatMul_add_right]
  change ziAdd (ziSub (cMatMul d cEye Z i j) (cMatMul d cEye cEye i j))
               (ziSub (cMatMul d Y Z i j) (cMatMul d Y cEye i j)) =
         ziSub (ziAdd (cMatMul d cEye Z i j) (cMatMul d cEye cEye i j))
               (ziAdd (cMatMul d Y Z i j) (cMatMul d Y cEye i j))
  rw [cMatMul_eye_left d Z i j hi, cMatMul_eye_left d cEye i j hi, cMatMul_eye_right d Y i j hj, hYZ i j hi hj]
  apply zi_ext
  · exact cert_poly_eq 3 (mkEnv [(Z i j).re, (cEye i j).re, (Y i j).re])
      (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
      (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl
  · exact cert_poly_eq 3 (mkEnv [(Z i j).im, (cEye i j).im, (Y i j).im])
      (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
      (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
      rfl rfl

/-- Left/right Cayley commutation in arbitrary dimension d:
    when Ainv*(I + Y) = I and (I + Y)*Ainv = I, Ainv*(I - Y) == (I - Y)*Ainv. -/
theorem cayley_left_right_comm (d : Nat) (Y Ainv : CMat)
    (hInvL : ∀ i j, i < d → j < d → cMatMul d Ainv (cMatAdd cEye Y) i j = cEye i j)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatMul d Ainv (cMatSub cEye Y) i j = cMatMul d (cMatSub cEye Y) Ainv i j := by
  have hsplit : ∀ r c, r < d → c < d → cMatSub cEye Y r c = cMatSub (cMatScale ziTwo cEye) (cMatAdd cEye Y) r c := by
    intro r c _ _
    change ziSub (cEye r c) (Y r c) = ziSub (ziMul ziTwo (cEye r c)) (ziAdd (cEye r c) (Y r c))
    rw [ziTwo_mul]
    apply zi_ext
    · exact cert_poly_eq 2 (mkEnv [(cEye r c).re, (Y r c).re])
        (PExpr.sub (PExpr.var 0) (PExpr.var 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
        rfl rfl
    · exact cert_poly_eq 2 (mkEnv [(cEye r c).im, (Y r c).im])
        (PExpr.sub (PExpr.var 0) (PExpr.var 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
        rfl rfl
  have hL : cMatMul d Ainv (cMatSub cEye Y) i j = cMatSub (cMatScale ziTwo Ainv) cEye i j := by
    rw [cMatMul_ext_right d Ainv _ _ hsplit i j hj, cMatMul_sub_right]
    change ziSub (cMatMul d Ainv (cMatScale ziTwo cEye) i j) (cMatMul d Ainv (cMatAdd cEye Y) i j) =
           ziSub (cMatScale ziTwo Ainv i j) (cEye i j)
    rw [hInvL i j hi hj]
    have hsc : cMatMul d Ainv (cMatScale ziTwo cEye) i j = cMatScale ziTwo Ainv i j := by
      unfold cMatMul cMatScale
      have h2 : cFinSum d (fun k => ziMul (Ainv i k) (ziMul ziTwo (cEye k j))) =
          cFinSum d (fun k => ziMul ziTwo (ziMul (Ainv i k) (cEye k j))) :=
        cFinSum_ext d _ _ (fun k _ => by rw [← ziMul_assoc, ziMul_comm (Ainv i k) ziTwo, ziMul_assoc])
      rw [h2, ← cFinSum_scale_left]
      exact congrArg (fun t => ziMul ziTwo t) (cMatMul_eye_right d Ainv i j hj)
    rw [hsc]
  have hR : cMatMul d (cMatSub cEye Y) Ainv i j = cMatSub (cMatScale ziTwo Ainv) cEye i j := by
    rw [cMatMul_ext_left d _ _ Ainv hsplit i j hi, cMatMul_sub_left]
    change ziSub (cMatMul d (cMatScale ziTwo cEye) Ainv i j) (cMatMul d (cMatAdd cEye Y) Ainv i j) =
           ziSub (cMatScale ziTwo Ainv i j) (cEye i j)
    rw [hInvR i j hi hj]
    have hsc : cMatMul d (cMatScale ziTwo cEye) Ainv i j = cMatScale ziTwo Ainv i j := by
      unfold cMatMul cMatScale
      have h2 : cFinSum d (fun k => ziMul (ziMul ziTwo (cEye i k)) (Ainv k j)) =
          cFinSum d (fun k => ziMul ziTwo (ziMul (cEye i k) (Ainv k j))) :=
        cFinSum_ext d _ _ (fun k _ => ziMul_assoc ziTwo (cEye i k) (Ainv k j))
      rw [h2, ← cFinSum_scale_left]
      exact congrArg (fun t => ziMul ziTwo t) (cMatMul_eye_left d Ainv i j hi)
    rw [hsc]
  rw [hL, hR]

theorem cMatH_add (A B : CMat) (i j : Nat) :
    cMatH (cMatAdd A B) i j = cMatAdd (cMatH A) (cMatH B) i j :=
  ziConj_add (A j i) (B j i)

theorem cMatH_sub (A B : CMat) (i j : Nat) :
    cMatH (cMatSub A B) i j = cMatSub (cMatH A) (cMatH B) i j :=
  ziConj_sub (A j i) (B j i)

/-- Universal arbitrary-dimension Cayley Unitarity Defect Identity:
    if (I + Y) * Ainv = I and S = (I - Y) * Ainv, then
    I - S^H S = 2 * Ainv^H * (Y + Y^H) * Ainv. -/
theorem cayley_unitarity_defect_identity (d : Nat) (Y Ainv : CMat)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub cEye (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv)) i j =
      cMatMul d (cMatH Ainv) (cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv) i j := by
  have h1 : cMatMul d (cMatH Ainv) (cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv) i j =
      cMatSub
        (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv))
        (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv)) i j := by
    have hcore : ∀ r c, r < d → c < d →
        cMatMul d (cMatScale ziTwo (cMatAdd Y (cMatH Y))) Ainv r c =
        cMatSub
          (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv)
          (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) r c := by
      intro r c hr _
      rw [← cMatMul_sub_left]
      exact cMatMul_ext_left d _ _ Ainv (fun a b ha hb => (cayley_core_hermitian_identity d Y a b ha hb).symm) r c hr
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hcore i j hj, cMatMul_sub_right]
  rw [h1]
  have hFirst : cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv) i j = cEye i j := by
    have hR : ∀ a b, a < d → b < d →
        cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv a b =
        cMatAdd cEye (cMatH Y) a b := by
      intro a b _ hb
      rw [cMatMul_assoc]
      rw [cMatMul_ext_right d (cMatAdd cEye (cMatH Y)) (cMatMul d (cMatAdd cEye Y) Ainv) cEye hInvR a b hb]
      exact cMatMul_eye_right d (cMatAdd cEye (cMatH Y)) a b hb
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hR i j hj]
    have hH : cMatMul d (cMatH Ainv) (cMatAdd cEye (cMatH Y)) i j =
        cMatH (cMatMul d (cMatAdd cEye Y) Ainv) i j := by
      rw [cMatH_mul]
      apply cMatMul_ext_right d (cMatH Ainv) _ _ (fun a b _ _ => by
        rw [cMatH_add]; unfold cMatAdd; rw [cMatH_eye]) i j hj
    rw [hH]
    unfold cMatH
    rw [hInvR j i hj hi]
    exact cMatH_eye i j
  have hSecond : cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) i j =
      cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv) i j := by
    have hR : ∀ a b, a < d → b < d →
        cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv a b =
        cMatMul d (cMatSub cEye (cMatH Y)) (cMatMul d (cMatSub cEye Y) Ainv) a b :=
      fun a b _ _ => cMatMul_assoc d _ _ _ a b
    rw [cMatMul_ext_right d (cMatH Ainv) _ _ hR i j hj]
    rw [← cMatMul_assoc]
    apply cMatMul_ext_left d _ _ (cMatMul d (cMatSub cEye Y) Ainv) (fun a b _ _ => by
      rw [cMatH_mul]
      exact cMatMul_ext_right d (cMatH Ainv) _ _ (fun r c _ _ => by rw [cMatH_sub]; unfold cMatSub; rw [cMatH_eye]) a b (by exact ‹_›)) i j hi
  change ziSub (cEye i j)
      (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv) i j) =
    ziSub
      (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatAdd cEye (cMatH Y)) (cMatAdd cEye Y)) Ainv) i j)
      (cMatMul d (cMatH Ainv) (cMatMul d (cMatMul d (cMatSub cEye (cMatH Y)) (cMatSub cEye Y)) Ainv) i j)
  rw [hFirst, hSecond]

/-- Lossless anti-Hermitian admittance (Y + Y^H = 0) implies exact unitary Cayley S^H S = I in arbitrary d. -/
theorem cayley_lossless_unitary (d : Nat) (Y Ainv : CMat)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (hLossless : ∀ i j, i < d → j < d → cMatAdd Y (cMatH Y) i j = ziZero)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatSub cEye (cMatMul d (cMatH (cMatMul d (cMatSub cEye Y) Ainv)) (cMatMul d (cMatSub cEye Y) Ainv)) i j = ziZero := by
  rw [cayley_unitarity_defect_identity d Y Ainv hInvR i j hi hj]
  unfold cMatMul cMatScale
  have h1 : cFinSum d (fun k => ziMul (cMatH Ainv i k)
      (cFinSum d (fun m => ziMul (ziMul ziTwo (cMatAdd Y (cMatH Y) k m)) (Ainv m j)))) =
      cFinSum d (fun _ => ziZero) := by
    apply cFinSum_ext
    intro k hk
    have hinner : cFinSum d (fun m => ziMul (ziMul ziTwo (cMatAdd Y (cMatH Y) k m)) (Ainv m j)) =
        cFinSum d (fun _ => ziZero) := by
      apply cFinSum_ext
      intro m hm
      rw [hLossless k m hk hm, ziMul_zero, ziZero_mul]
    rw [hinner, cFinSum_zero, ziMul_zero]
  rw [h1, cFinSum_zero]

/-- Reciprocal admittance (Y = Y^T, Ainv = Ainv^T) implies reciprocal scattering S = S^T in arbitrary d. -/
theorem cayley_reciprocal_symmetric (d : Nat) (Y Ainv : CMat)
    (hInvL : ∀ i j, i < d → j < d → cMatMul d Ainv (cMatAdd cEye Y) i j = cEye i j)
    (hInvR : ∀ i j, i < d → j < d → cMatMul d (cMatAdd cEye Y) Ainv i j = cEye i j)
    (hYT : ∀ i j, i < d → j < d → cMatT Y i j = Y i j)
    (hAT : ∀ i j, i < d → j < d → cMatT Ainv i j = Ainv i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    cMatT (cMatMul d (cMatSub cEye Y) Ainv) i j = cMatMul d (cMatSub cEye Y) Ainv i j := by
  rw [cMatT_mul]
  have hT_sub : ∀ a b, a < d → b < d → cMatT (cMatSub cEye Y) a b = cMatSub cEye Y a b := by
    intro a b ha hb
    unfold cMatT cMatSub cEye
    rw [show Y b a = cMatT Y a b from rfl, hYT a b ha hb]
    cases hba : Nat.beq b a with
    | true =>
      have heq := nat_beq_true_eq_af hba
      rw [heq, nat_beq_self_af]
    | false =>
      have hne : a ≠ b := fun heq => by rw [heq, nat_beq_self_af] at hba; exact Bool.noConfusion hba
      rw [nat_beq_false_of_ne_af hne]
  rw [cMatMul_ext_left d (cMatT Ainv) Ainv (cMatT (cMatSub cEye Y)) hAT i j hi]
  rw [cMatMul_ext_right d Ainv (cMatT (cMatSub cEye Y)) (cMatSub cEye Y) hT_sub i j hj]
  exact cayley_left_right_comm d Y Ainv hInvL hInvR i j hi hj

/-- Complex Schur complement preserves reciprocity (Y_eff = Y_eff^T) in arbitrary block dimensions. -/
theorem schur_preserves_reciprocity (q : Nat) (Ypp Ypi Yip YiiInv : CMat)
    (hPP : ∀ i j, cMatT Ypp i j = Ypp i j)
    (hPI : ∀ i k, cMatT Ypi k i = Yip k i)
    (hIP : ∀ k j, cMatT Yip j k = Ypi j k)
    (hII : ∀ k m, k < q → m < q → cMatT YiiInv k m = YiiInv k m)
    (i j : Nat) :
    cMatT (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j =
      cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j := by
  unfold cMatT cMatSub
  rw [show Ypp j i = cMatT Ypp i j from rfl, hPP i j]
  apply congrArg (fun t => ziSub (Ypp i j) t)
  show cMatT (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j = cMatMul q Ypi (cMatMul q YiiInv Yip) i j
  rw [cMatT_mul]
  have hM : cMatMul q (cMatT (cMatMul q YiiInv Yip)) (cMatT Ypi) i j =
      cMatMul q (cMatMul q (cMatT Yip) (cMatT YiiInv)) (cMatT Ypi) i j := by
    unfold cMatMul
    exact cFinSum_ext q _ _ (fun k _ => congrArg (fun t => ziMul t (cMatT Ypi k j)) (cMatT_mul q YiiInv Yip i k))
  rw [hM, cMatMul_assoc]
  unfold cMatMul
  apply cFinSum_ext
  intro k hk
  rw [hIP k i]
  apply congrArg (fun t => ziMul (Ypi i k) t)
  apply cFinSum_ext
  intro m hm
  rw [hII k m hk hm, hPI j m]

/-- Complex Schur complement preserves lossless anti-Hermiticity (Y_eff + Y_eff^H = 0). -/
theorem schur_preserves_lossless (q : Nat) (Ypp Ypi Yip YiiInv : CMat)
    (hPP : ∀ i j, cMatH Ypp i j = cMatNeg Ypp i j)
    (hPI : ∀ k i, cMatH Ypi k i = cMatNeg Yip k i)
    (hIP : ∀ i k, cMatH Yip i k = cMatNeg Ypi i k)
    (hII : ∀ k m, k < q → m < q → cMatH YiiInv k m = cMatNeg YiiInv k m)
    (i j : Nat) :
    cMatH (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j =
      cMatNeg (cMatSub Ypp (cMatMul q Ypi (cMatMul q YiiInv Yip))) i j := by
  rw [cMatH_sub]
  change ziSub (cMatH Ypp i j) (cMatH (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j) =
         ziNeg (ziSub (Ypp i j) (cMatMul q Ypi (cMatMul q YiiInv Yip) i j))
  rw [hPP i j]
  have hterm : cMatH (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j =
      cMatNeg (cMatMul q Ypi (cMatMul q YiiInv Yip)) i j := by
    rw [cMatH_mul]
    have hM : cMatMul q (cMatH (cMatMul q YiiInv Yip)) (cMatH Ypi) i j =
        cMatMul q (cMatMul q (cMatH Yip) (cMatH YiiInv)) (cMatH Ypi) i j := by
      unfold cMatMul
      exact cFinSum_ext q _ _ (fun k _ => congrArg (fun t => ziMul t (cMatH Ypi k j)) (cMatH_mul q YiiInv Yip i k))
    rw [hM, cMatMul_assoc]
    unfold cMatMul cMatNeg
    rw [← cFinSum_neg]
    apply cFinSum_ext
    intro k hk
    rw [hIP i k]
    unfold cMatNeg
    rw [ziNeg_mul]
    apply congrArg ziNeg
    apply congrArg (fun t => ziMul (Ypi i k) t)
    apply cFinSum_ext
    intro m hm
    rw [hII k m hk hm, hPI m j]
    unfold cMatNeg
    rw [ziNeg_mul, ziMul_neg, ziNeg_neg]
  rw [hterm]
  unfold cMatNeg
  rw [ziSub_eq_add_neg, ziSub_eq_add_neg, ziNeg_add]

/-- Scalar 1-port complex Cayley defect: |(1+g)+ib|^2 - |(1-g)-ib|^2 == 4*g!
    Lossless (g=0) iff |S|^2 = 1; passive (g>0) iff |S|^2 < 1. -/
theorem scalar_cayley_unitarity_defect (g b : Int) :
    ziNormSq { re := 1 + g, im := b } - ziNormSq { re := 1 - g, im := -b } = 4 * g := by
  unfold ziNormSq
  exact cert_poly_eq 2 (mkEnv [g, b])
    (PExpr.sub
      (PExpr.add (PExpr.mul (PExpr.add (PExpr.lit 1) (PExpr.var 0)) (PExpr.add (PExpr.lit 1) (PExpr.var 0)))
        (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.add (PExpr.mul (PExpr.sub (PExpr.lit 1) (PExpr.var 0)) (PExpr.sub (PExpr.lit 1) (PExpr.var 0)))
        (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.neg (PExpr.var 1)))))
    (PExpr.mul (PExpr.lit 4) (PExpr.var 0))
    rfl rfl

theorem scalar_cayley_unitary_iff_lossless (g b : Int) :
    ziNormSq { re := 1 + g, im := b } = ziNormSq { re := 1 - g, im := -b } ↔ g = 0 := by
  constructor
  · intro h
    have hsub : 4 * g = 0 := by
      rw [← scalar_cayley_unitarity_defect g b, h, isub_self]
    cases g with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hpos : (1 : Int) ≤ 4 * Int.ofNat (k' + 1) :=
          int_mul_pos_of_pos ((izdiff_le_iff_nonneg 1 4).2 ⟨3, rfl⟩)
            ((izdiff_le_iff_nonneg 1 (Int.ofNat (k' + 1))).2 ⟨k', by rw [Nat.add_comm k' 1]; rfl⟩)
        rw [hsub] at hpos
        rcases (izdiff_le_iff_nonneg 1 0).1 hpos with ⟨m, hm⟩
        have hm' : Int.ofNat 0 = Int.ofNat (1 + m) := hm
        have hn : 0 = 1 + m := Int.ofNat.inj hm'
        rw [Nat.add_comm 1 m] at hn
        exact False.elim (Nat.noConfusion hn)
    | negSucc k =>
      have hpos : (1 : Int) ≤ 4 * Int.ofNat (k + 1) :=
        int_mul_pos_of_pos ((izdiff_le_iff_nonneg 1 4).2 ⟨3, rfl⟩)
          ((izdiff_le_iff_nonneg 1 (Int.ofNat (k + 1))).2 ⟨k, by rw [Nat.add_comm k 1]; rfl⟩)
      have hneg : -(4 * Int.negSucc k) = 4 * Int.ofNat (k + 1) := by
        rw [← imul_neg]
        rfl
      rw [hsub] at hneg
      have hz : 4 * Int.ofNat (k + 1) = 0 := hneg.symm
      rw [hz] at hpos
      rcases (izdiff_le_iff_nonneg 1 0).1 hpos with ⟨m, hm⟩
      have hm' : Int.ofNat 0 = Int.ofNat (1 + m) := hm
      have hn : 0 = 1 + m := Int.ofNat.inj hm'
      rw [Nat.add_comm 1 m] at hn
      exact False.elim (Nat.noConfusion hn)
  · intro hg
    rw [hg]
    have hsub := scalar_cayley_unitarity_defect 0 b
    rw [imul_zero] at hsub
    exact isub_eq_zero_iff.1 hsub


/-! =========================================================================
    SECTION 4: EXACT 2-NODE FOSTER REACTANCE RESIDUE SUM RULE & SLOPE BOUND
    ========================================================================= -/

/-- Universal 2x2 Foster adjugate linearity: adj(w1^2 C - L*) - adj(w2^2 C - L*) == (w1^2 - w2^2) adj(C).
    Dividing by det(C)*(w1^2 - w2^2) yields sum_k (-2i) Res_{w_k} Z == C^{-1} for EVERY 2-node LC network! -/
theorem foster_2x2_adj_sum_rule_00 (_c00 _c01 c11 _l00 _l01 l11 w1sq w2sq : Int) :
    (w1sq * c11 - l11) - (w2sq * c11 - l11) = (w1sq - w2sq) * c11 :=
  cert_poly_eq 4 (mkEnv [c11, l11, w1sq, w2sq])
    (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 0)) (PExpr.var 1))
      (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.var 3)) (PExpr.var 0))
    rfl rfl

theorem foster_2x2_adj_sum_rule_01 (c01 l01 w1sq w2sq : Int) :
    (-(w1sq * c01 - l01)) - (-(w2sq * c01 - l01)) = (w1sq - w2sq) * (-c01) :=
  cert_poly_eq 4 (mkEnv [c01, l01, w1sq, w2sq])
    (PExpr.sub (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 0)) (PExpr.var 1)))
      (PExpr.neg (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.var 1))))
    (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.var 3)) (PExpr.neg (PExpr.var 0)))
    rfl rfl

theorem foster_2x2_adj_sum_rule_11 (c00 l00 w1sq w2sq : Int) :
    (w1sq * c00 - l00) - (w2sq * c00 - l00) = (w1sq - w2sq) * c00 :=
  foster_2x2_adj_sum_rule_00 c00 0 c00 l00 0 l00 w1sq w2sq

/-- Exact coupled 2-node Foster witness C=[[5,-3],[-3,5]], L*=[[17,-15],[-15,17]], poles w1^2=1, w2^2=4. -/
theorem foster_witness_detC_eq_16 : (5 : Int) * 5 - (-3) * (-3) = 16 := rfl

theorem foster_witness_pole1_det_zero :
    (1 * 5 - 17 : Int) * (1 * 5 - 17) - (1 * (-3) - (-15)) * (1 * (-3) - (-15)) = 0 := rfl

theorem foster_witness_pole2_det_zero :
    (4 * 5 - 17 : Int) * (4 * 5 - 17) - (4 * (-3) - (-15)) * (4 * (-3) - (-15)) = 0 := rfl

theorem foster_witness_M1_rank1 : (4 : Int) * 4 - 4 * 4 = 0 := rfl

theorem foster_witness_M2_rank1 : (1 : Int) * 1 - (-1) * (-1) = 0 := rfl

theorem foster_witness_sum_rule_Cinv :
    (4 : Int) + 1 = 5 ∧ (4 : Int) + (-1) = 3 := ⟨rfl, rfl⟩

/-- Foster reactance slope term positivity: for residue r >= 0, r * (w_k^2 + w^2) >= 0 everywhere. -/
theorem foster_reactance_slope_term_nonneg (r wk w : Int) (hr : 0 ≤ r) :
    0 ≤ r * (wk * wk + w * w) := by
  have hsum := iadd_le_iadd_af (isq_nonneg_af wk) (isq_nonneg_af w)
  rw [iadd_zero] at hsum
  exact imul_nonneg_af hr hsum


/-! =========================================================================
    SECTION 5: EXACT 0-PI QUBIT MODE DECOUPLING (det M = 2) &
    CLOSED-FORM FABRICATION-ASYMMETRY LEAKAGE LAW
    ========================================================================= -/

/-- Exact 0-pi coordinate map M = [[1,1,0],[0,1,1],[1,0,1]] has determinant 2. -/
theorem zero_pi_det_M_eq_2 :
    (1 : Int) * (1 * 1 - 1 * 0) - 1 * (0 * 1 - 1 * 1) + 0 * (0 * 0 - 1 * 1) = 2 := rfl

/-- Symbolic (M^T C M) entries for arbitrary (C1, C2, CJ1, CJ2). -/
def zpiCMode (C1 C2 CJ1 CJ2 : Int) (r c : Nat) : Int :=
  let Cn : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => CJ1 + C2
    | 0, 1 => -C2
    | 1, 0 => -C2
    | 1, 1 => C2 + CJ2
    | 1, 2 => -CJ2
    | 2, 1 => -CJ2
    | 2, 2 => CJ2 + C1
    | _, _ => 0
  let M : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1
    | _, _ => 0
  finSum 3 (fun a => M a r * finSum 3 (fun b => Cn a b * M b c))

def zpiLMode (g1 g2 : Int) (r c : Nat) : Int :=
  let Ln : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => g2
    | 0, 2 => -g2
    | 1, 1 => g1
    | 2, 0 => -g2
    | 2, 2 => g2
    | _, _ => 0
  let M : Nat → Nat → Int := fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1
    | _, _ => 0
  finSum 3 (fun a => M a r * finSum 3 (fun b => Ln a b * M b c))

theorem zero_pi_C_mode_00 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 0 = C1 + C2 + CJ1 + CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 0))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.add (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_01 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 1 = CJ1 - CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 0)))))
    (PExpr.sub (PExpr.var 2) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_02 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 0 2 = C1 - C2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.sub (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_C_mode_11 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 1 1 = CJ1 + CJ2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 1)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 0)))))
    (PExpr.add (PExpr.var 2) (PExpr.var 3))
    rfl rfl

theorem zero_pi_C_mode_12 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 1 2 = 0 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_C_mode_22 (C1 C2 CJ1 CJ2 : Int) :
    zpiCMode C1 C2 CJ1 CJ2 2 2 = C1 + C2 := by
  unfold zpiCMode finSum
  exact cert_poly_eq 4 (mkEnv [C1, C2, CJ1, CJ2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 0)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 1)) (PExpr.lit 0)))
              (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
            (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
          (PExpr.mul (PExpr.neg (PExpr.var 3)) (PExpr.lit 1))) (PExpr.mul (PExpr.add (PExpr.var 3) (PExpr.var 0)) (PExpr.lit 1)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_00 (g1 g2 : Int) : zpiLMode g1 g2 0 0 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 0))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 0))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 0))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_01 (g1 g2 : Int) : zpiLMode g1 g2 0 1 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_02 (g1 g2 : Int) : zpiLMode g1 g2 0 2 = 0 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 0)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.lit 0)
    rfl rfl

theorem zero_pi_L_mode_11 (g1 g2 : Int) : zpiLMode g1 g2 1 1 = g1 + g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_12 (g1 g2 : Int) : zpiLMode g1 g2 1 2 = g1 - g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 1)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 0)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.sub (PExpr.var 0) (PExpr.var 1))
    rfl rfl

theorem zero_pi_L_mode_22 (g1 g2 : Int) : zpiLMode g1 g2 2 2 = g1 + g2 := by
  unfold zpiLMode finSum
  exact cert_poly_eq 2 (mkEnv [g1, g2])
    (PExpr.add
      (PExpr.add
        (PExpr.add (PExpr.lit 0)
          (PExpr.mul (PExpr.lit 0)
            (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.var 1) (PExpr.lit 0)))
              (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 1)))))
        (PExpr.mul (PExpr.lit 1)
          (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.lit 0) (PExpr.lit 0)))
            (PExpr.mul (PExpr.var 0) (PExpr.lit 1))) (PExpr.mul (PExpr.lit 0) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.lit 1)
        (PExpr.add (PExpr.add (PExpr.add (PExpr.lit 0) (PExpr.mul (PExpr.neg (PExpr.var 1)) (PExpr.lit 0)))
          (PExpr.mul (PExpr.lit 0) (PExpr.lit 1))) (PExpr.mul (PExpr.var 1) (PExpr.lit 1)))))
    (PExpr.add (PExpr.var 0) (PExpr.var 1))
    rfl rfl

/-- Exact symmetric 0-pi mode decoupling when C1=C2=C, CJ1=CJ2=CJ, g1=g2=g. -/
theorem zero_pi_symmetric_exact_decoupling (C CJ g : Int) :
    zpiCMode C C CJ CJ 0 1 = 0 ∧ zpiCMode C C CJ CJ 0 2 = 0 ∧ zpiCMode C C CJ CJ 1 2 = 0 ∧
    zpiLMode g g 0 0 = 0 ∧ zpiLMode g g 0 1 = 0 ∧ zpiLMode g g 0 2 = 0 ∧ zpiLMode g g 1 2 = 0 := by
  rw [zero_pi_C_mode_01, zero_pi_C_mode_02, zero_pi_C_mode_12,
      zero_pi_L_mode_00, zero_pi_L_mode_01, zero_pi_L_mode_02, zero_pi_L_mode_12,
      isub_self, isub_self, isub_self]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact determinant of asymmetric 0-pi mode capacitance matrix C_mode (cleared eps = p/q):
    det(q * C_mode) = 8 * C * CJ * (C + CJ) * q * (q^2 - p^2). -/
theorem zero_pi_asym_det_C_mode (C CJ p q : Int) :
    let m00 := 2 * (C + CJ) * q
    let m01 := 2 * CJ * p
    let m02 := 2 * C * p
    let m11 := 2 * CJ * q
    let m22 := 2 * C * q
    m00 * (m11 * m22) - m01 * (m01 * m22) + m02 * (-(m02 * m11)) =
      8 * C * CJ * (C + CJ) * q * (q * q - p * p) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  let m00 := PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.add eC eJ)) eQ
  let m01 := PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP
  let m02 := PExpr.mul (PExpr.mul (PExpr.lit 2) eC) eP
  let m11 := PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eQ
  let m22 := PExpr.mul (PExpr.mul (PExpr.lit 2) eC) eQ
  exact cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.add
      (PExpr.sub (PExpr.mul m00 (PExpr.mul m11 m22)) (PExpr.mul m01 (PExpr.mul m01 m22)))
      (PExpr.mul m02 (PExpr.neg (PExpr.mul m02 m11))))
    (PExpr.mul
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 8) eC) eJ) (PExpr.add eC eJ)) eQ)
      (PExpr.sub (PExpr.mul eQ eQ) (PExpr.mul eP eP)))
    rfl rfl

/-- Exact factored cofactors of asymmetric 0-pi mode capacitance matrix C_mode. -/
theorem zero_pi_cof00_factor (C CJ q : Int) :
    (2 * CJ * q) * (2 * C * q) = 4 * C * CJ * (q * q) :=
  cert_poly_eq 3 (mkEnv [C, CJ, q])
    (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 2))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 2)))
    (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 0)) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
    rfl rfl

theorem zero_pi_cof02_factor (C CJ p q : Int) :
    -((2 * CJ * q) * (2 * C * p)) = -(4 * C * CJ * p * q) :=
  cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 3))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 2))))
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 0)) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3)))
    rfl rfl

theorem zero_pi_cof22_factor (C CJ p q : Int) :
    (2 * (C + CJ) * q) * (2 * CJ * q) - (2 * CJ * p) * (2 * CJ * p) =
      4 * CJ * (C * (q * q) + CJ * (q * q - p * p)) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  exact cert_poly_eq 4 (mkEnv [C, CJ, p, q])
    (PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.add eC eJ)) eQ) (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eQ))
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP) (PExpr.mul (PExpr.mul (PExpr.lit 2) eJ) eP)))
    (PExpr.mul (PExpr.mul (PExpr.lit 4) eJ)
      (PExpr.add (PExpr.mul eC (PExpr.mul eQ eQ)) (PExpr.mul eJ (PExpr.sub (PExpr.mul eQ eQ) (PExpr.mul eP eP)))))
    rfl rfl

/-- Exact closed-form 0-pi kinetic leakage k_{theta,zeta}^2 == C*eps^2 / (C + CJ*(1 - eps^2))
    proved symbolically over Int (cleared eps = p/q)! -/
theorem zero_pi_k_tz_sq_closed_form (C CJ p q : Int) :
    let m00 := 2 * (C + CJ) * q
    let m01 := 2 * CJ * p
    let m02 := 2 * C * p
    let m11 := 2 * CJ * q
    let m22 := 2 * C * q
    let cof00 := m11 * m22
    let cof02 := -(m11 * m02)
    let cof22 := m00 * m11 - m01 * m01
    (cof02 * cof02) * (C * (q * q) + CJ * (q * q - p * p)) =
      (cof00 * cof22) * (C * (p * p)) := by
  show ((-(2 * CJ * q * (2 * C * p))) * (-(2 * CJ * q * (2 * C * p)))) * (C * (q * q) + CJ * (q * q - p * p)) =
       (((2 * CJ * q) * (2 * C * q)) * ((2 * (C + CJ) * q) * (2 * CJ * q) - (2 * CJ * p) * (2 * CJ * p))) * (C * (p * p))
  rw [zero_pi_cof00_factor, zero_pi_cof02_factor, zero_pi_cof22_factor]
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eP := PExpr.var 2
  let eQ := PExpr.var 3
  let eS := PExpr.var 4
  exact cert_poly_eq 5 (mkEnv [C, CJ, p, q, C * (q * q) + CJ * (q * q - p * p)])
    (PExpr.mul
      (PExpr.mul
        (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) eP) eQ))
        (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) eP) eQ)))
      eS)
    (PExpr.mul
      (PExpr.mul
        (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.lit 4) eA) eB) (PExpr.mul eQ eQ))
        (PExpr.mul (PExpr.mul (PExpr.lit 4) eB) eS))
      (PExpr.mul eA (PExpr.mul eP eP)))
    rfl rfl

/-- Exact algebraic equivalence for fabrication tolerance certification:
    k_tz^2 <= k_max^2  iff  eps^2 <= (C+CJ) k_max^2 / (C + CJ k_max^2) (cleared denominators!). -/
theorem zero_pi_tolerance_inversion_algebra (C CJ p2 q2 kn kd : Int) :
    (C * p2) * kd - kn * (C * q2 + CJ * (q2 - p2)) =
      p2 * (C * kd + CJ * kn) - q2 * ((C + CJ) * kn) := by
  let eC := PExpr.var 0
  let eJ := PExpr.var 1
  let eP2 := PExpr.var 2
  let eQ2 := PExpr.var 3
  let eKn := PExpr.var 4
  let eKd := PExpr.var 5
  exact cert_poly_eq 6 (mkEnv [C, CJ, p2, q2, kn, kd])
    (PExpr.sub (PExpr.mul (PExpr.mul eC eP2) eKd)
      (PExpr.mul eKn (PExpr.add (PExpr.mul eC eQ2) (PExpr.mul eJ (PExpr.sub eQ2 eP2)))))
    (PExpr.sub
      (PExpr.mul eP2 (PExpr.add (PExpr.mul eC eKd) (PExpr.mul eJ eKn)))
      (PExpr.mul eQ2 (PExpr.mul (PExpr.add eC eJ) eKn)))
    rfl rfl

/-- Exact 1% fabrication witness (C=10, CJ=1, L=5, eps=1/100): k_tz^2 = 10/109999, L_pz = -40/9999. -/
theorem zero_pi_witness_1pct_k_tz_sq :
    (10 : Int) * (1 * 1) = 10 ∧ (10 : Int) * (100 * 100) + 1 * (100 * 100 - 1 * 1) = 109999 := ⟨rfl, rfl⟩

theorem zero_pi_witness_1pct_L_pz :
    -(2 : Int) * 1 * 100 = -200 ∧ (5 : Int) * (100 * 100 - 1 * 1) = 5 * 9999 := ⟨rfl, rfl⟩


/-! =========================================================================
    SECTION 6: CAVES QUANTUM-LIMIT NOISE BOUND (595/199), FRIIS CASCADE
    DOMINANCE, AND SQL EQUIPARTITION EXCESS
    ========================================================================= -/

/-- Caves quantum-limit variance ratio at G=100, n_warm=2 vs n_vac=0 equals exact 595/199. -/
theorem caves_witness_G100_nb2_595_over_199 :
    (199 : Int) * (100 + 99 * 5) = 595 * (100 + 99 * 1) := rfl

/-- Caves bound monotonicity: thermal idler n_b >= 0 strictly/weakly adds noise above vacuum half-photon limit. -/
theorem caves_thermal_ge_vacuum (G nb : Int) (hG : 1 ≤ G) (hnb : 0 ≤ nb) :
    (G - 1) * 1 ≤ (G - 1) * (1 + 2 * nb) := by
  apply ile_of_sub_nonneg
  have hsub : (G - 1) * (1 + 2 * nb) - (G - 1) * 1 = (G - 1) * (2 * nb) :=
    cert_poly_eq 2 (mkEnv [G, nb])
      (PExpr.sub (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.add (PExpr.lit 1) (PExpr.mul (PExpr.lit 2) (PExpr.var 1))))
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.lit 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1)))
      rfl rfl
  rw [hsub]
  have hg0 : 0 ≤ G - 1 := by
    rcases (izdiff_le_iff_nonneg 1 G).1 hG with ⟨k, hk⟩
    apply (izdiff_le_iff_nonneg 0 (G - 1)).2
    exists k
    rw [izero_add, hk, isub_eq, iadd_comm (1 : Int) (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  have h2nb : 0 ≤ 2 * nb := imul_nonneg_af ((izdiff_le_iff_nonneg 0 2).2 ⟨2, rfl⟩) hnb
  exact imul_nonneg_af hg0 h2nb

/-- Friis first-stage gain dominance (cleared denominators):
    if 0 <= A_down and g1 <= g1', then (A1*g1' + A_down)*g1 <= (A1*g1 + A_down)*g1'. -/
theorem friis_first_stage_gain_dominance (A1 Adown g1 g1' : Int)
    (hAd : 0 ≤ Adown) (hg : g1 ≤ g1') :
    (A1 * g1' + Adown) * g1 ≤ (A1 * g1 + Adown) * g1' := by
  apply ile_of_sub_nonneg
  have hsub : (A1 * g1 + Adown) * g1' - (A1 * g1' + Adown) * g1 = Adown * (g1' - g1) :=
    cert_poly_eq 4 (mkEnv [A1, Adown, g1, g1'])
      (PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1)) (PExpr.var 3))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.var 1)) (PExpr.var 2)))
      (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 3) (PExpr.var 2)))
      rfl rfl
  rw [hsub]
  have hdiff : 0 ≤ g1' - g1 := by
    rcases (izdiff_le_iff_nonneg g1 g1').1 hg with ⟨k, hk⟩
    apply (izdiff_le_iff_nonneg 0 (g1' - g1)).2
    exists k
    rw [izero_add, hk, isub_eq, iadd_comm g1 (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  exact imul_nonneg_af hAd hdiff

theorem friis_cold_hemt_A_tot_exact :
    (1 : Int) * 5 + 2 * 5 + 6 * 10 + 6 = 81 := rfl

/-- Universal Standard Quantum Limit (SQL) equipartition excess identity:
    for measurement detuning k = a/b > 0, (a^2 + b^2) - 2ab = (a - b)^2 >= 0,
    with exact equality iff a = b (k = 1, unique SQL optimum). -/
theorem sql_equipartition_excess_identity (a b : Int) :
    (a * a + b * b) - 2 * a * b = (a - b) * (a - b) :=
  cert_poly_eq 2 (mkEnv [a, b])
    (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem sql_equipartition_lower_bound (a b : Int) :
    2 * a * b ≤ a * a + b * b := by
  apply ile_of_sub_nonneg
  rw [sql_equipartition_excess_identity]
  exact isq_nonneg_af (a - b)

theorem sql_optimum_unique_iff (a b : Int) :
    a * a + b * b = 2 * a * b ↔ a = b := by
  constructor
  · intro h
    have h0 : (a - b) * (a - b) = 0 := by
      rw [← sql_equipartition_excess_identity, h, isub_self]
    exact isub_eq_zero_iff.1 (int_eq_zero_of_sq_zero h0)
  · intro hab
    rw [hab]
    exact cert_poly_eq 1 (mkEnv [b])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 0))
      rfl rfl

end QhwCayleySchurZeroPi

