import Photonics.Bands
namespace OptiFab

-- S n / B^n = 1 + (A/B) + ... + (A/B)^(n-1), by prepending 1.
def S (A B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => B^(n+1) + A*S A B n

theorem geometric_sum (A B n : Nat) :
    B*S A B n + B*A^n = A*S A B n + B*B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S, Nat.mul_add, Nat.mul_add]
    calc
      _ = B*B^(n+1) + A*(B*S A B n + B*A^n) := by rw [Nat.pow_succ A]; poly
      _ = _ := by rw [ih, Nat.pow_succ B]; poly

theorem strict_norm {A B : Nat} (p : 0 < A) (q : A < B) (n : Nat) :
    B*S A B n < A*S A B n + B*B^n := by
  rw [← geometric_sum]
  exact Nat.add_lt_add_left (Nat.mul_pos (Nat.lt_trans p q) (Nat.pow_pos p)) _

theorem linear_lower {A B : Nat} (h : B ≤ A) (n : Nat) :
    n * B^n ≤ S A B n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [S, Nat.mul_comm (n+1), Nat.mul_succ, Nat.add_comm, Nat.pow_succ]
    apply Nat.add_le_add (Nat.le_refl _)
    rw [Nat.mul_comm (B^n), assoc, Nat.mul_comm (B^n)]
    exact Nat.mul_le_mul h ih

theorem normalizable {a b : Nat} (hb : 0 < b) :
    (∃ k : Nat, ∀ n, S (a*a) (b*b) n ≤ k*(b*b)^n) ↔ a < b := by
  constructor
  · rintro ⟨k,h⟩
    cases Nat.lt_or_ge a b with
    | inl g => exact g
    | inr g =>
      have lo := linear_lower (Nat.mul_le_mul g g) (k+1)
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans lo (h (k+1)))
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.pow_pos (Nat.mul_pos hb hb))))
  · intro h
    have g := square_strict h
    refine ⟨b*b, fun n => ?_⟩
    generalize a*a = A at *
    generalize b*b = B at *
    have e := geometric_sum A B n
    have l := Nat.le_trans (Nat.mul_le_mul g (Nat.le_refl (S A B n)))
      (Nat.le_add_right _ (B*A^n))
    rw [e, Nat.mul_comm A.succ, Nat.mul_succ, Nat.mul_comm _ A] at l
    exact Nat.le_of_not_lt fun f => Nat.not_lt_of_ge l (Nat.add_lt_add_left f _)

theorem half_bound (n : Nat) : 3*S 1 4 n < 4*4^n := by
  have h := strict_norm (A := 1) (B := 4) (by decide) (by decide) n
  rw [show 4*S 1 4 n = 1*S 1 4 n + 3*S 1 4 n from dist 1 3 _] at h
  apply Nat.lt_of_le_of_ne
  · exact Nat.le_of_not_lt fun g => Nat.lt_asymm h (Nat.add_lt_add_left g _)
  · intro e
    rw [e] at h
    exact Nat.lt_irrefl _ h

theorem boundary_norm (n : Nat) : S 1 1 n = n := by
  have one : ∀ m : Nat, 1^m = (1:Nat) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, Nat.mul_one, ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [S, one, Nat.one_mul, ih, Nat.add_comm]

theorem trivial_growth (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one]
    exact Nat.add_le_add ih (Nat.pow_pos (by decide))
#print axioms geometric_sum
#print axioms strict_norm
#print axioms linear_lower
#print axioms normalizable
#print axioms half_bound
#print axioms boundary_norm
#print axioms trivial_growth
