import Photonics.Arithmetic
namespace OptiFab

theorem square_strict {a b : Nat} (h : a < b) : a*a < b*b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_refl a) (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem square_lt (a b : Nat) : a < b ↔ a*a < b*b := by
  refine ⟨square_strict, fun h => ?_⟩
  cases Nat.lt_or_ge a b with
  | inl g => exact g
  | inr g => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul g g) h)

theorem square_eq (a b : Nat) : a = b ↔ a*a = b*b := by
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun g => Nat.not_lt_of_ge (Nat.le_of_eq h) (square_strict g)
  · exact Nat.le_of_not_lt fun g => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (square_strict g)

-- n/d is the magnitude of the trace. Delta has denominator d².
def delta (n d : Nat) : Z := ⟨n*n,(2*d)*(2*d)⟩
theorem gap (n d : Nat) : 2*d < n ↔ (delta n d).m < (delta n d).p :=
  square_lt _ _
theorem band_edge (n d : Nat) : n = 2*d ↔ (delta n d).p = (delta n d).m :=
  square_eq _ _
theorem passband (n d : Nat) : n < 2*d ↔ (delta n d).p < (delta n d).m :=
  square_lt _ _
theorem witnesses : tr (cell (pos 1) (pos 1)) ≃ pos 3 ∧ delta 3 1 ≃ pos 5 ∧
    tr (cell (pos 1) (pos 0)) ≃ pos 2 ∧ delta 2 1 ≃ pos 0 ∧
    delta 3 2 ≃ neg (pos 7) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cell_trace (x y : Z) : tr (cell x y) ≃ pos 2 ＋ x ＊ y := by
  unfold tr cell prod
  rw [show pos 2 = pos 1 ＋ pos 1 from rfl]
  poly

theorem discriminant (n d : Nat) :
    delta n d ≃ pos (n*n) － pos (4*(d*d)) := by
  unfold delta
  rw [show 4 = (2:Nat)*2 from rfl]
  poly
#print axioms square_strict
#print axioms square_lt
#print axioms square_eq
#print axioms gap
#print axioms band_edge
#print axioms passband
#print axioms witnesses
#print axioms cell_trace
#print axioms discriminant
