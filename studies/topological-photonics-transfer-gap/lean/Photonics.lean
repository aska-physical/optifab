import Photonics.SSH
import Photonics.Bulk
import Photonics.Norm

namespace OptiFab

theorem ratio_square (a n : Nat) :
    zp (neg (pos a)) n ＊ zp (neg (pos a)) n ≃ pos ((a*a)^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zp, Nat.pow_succ, ma, ml (zp _ _), ← ma, mc]
    apply chain (times ih _)
    generalize (a*a)^n = u
    poly

-- For x=X/D and y=Y/D the numerator matrix uses denominator D².
def scaledCell (X Y D : Z) : Mat :=
  prod ⟨D,pos 0,Y,D⟩ ⟨D,X,pos 0,D⟩

theorem scaled_det (X Y D : Z) :
    det (scaledCell X Y D) ≃ (D ＊ D) ＊ (D ＊ D) := by
  apply chain (det_prod _ _)
  have l : det ⟨D,pos 0,Y,D⟩ ≃ D ＊ D := by unfold det; poly
  have r : det ⟨D,X,pos 0,D⟩ ≃ D ＊ D := by unfold det; poly
  apply chain (times l _)
  rw [mc]
  exact times r _

theorem rational_passband :
    tr (scaledCell (pos 2) (neg (pos 1)) (pos 2)) ≃ pos 6 ∧
    6*2 = (3:Nat)*4 ∧ (delta 3 2).p < (delta 3 2).m :=
  ⟨rfl,rfl,by decide⟩

-- f n / b^n is the A amplitude. Clear the next denominator b^(n+1).
def numerator (a initial : Z) (n : Nat) := zp (neg a) n ＊ initial
theorem rational_edge (a b initial : Z) (n : Nat) :
    a ＊ numerator a initial n ＊ b ＋ b ＊ numerator a initial (n+1) ≃ pos 0 := by
  unfold numerator
  rw [zp, ma (neg a)]
  generalize zp (neg a) n ＊ initial = v
  rw [mc b, ← dm]
  apply chain (times (show a ＊ v ＋ neg a ＊ v ≃ pos 0 by poly) b)
  poly

theorem edge_witnesses :
    numerator (pos 1) (pos 1) 1 ≃ neg (pos 1) ∧
    numerator (pos 1) (pos 1) 3 ≃ neg (pos 1) ∧
    zp (pos 2) 3 ≃ pos 8 ∧
    numerator (pos 2) (pos 1) 3 ≃ neg (pos 8) ∧
    64*S 1 4 4 = 85*4^4 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem scaled_circle (b d c s : Nat) (h : c*c+s*s = d*c+d*c) :
    b*c*(b*c)+b*s*(b*s) = b*d*(b*c)+b*d*(b*c) := by
  calc
    _ = b*b*(c*c+s*s) := by poly
    _ = _ := by rw [h]; poly

theorem closing_point {a b d c : Nat} (hb : 0 < b) (hd : 0 < d) :
    a*d = b*d ∧ b*c = 0 ↔ a = b ∧ c = 0 := by
  constructor
  · rintro ⟨h,k⟩
    have e : a = b := by
      cases Nat.lt_trichotomy a b with
      | inl l => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
          (Nat.mul_lt_mul_of_pos_right l hd))
      | inr r =>
        cases r with
        | inl g => exact g
        | inr l => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h)
            (Nat.mul_lt_mul_of_pos_right l hd))
    exact ⟨e,Nat.le_antisymm (Nat.le_of_not_lt fun w =>
      Nat.not_lt_of_ge (Nat.le_of_eq k) (Nat.mul_pos hb w)) (Nat.zero_le _)⟩
  · rintro ⟨e,k⟩
    rw [e,k]
    exact ⟨rfl,rfl⟩

theorem fibonacci_trace_map (x y z : Z) :
    fricke y z (y ＊ z － x) ≃ fricke x y z := by
  apply chain (fricke_step y z x _ (by generalize y ＊ z － x = t; poly))
  unfold fricke
  rw [mc (y ＊ z) x, ma x y z]
  generalize x ＊ (y ＊ z) = t
  generalize x ＊ x = a
  generalize y ＊ y = b
  generalize z ＊ z = c
  poly
#print axioms ratio_square
#print axioms scaled_det
#print axioms rational_passband
#print axioms rational_edge
#print axioms edge_witnesses
#print axioms scaled_circle
#print axioms closing_point
#print axioms fibonacci_trace_map
