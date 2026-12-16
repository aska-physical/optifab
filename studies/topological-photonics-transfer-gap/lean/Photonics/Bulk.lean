import Photonics.Bands
namespace OptiFab

-- D > 0, C/D = 1 + cos k and s/D = |sin k|.
-- X = D*t₁, Y = D*t₂, u = t₂*C, v = t₂*s.
-- Thus u²+v² = 2Yu and the signed cosine contribution is u-Y.
def energy (X Y u v : Nat) :=
  let dx := pos (X+u) － pos Y
  dx ＊ dx ＋ pos (v*v)

theorem dispersion (X Y u v : Nat) (circle : u*u + v*v = Y*u + Y*u) :
    energy X Y u v ≃ pos (X*X+Y*Y) ＋ pos (X+X) ＊ (pos u － pos Y) := by
  have e : energy X Y u v ≃
      (pos (X*X+Y*Y) ＋ pos (X+X) ＊ (pos u － pos Y)) ＋
      (pos (u*u+v*v) － pos (Y*u+Y*u)) := by
    unfold energy
    poly
  rw [circle] at e
  apply chain e
  generalize (_ ＋ _ ＊ _) = z
  poly

def Distance (X Y g : Nat) := X+g = Y ∨ Y+g = X

theorem distance_exists {X Y : Nat} (h : X ≤ Y) : ∃ g, X+g = Y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨g,e⟩ := ih
    exact ⟨g+1,congrArg Nat.succ e⟩

theorem absolute_gap (X Y : Nat) : ∃ g, Distance X Y g := by
  cases Nat.le_total X Y with
  | inl h =>
    obtain ⟨g,e⟩ := distance_exists h
    exact ⟨g,Or.inl e⟩
  | inr h =>
    obtain ⟨g,e⟩ := distance_exists h
    exact ⟨g,Or.inr e⟩

def E2 (X g u : Nat) := g*g + (X+X)*u

theorem winding (X Y u v g : Nat) (circle : u*u + v*v = Y*u + Y*u)
    (gapSize : Distance X Y g) : energy X Y u v ≃ pos (E2 X g u) := by
  apply chain (dispersion _ _ _ _ circle)
  unfold E2
  cases gapSize with
  | inl h => rw [← h]; poly
  | inr h => rw [← h]; poly

theorem bulk_floor (X g u : Nat) : g*g ≤ E2 X g u := Nat.le_add_right _ _

theorem bulk_closure {X Y g u : Nat} (p : 0 < X) (h : Distance X Y g) :
    E2 X g u = 0 ↔ X = Y ∧ u = 0 := by
  have k : g = 0 ↔ X = Y := by
    constructor
    · intro e
      rw [e] at h
      cases h with
      | inl l => exact l
      | inr r => exact r.symm
    · intro e
      rw [e] at h
      have l : Y+g = Y := Or.elim h id id
      exact cancel (k := Y) (by rw [Nat.add_comm, l, Nat.zero_add])
  constructor
  · intro e
    have z : ∀ a : Nat, a ≤ E2 X g u → a = 0 :=
      fun a l => Nat.le_antisymm (e ▸ l) (Nat.zero_le a)
    have f : g*g = 0 := z _ (bulk_floor _ _ _)
    have d : (X+X)*u = 0 := z _ (Nat.le_add_left _ _)
    refine ⟨k.mp ((square_eq g 0).mpr f), Nat.le_antisymm ?_ (Nat.zero_le _)⟩
    exact Nat.le_of_not_lt fun w => Nat.not_lt_of_ge (Nat.le_of_eq d)
      (Nat.mul_pos (Nat.lt_of_lt_of_le p (Nat.le_add_right X X)) w)
  · rintro ⟨e,r⟩
    rw [k.mpr e,r]
    rfl

def BulkGap (a b width : Nat) := ∃ g, Distance a b g ∧ width = 2*g

theorem phases : BulkGap 1 2 2 ∧ BulkGap 1 1 0 ∧ BulkGap 2 1 2 :=
  ⟨⟨1,Or.inl rfl,rfl⟩,⟨0,Or.inl rfl,rfl⟩,⟨1,Or.inr rfl,rfl⟩⟩
#print axioms dispersion
#print axioms distance_exists
#print axioms absolute_gap
#print axioms winding
#print axioms bulk_floor
#print axioms bulk_closure
#print axioms phases
