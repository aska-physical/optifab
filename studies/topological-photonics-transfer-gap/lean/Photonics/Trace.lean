import Photonics.Arithmetic
namespace OptiFab
set_option maxHeartbeats 4000000
theorem component (a b c d u v : Z) (h : a ＊ d － b ＊ c ≃ pos 1) :
    a ＊ (a ＊ u ＋ b ＊ v) ＋ b ＊ (c ＊ u ＋ d ＊ v) ≃
    (a ＋ d) ＊ (a ＊ u ＋ b ＊ v) － u := by
  have k : (a ＊ d － b ＊ c) ＊ u ≃ u := chain (times h u) (by poly)
  apply chain _ (minus k _)
  rw [show (a ＊ d － b ＊ c) ＊ u = a ＊ d ＊ u － b ＊ c ＊ u by
    generalize a ＊ d = p; generalize b ＊ c = q; apply pairEq <;> poly]
  apply chain (y := ((a ＋ d) ＊ (a ＊ u ＋ b ＊ v) ＋ b ＊ c ＊ u) － a ＊ d ＊ u)
  · apply chain (y := (a ＊ (a ＊ u ＋ b ＊ v) ＋ b ＊ (c ＊ u ＋ d ＊ v)) － pos 0)
    · generalize (_ ＋ _) = p; poly
    apply cross
    rw [show ∀ z, pos 0 ＋ z = z from fun z => by apply pairEq <;> poly]
    change Ident _ _
    simp only [md, mc, ml, za, zc, zl]
    rfl
  · generalize (_ ＊ (_ ＋ _)) = p
    generalize b ＊ c ＊ u = q
    generalize a ＊ d ＊ u = r
    poly

theorem trace_step (x y : Mat) (h : det x ≃ pos 1) :
    tr (prod x (prod x y)) ≃ tr x ＊ tr (prod x y) － tr y := by
  have l := component x.a x.b x.c x.d y.a y.c h
  have r := component x.d x.c x.b x.a y.d y.b (by rw [mc x.d,mc x.c]; exact h)
  rw [zc x.d, zc (x.d ＊ y.d), zc (x.b ＊ y.d), zc (x.d ＊ _)] at r
  unfold tr prod
  apply chain (plus r _)
  rw [zc]
  apply chain (plus l _)
  rw [zc, zc (x.c ＊ y.b)]
  generalize x.a ＋ x.d = t
  generalize x.a ＊ y.a ＋ x.b ＊ y.c = u
  generalize x.d ＊ y.d ＋ x.c ＊ y.b = v
  poly

theorem trace_recurrence (x : Mat) (h : det x ≃ pos 1) (n : Nat) :
    tr (power x (n+2)) ≃ tr x ＊ tr (power x (n+1)) － tr (power x n) :=
  trace_step x (power x n) h

-- Full traces, four times the half-trace KKT invariant.
def fricke (x y z : Z) :=
  (x ＊ x ＋ y ＊ y － pos 4) ＋ (z ＊ z － x ＊ y ＊ z)

theorem reverse {x y : Z} (h : x ≃ y) : y ≃ x := by
  unfold balance Same at *
  rw [Nat.add_comm, ← h, Nat.add_comm]

theorem reflection (p z w : Z) (h : w ≃ p － z) :
    w ＊ w － p ＊ w ≃ neg z ＊ w := by
  have g : w － p ≃ neg z := by
    rw [show w － p = neg p ＋ w from zc _ _]
    exact chain (plus h _) (by poly)
  exact chain (by poly) (times g w)

theorem fricke_step (x y z w : Z) (h : w ≃ x ＊ y － z) :
    fricke x y w ≃ fricke x y z := by
  apply plus
  generalize x ＊ y = p at *
  have g : z ≃ p － w := reverse (chain (minus h _) (by poly))
  exact chain (reflection p z w h) (chain (by poly) (reverse (reflection p w z g)))

theorem conserved (x : Mat) (h : det x ≃ pos 1) (n : Nat) :
    fricke (tr x) (tr (power x (n+1))) (tr (power x (n+2))) ≃
    fricke (tr x) (tr (power x n)) (tr (power x (n+1))) := by
  apply chain (fricke_step _ _ _ _ (trace_recurrence x h n))
  generalize tr x = a
  generalize tr (power x n) = b
  generalize tr (power x (n+1)) = c
  unfold fricke
  rw [ma, ma, mc c b]
  generalize a ＊ (b ＊ c) = t
  generalize a ＊ a = u
  generalize b ＊ b = v
  generalize c ＊ c = w
  poly
#print axioms component
#print axioms trace_step
#print axioms trace_recurrence
#print axioms reverse
#print axioms reflection
#print axioms fricke_step
#print axioms conserved
