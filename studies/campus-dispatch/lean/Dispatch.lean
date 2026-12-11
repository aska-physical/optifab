import Init

/-! Optimal dispatch above mandatory operating floors. Quantities are integers
in chosen units. A competitor may refine the energy unit by any factor k.
The prices and the two nonnegative capacity premiums form the dual witness. -/

namespace Dispatch

variable {I T : Type}

structure Network (I T : Type) where
  sites : List I
  slots : List T
  demand : T → Nat
  budget : I → Nat
  normal : I → T → Nat
  burst : I → T → Nat
  slope : I → T → Nat

structure Plan (I T : Type) where
  base : I → T → Nat
  heat : I → T → Nat

structure Rates (I T : Type) where
  price : T → Nat
  toll : I → Nat
  basePremium : I → T → Nat
  heatPremium : I → T → Nat

def total {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

def Feasible (n : Network I T) (k : Nat) (x : Plan I T) : Prop :=
  (∀ i t, x.base i t ≤ k * n.normal i t ∧ x.heat i t ≤ k * n.burst i t) ∧
  (∀ i, total n.slots (x.heat i) ≤ k * n.budget i) ∧
  (∀ t, total n.sites (fun i => x.base i t + x.heat i t) = k * n.demand t)

def Dual (n : Network I T) (r : Rates I T) : Prop :=
  ∀ i t, r.price t ≤ n.slope i t + r.basePremium i t ∧
    r.price t ≤ n.slope i t + r.heatPremium i t + r.toll i

def cost (n : Network I T) (x : Plan I T) : Nat :=
  total n.sites fun i =>
    total n.slots fun t => n.slope i t * (x.base i t + x.heat i t)

def income (n : Network I T) (r : Rates I T) : Nat :=
  total n.slots fun t => r.price t * n.demand t

def debit (n : Network I T) (r : Rates I T) : Nat :=
  total n.sites fun i =>
    (total n.slots fun t =>
      r.basePremium i t * n.normal i t + r.heatPremium i t * n.burst i t) +
    r.toll i * n.budget i

-- Explicit arithmetic keeps the proof independent of propositional extensionality.
private theorem distribute (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem associate (a b c : Nat) : a * (b * c) = a * b * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ b, Nat.mul_add, ih, Nat.mul_succ (a*b)]

private theorem exchange (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [associate, Nat.mul_comm a b, associate]

private theorem cancel {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem difference {a x : Nat} (h : a ≤ x) : ∃ g, x = a + g := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨g, e⟩ := ih
    exact ⟨g.succ, congrArg Nat.succ e⟩

/-- Exact projection of the two residual arcs. For any allowance s, an
increment x fits iff it respects nameplate a+b and needs at most s extra
cooling above the regular band a. Thus a split cannot hide a store debit. -/
theorem splitExact (x a b s : Nat) :
    (∃ f g, x = f + g ∧ f ≤ a ∧ g ≤ b ∧ g ≤ s) ↔ x ≤ a + b ∧ x ≤ a + s := by
  constructor
  · rintro ⟨f, g, e, hf, hb, hs⟩
    rw [e]
    exact ⟨Nat.add_le_add hf hb, Nat.add_le_add hf hs⟩
  · rintro ⟨cap, store⟩
    cases Nat.le_total x a with
    | inl low => exact ⟨x, 0, rfl, low, Nat.zero_le _, Nat.zero_le _⟩
    | inr high =>
      obtain ⟨g, e⟩ := difference high
      rw [e, Nat.add_comm a g, Nat.add_comm a b] at cap
      rw [e, Nat.add_comm a g, Nat.add_comm a s] at store
      exact ⟨a, g, e, Nat.le_refl _, cancel cap, cancel store⟩

variable {A : Type}

private theorem mapEq (xs : List A) (f g : A → Nat) (h : ∀ x, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = g x + total xs g
    rw [h x, ih]

private theorem mapLe (xs : List A) (f g : A → Nat) (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (h x) ih

private theorem split (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + g x + total xs _ = f x + total xs f + (g x + total xs g)
    rw [ih, Nat.add_add_add_comm]

private theorem factor (xs : List A) (k : Nat) (f : A → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change k * f x + total xs _ = k * (f x + total xs f)
    rw [ih, Nat.mul_add]

private theorem transpose (is : List I) (ts : List T) (f : I → T → Nat) :
    total ts (fun t => total is (fun i => f i t)) =
    total is (fun i => total ts (f i)) := by
  induction is with
  | nil =>
    change total ts (fun _ => 0) = 0
    induction ts with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Nat.add 0) ih
  | cons i is ih =>
    change total ts (fun t => f i t + total is (fun j => f j t)) = total ts (f i) + _
    rw [split, ih]

private theorem cell {p c u v m a b k f g : Nat}
    (hp : p ≤ c + u) (hq : p ≤ c + v + m) (hf : f ≤ k * a) (hg : g ≤ k * b) :
    p * (f + g) ≤ c * (f + g) + k * (u * a + v * b) + m * g := by
  have h := Nat.add_le_add (Nat.mul_le_mul_right f hp) (Nat.mul_le_mul_right g hq)
  rw [distribute c u, distribute (c+v) m, distribute c v, ← Nat.add_assoc,
      Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add] at h
  have hu := Nat.mul_le_mul_left u hf
  have hv := Nat.mul_le_mul_left v hg
  rw [exchange u k] at hu
  rw [exchange v k] at hv
  rw [Nat.mul_add k]
  exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add hu hv)) (Nat.le_refl _))

/-- Every feasible assignment, at every integer refinement, pays at least
the dual value. No path or tie-breaking property of an optimizer is assumed. -/
theorem weakDuality (n : Network I T) (r : Rates I T) (k : Nat) (x : Plan I T)
    (hr : Dual n r) (hx : Feasible n k x) :
    k * income n r ≤ cost n x + k * debit n r := by
  let bill := fun i t => r.price t * (x.base i t + x.heat i t)
  have work : total n.sites (fun i => total n.slots (bill i)) = k * income n r := by
    rw [← transpose, income, ← factor]
    apply mapEq
    intro t
    unfold bill
    rw [factor, hx.2.2 t, exchange]
  rw [← work, cost, debit, ← factor, ← split]
  apply mapLe
  intro i
  have bound := mapLe n.slots (bill i) _ (fun t =>
    cell (hr i t).1 (hr i t).2 (hx.1 i t).1 (hx.1 i t).2)
  rw [split, split, factor, factor] at bound
  have budget := Nat.mul_le_mul_left (r.toll i) (hx.2.1 i)
  rw [exchange] at budget
  rw [Nat.mul_add k, ← Nat.add_assoc]
  exact Nat.le_trans bound (Nat.add_le_add (Nat.le_refl _) budget)

/-- A feasible schedule attaining the bound is optimal even against finer grids.
For a rational competitor, take k to be a common denominator in the chosen units. -/
theorem optimal (n : Network I T) (r : Rates I T) (x : Plan I T)
    (hr : Dual n r) (hx : Feasible n 1 x) (tight : income n r = cost n x + debit n r) :
    Feasible n 1 x ∧ ∀ k y, Feasible n k y → k * cost n x ≤ cost n y := by
  refine ⟨hx, ?_⟩
  intro k y hy
  have h := weakDuality n r k y hr hy
  rw [tight, Nat.mul_add] at h
  exact cancel h

private theorem zeroSum (xs : List A) (f : A → Nat) (h : ∀ x, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = 0
    rw [h x, ih]

/-- With zero energy prices, a strict excess of rated demand over rated
capacity rules out every plan, even after refining the energy unit. -/
theorem infeasible (n : Network I T) (r : Rates I T)
    (zero : ∀ i t, n.slope i t = 0) (hr : Dual n r) (gap : debit n r < income n r)
    (k : Nat) (x : Plan I T) : ¬ Feasible n k.succ x := by
  intro hx
  have free : cost n x = 0 := by
    apply zeroSum
    intro i
    apply zeroSum
    intro t
    rw [zero, Nat.zero_mul]
  have h := weakDuality n r k.succ x hr hx
  rw [free, Nat.zero_add] at h
  have strict : k.succ * debit n r < k.succ * income n r := by
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (Nat.le_of_lt gap)) gap
  exact Nat.not_lt_of_le h strict

#print axioms Dispatch.splitExact
#print axioms Dispatch.infeasible
#print axioms Dispatch.weakDuality
#print axioms Dispatch.optimal
end Dispatch
