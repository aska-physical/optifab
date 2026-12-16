import Init
namespace OptiFab
set_option maxHeartbeats 4000000
theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]
theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]
theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

-- A signed integer p - m. Compare by cross addition, without a quotient.
structure Z where
  p : Nat
  m : Nat

def pos (n : Nat) : Z := ⟨n,0⟩
def neg (x : Z) : Z := ⟨x.m,x.p⟩
def add (x y : Z) : Z := ⟨x.p+y.p,x.m+y.m⟩
def mul (x y : Z) : Z := ⟨x.p*y.p+x.m*y.m,x.p*y.m+x.m*y.p⟩
def sub (x y : Z) := add x (neg y)
infixl:65 " ＋ " => add
infixl:65 " － " => sub
infixl:70 " ＊ " => mul
def Same (a b : Nat) := a = b
def balance (x y : Z) := Same (x.p+y.m) (x.m+y.p)
infix:50 " ≃ " => balance

macro "poly" : tactic => `(tactic| (
  try change Same _ _
  simp only [balance, sub, add, neg, mul, pos, Nat.zero_mul, Nat.mul_zero,
    Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, dist,
    assoc, Nat.mul_comm, swap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rfl))

structure Mat where
  a : Z
  b : Z
  c : Z
  d : Z

def prod (x y : Mat) : Mat :=
  ⟨x.a ＊ y.a ＋ x.b ＊ y.c, x.a ＊ y.b ＋ x.b ＊ y.d,
   x.c ＊ y.a ＋ x.d ＊ y.c, x.c ＊ y.b ＋ x.d ＊ y.d⟩
def det (x : Mat) := x.a ＊ x.d － x.b ＊ x.c
def tr (x : Mat) := x.a ＋ x.d
def cell (x y : Z) := prod ⟨pos 1,pos 0,y,pos 1⟩ ⟨pos 1,x,pos 0,pos 1⟩

theorem cell_det (x y : Z) : det (cell x y) ≃ pos 1 := by
  unfold det cell prod
  poly

theorem cancel {a b k : Nat} (h : a+k = b+k) : a = b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem combine {a b c d : Nat} (h : a = b) (g : c = d) : a+c = b+d := by rw [h,g]

theorem chain {x y z : Z} (h : x ≃ y) (g : y ≃ z) : x ≃ z := by
  apply cancel (k := y.m+y.p)
  calc
    _ = (x.p+y.m)+(y.p+z.m) := by poly
    _ = (x.m+y.p)+(y.m+z.p) := combine h g
    _ = _ := by poly

theorem times {x y : Z} (h : x ≃ y) (z : Z) : x ＊ z ≃ y ＊ z := by
  change x.p+y.m = x.m+y.p at h
  unfold balance Same mul
  calc
    _ = (x.p+y.m)*z.p + (x.m+y.p)*z.m := by poly
    _ = (x.m+y.p)*z.p + (x.p+y.m)*z.m :=
      combine (congrArg (· * z.p) h) (congrArg (· * z.m) h.symm)
    _ = _ := by poly

theorem plus {x y : Z} (h : x ≃ y) (z : Z) : z ＋ x ≃ z ＋ y := by
  unfold balance Same add
  calc
    _ = (z.p+z.m)+(x.p+y.m) := by poly
    _ = (z.p+z.m)+(x.m+y.p) := congrArg _ h
    _ = _ := by poly

-- Products distribute even before cancellation of signed pairs.
theorem pairEq {x y : Z} (h : x.p = y.p) (g : x.m = y.m) : x = y := by
  cases x; cases y; cases h; cases g; rfl
theorem za (a b c : Z) : a ＋ b ＋ c = a ＋ (b ＋ c) := by apply pairEq <;> poly
theorem zc (a b : Z) : a ＋ b = b ＋ a := by apply pairEq <;> poly
theorem zl (a b c : Z) : a ＋ (b ＋ c) = b ＋ (a ＋ c) := by apply pairEq <;> poly
theorem ma (a b c : Z) : a ＊ b ＊ c = a ＊ (b ＊ c) := by apply pairEq <;> poly
theorem mc (a b : Z) : a ＊ b = b ＊ a := by apply pairEq <;> poly
theorem ml (a b c : Z) : a ＊ (b ＊ c) = b ＊ (a ＊ c) := by apply pairEq <;> poly
theorem md (a b c : Z) : a ＊ (b ＋ c) = a ＊ b ＋ a ＊ c := by apply pairEq <;> poly
theorem dm (a b c : Z) : (a ＋ b) ＊ c = a ＊ c ＋ b ＊ c := by apply pairEq <;> poly

def Ident (x y : Z) := x = y
theorem cross {a b c d : Z} (h : a ＋ d = b ＋ c) : a － b ≃ c － d := by
  unfold balance Same sub add neg
  calc
    _ = (a ＋ d).p + (b ＋ c).m := by poly
    _ = (b ＋ c).p + (a ＋ d).m := by rw [h]
    _ = _ := by poly

theorem det_prod (x y : Mat) : det (prod x y) ≃ det x ＊ det y := by
  apply chain (y := (x.a ＊ x.d ＊ (y.a ＊ y.d) ＋ x.b ＊ x.c ＊ (y.b ＊ y.c)) －
    (x.a ＊ x.d ＊ (y.b ＊ y.c) ＋ x.b ＊ x.c ＊ (y.a ＊ y.d)))
  · unfold det prod
    apply cross
    change Ident _ _
    simp only [md, mc, ml, za, zc, zl]
    rfl
  · generalize h : x.a ＊ x.d = a
    unfold det
    rw [h]
    generalize x.b ＊ x.c = b
    generalize y.a ＊ y.d = c
    generalize y.b ＊ y.c = d
    poly

theorem unimodular_product (x y : Mat) (h : det x ≃ pos 1) (g : det y ≃ pos 1) :
    det (prod x y) ≃ pos 1 := by
  apply chain (det_prod x y)
  apply chain (times h (det y))
  apply chain _ g
  poly

theorem minus {x y : Z} (h : x ≃ y) (z : Z) : z － x ≃ z － y := by
  apply plus
  change Same (x.m+y.p) (x.p+y.m)
  exact Eq.symm h

theorem characteristic (x : Mat) (h : det x ≃ pos 1) (u : Z) :
    det ⟨u － x.a,neg x.b,neg x.c,u － x.d⟩ ≃ u ＊ u － tr x ＊ u ＋ pos 1 := by
  apply chain _ (plus h _)
  unfold det tr
  poly

def equivalent (x y : Mat) := x.a ≃ y.a ∧ x.b ≃ y.b ∧ x.c ≃ y.c ∧ x.d ≃ y.d
def step (t : Z) (x y : Mat) : Mat :=
  ⟨t ＊ x.a － y.a,t ＊ x.b － y.b,t ＊ x.c － y.c,t ＊ x.d － y.d⟩
def unit : Mat := ⟨pos 1,pos 0,pos 0,pos 1⟩

theorem cayley_hamilton (x : Mat) (h : det x ≃ pos 1) :
    equivalent (prod x x) (step (tr x) x unit) := by
  unfold equivalent prod step unit tr
  refine ⟨chain ?_ (minus h _), ?_, ?_, chain ?_ (minus h _)⟩
  all_goals try unfold det
  all_goals poly

def power (x : Mat) : Nat → Mat
  | 0 => unit
  | n+1 => prod x (power x n)

#print axioms assoc
#print axioms dist
#print axioms swap
#print axioms cell_det
#print axioms cancel
#print axioms combine
#print axioms chain
#print axioms times
#print axioms plus
#print axioms pairEq
#print axioms za
#print axioms zc
#print axioms zl
#print axioms ma
#print axioms mc
#print axioms ml
#print axioms md
#print axioms dm
#print axioms cross
#print axioms det_prod
#print axioms unimodular_product
#print axioms minus
#print axioms characteristic
#print axioms cayley_hamilton
