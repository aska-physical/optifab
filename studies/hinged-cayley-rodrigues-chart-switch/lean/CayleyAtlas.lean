prelude
import Init.Tactics
import Init.TacticsExtra
import Init.RCases
import Init.Data.Int.Basic
import Init.Data.Int.Lemmas
import Init.Data.Int.Order
import Init.Data.List.Notation

/-! Derive the ring laws from differences of naturals. Importing the general
integer lemmas would bring in dependencies on propositional extensionality. -/
namespace CayleyZero
open Int (subNatNat negSucc)

theorem diffStep (a b : Nat) : subNatNat (a+1) (b+1) = subNatNat a b := by
  unfold subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diffShift (a b n : Nat) : subNatNat (a+n) (b+n) = subNatNat a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (diffStep (a+n) (b+n)).trans ih

theorem diffZero (a : Nat) : subNatNat a 0 = (a : Int) := by
  unfold subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
  rfl

theorem zeroDiff (a : Nat) : subNatNat 0 a = -(a : Int) := by
  cases a <;> rfl

theorem addComm (x y : Int) : x+y = y+x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.add_comm a b)
  case negSucc.negSucc a b => exact congrArg (fun n => negSucc n.succ) (Nat.add_comm a b)
  all_goals rfl

theorem addZero (x : Int) : x+0 = x := by cases x <;> rfl

theorem zeroAdd (x : Int) : 0+x = x := (addComm _ _).trans (addZero x)

theorem negNeg (x : Int) : - -x = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

theorem diffNeg (a b : Nat) : -subNatNat a b = subNatNat b a := by
  induction a generalizing b with
  | zero => rw [zeroDiff, negNeg, diffZero]
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, zeroDiff]
    | succ b => rw [diffStep, diffStep, ih]

theorem addDiff (a b c : Nat) :
    (a : Int) + subNatNat b c = subNatNat (a+b) c := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [diffZero, diffZero]; rfl
    | succ => rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, diffZero]; rfl
    | succ c => rw [diffStep, Nat.add_succ, diffStep, ih]

theorem negAddDiff (a b c : Nat) :
    negSucc a + subNatNat b c = subNatNat b (c+(a+1)) := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [Nat.zero_add]; rfl
    | succ c =>
      rw [Nat.succ_add, Nat.add_succ c a, Nat.add_comm c a]
      rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, Nat.zero_add]; rfl
    | succ c => rw [diffStep, Nat.succ_add, diffStep, ih]

def pos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def neg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n+1

theorem parts (x : Int) : subNatNat (pos x) (neg x) = x := by
  cases x with
  | ofNat n => exact diffZero n
  | negSucc => rfl

theorem moveDiff (x : Int) (a b : Nat) :
    x + subNatNat a b = subNatNat (pos x+a) (neg x+b) := by
  cases x with
  | ofNat n => unfold neg pos; rw [Nat.zero_add, ← addDiff]; rfl
  | negSucc n => unfold neg pos; rw [Nat.zero_add, Nat.add_comm (n+1), negAddDiff]

theorem addAssoc (x y z : Int) : x+y+z = x+(y+z) := by
  have swap (a b : Nat) (s t : Int) :
      s+(t+subNatNat a b) = t+(s+subNatNat a b) := by
    rw [moveDiff, moveDiff, moveDiff, moveDiff, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_comm (pos s), Nat.add_comm (neg s), Nat.add_assoc, Nat.add_assoc]
  rw [addComm (x+y), addComm y z, ← parts y, swap _ _ z x]

theorem addSwap (x y z : Int) : x+(y+z) = y+(x+z) := by
  rw [← addAssoc, addComm x, addAssoc]

theorem negCancel (x : Int) : -x+x = 0 := by
  have h (n : Nat) : subNatNat n n = 0 := by
    have e := diffShift 0 0 n
    rw [Nat.zero_add] at e
    exact e
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact h (n+1)
  | negSucc n => exact h (n+1)

theorem inverse (x y : Int) (h : x+y = 0) : x = -y := by
  rw [← zeroAdd (-y), ← h, addAssoc, addComm y, negCancel, addZero]

theorem negSum (x y : Int) : -(x+y) = -x + -y := by
  symm
  apply inverse
  rw [addAssoc, addSwap (-y), ← addAssoc, negCancel, zeroAdd, negCancel]

theorem mulComm (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.mul_comm a b)
  case ofNat.negSucc a b => exact congrArg Int.negOfNat (Nat.mul_comm a (b+1))
  case negSucc.ofNat a b => exact congrArg Int.negOfNat (Nat.mul_comm (a+1) b)
  case negSucc.negSucc a b => exact congrArg Int.ofNat (Nat.mul_comm (a+1) (b+1))

theorem mulZero (x : Int) : x*0 = 0 := by cases x <;> rfl

theorem zeroMul (x : Int) : 0*x = 0 := (mulComm _ _).trans (mulZero x)

theorem mulOne (x : Int) : x*1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))

theorem oneMul (x : Int) : 1*x = x := (mulComm _ _).trans (mulOne x)

theorem scaleDiff (n a b : Nat) :
    (n : Int) * subNatNat a b = subNatNat (n*a) (n*b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (zeroDiff (n*(b+1))).symm
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.mul_zero, diffZero]; rfl
    | succ b => rw [diffStep, Nat.mul_succ, Nat.mul_succ, diffShift, ih]

theorem negScale (n : Nat) (x : Int) : -(n : Int) * x = -((n : Int)*x) := by
  cases n with
  | zero => change 0*x = -(0*x); rw [zeroMul]; rfl
  | succ n =>
    cases x with
    | ofNat => rfl
    | negSucc k => exact (negNeg (↑((n+1)*(k+1)))).symm

theorem diffAdd (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a+c) (b+d) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [Nat.zero_add]; exact zeroAdd _
    | succ b => rw [Nat.add_comm (b+1)]; exact negAddDiff b c d
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.zero_add, addDiff]
    | succ b => rw [diffStep, Nat.succ_add, Nat.succ_add, diffStep, ih]

theorem scaleAdd (n : Nat) (x y : Int) :
    (n : Int)*(x+y) = n*x + n*y := by
  rw [← parts x, ← parts y, diffAdd, scaleDiff, scaleDiff, scaleDiff,
      diffAdd, Nat.mul_add, Nat.mul_add]

theorem mulAdd (x y z : Int) : x*(y+z) = x*y+x*z := by
  cases x with
  | ofNat n => exact scaleAdd n y z
  | negSucc n =>
    change -(↑(n+1) : Int)*(y+z) = -(↑(n+1) : Int)*y + -(↑(n+1) : Int)*z
    rw [negScale, negScale, negScale, scaleAdd, negSum]

theorem addMul (x y z : Int) : (x+y)*z = x*z+y*z := by
  rw [mulComm, mulAdd, mulComm z x, mulComm z y]

theorem negMul (x y : Int) : (-x)*y = -(x*y) := by
  apply inverse
  rw [← addMul, negCancel, zeroMul]

theorem mulNeg (x y : Int) : x*(-y) = -(x*y) := by
  rw [mulComm, negMul, mulComm]

theorem mulAssoc (x y z : Int) : x*y*z = x*(y*z) := by
  have h (n : Nat) : (n : Int)*y*z = n*(y*z) := by
    induction n with
    | zero => change 0*y*z = 0*(y*z); rw [zeroMul, zeroMul, zeroMul]
    | succ n ih =>
      change ((n : Int)+1)*y*z = ((n : Int)+1)*(y*z)
      rw [addMul, oneMul, addMul, ih, addMul, oneMul]
  cases x with
  | ofNat n => exact h n
  | negSucc n =>
    change -(↑(n+1) : Int)*y*z = -(↑(n+1) : Int)*(y*z)
    rw [negMul, negMul, negMul, h]

theorem mulSwap (x y z : Int) : x*(y*z) = y*(x*z) := by
  rw [← mulAssoc, mulComm x, mulAssoc]

theorem square (x : Int) : x^2 = x*x := by
  have h (n : Nat) : n^2 = n*n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.ofNat (h (n+1))
end CayleyZero

/-! A small polynomial identity checker. Expand into a list of terms, sort the
variables in each monomial, then accumulate coefficients in a prefix tree.
Correctness needs no ordering invariant. Even a badly ordered tree that passes
the final zero test denotes zero. -/
namespace CayleyZero
abbrev Env := Nat → Int
abbrev Mon := List Nat

def product (v : Env) : Mon → Int
  | .nil => 1
  | i::m => v i * product v m

def insertVar (i : Nat) : Mon → Mon
  | .nil => (i :: .nil)
  | j::m => match Nat.ble i j with
    | true => i::j::m
    | false => j::insertVar i m

theorem productInsert (v : Env) (i : Nat) (m : Mon) :
    product v (insertVar i m) = v i * product v m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold insertVar
    cases Nat.ble i j with
    | true => rfl
    | false =>
      change v j * product v (insertVar i m) = v i * (v j * product v m)
      rw [ih, mulSwap]

def joinMon : Mon → Mon → Mon
  | .nil, n => n
  | i::m, n => insertVar i (joinMon m n)

theorem productJoin (v : Env) (m n : Mon) :
    product v (joinMon m n) = product v m * product v n := by
  induction m with
  | nil => exact (oneMul _).symm
  | cons i m ih =>
    rw [joinMon, productInsert, ih, product, mulAssoc]

inductive Terms where
  | nil
  | term : Int → Mon → Terms → Terms

namespace Terms
def val (v : Env) : Terms → Int
  | nil => 0
  | term c m p => c * product v m + val v p

def plus : Terms → Terms → Terms
  | nil, q => q
  | term c m p, q => term c m (plus p q)

def scale (a : Int) (m : Mon) : Terms → Terms
  | nil => nil
  | term c n p => term (a*c) (joinMon m n) (scale a m p)

def times : Terms → Terms → Terms
  | nil, _ => nil
  | term c m p, q => plus (scale c m q) (times p q)

theorem valPlus (v : Env) (p q : Terms) : val v (plus p q) = val v p + val v q := by
  induction p with
  | nil => exact (zeroAdd _).symm
  | term c m p ih => rw [plus, val, ih, val, addAssoc]

theorem valScale (v : Env) (a : Int) (m : Mon) (p : Terms) :
    val v (scale a m p) = a * product v m * val v p := by
  induction p with
  | nil => exact (mulZero _).symm
  | term c n p ih =>
    rw [scale, val, ih, productJoin, val, mulAdd, mulAssoc a, mulAssoc a, mulSwap c, mulAssoc a]

theorem valTimes (v : Env) (p q : Terms) : val v (times p q) = val v p * val v q := by
  induction p with
  | nil => exact (zeroMul _).symm
  | term c m p ih => rw [times, valPlus, valScale, ih, val, addMul]
end Terms

inductive Tree where
  | leaf : Int → Tree
  | fork : Nat → Tree → Tree → Tree

namespace Tree
def val (v : Env) : Tree → Int
  | leaf c => c
  | fork i p q => v i * val v p + val v q

def single (a : Int) : Mon → Tree
  | .nil => leaf a
  | i::m => fork i (single a m) (leaf 0)

def addTerm (a : Int) : Tree → Mon → Tree
  | leaf c, .nil => leaf (a+c)
  | leaf c, i::m => fork i (single a m) (leaf c)
  | fork j p q, .nil => fork j p (addTerm a q .nil)
  | fork j p q, i::m => match Nat.beq i j with
    | true => fork j (addTerm a p m) q
    | false => fork j p (addTerm a q (i::m))

def collect : Terms → Tree
  | .nil => leaf 0
  | .term c m p => addTerm c (collect p) m

def zero : Tree → Bool
  | leaf c => decide (c = 0)
  | fork _ p q => zero p && zero q

theorem valSingle (v : Env) (a : Int) (m : Mon) :
    val v (single a m) = a * product v m := by
  induction m with
  | nil => exact (mulOne a).symm
  | cons i m ih =>
    change v i * val v (single a m) + 0 = a * (v i * product v m)
    rw [addZero, ih, mulSwap]

theorem valAddTerm (v : Env) (a : Int) (t : Tree) (m : Mon) :
    val v (addTerm a t m) = a * product v m + val v t := by
  induction t generalizing m with
  | leaf c =>
    cases m with
    | nil => rw [product, mulOne]; rfl
    | cons i m => rw [addTerm, val, val, valSingle, product, mulSwap, val]
  | fork j p q hp hq =>
    cases m with
    | nil => rw [addTerm, val, hq, val, addSwap]
    | cons i m =>
      unfold addTerm
      cases e : Nat.beq i j with
      | true =>
        have h := Nat.eq_of_beq_eq_true e
        change val v (fork j (addTerm a p m) q) = _
        rw [val, hp, h, product, mulAdd, mulSwap (v j) a, addAssoc, val]
      | false =>
        change val v (fork j p (addTerm a q (i::m))) = _
        rw [val, hq, val, addSwap]

theorem valCollect (v : Env) (p : Terms) : val v (collect p) = p.val v := by
  induction p with
  | nil => rfl
  | term c m p ih => rw [collect, valAddTerm, ih]; rfl

theorem valZero (v : Env) (t : Tree) (h : zero t = true) : val v t = 0 := by
  induction t with
  | leaf c => exact of_decide_eq_true h
  | fork i p q hp hq =>
    unfold zero at h
    cases e : zero p with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rw [val, hp e, hq h, mulZero, addZero]
end Tree

inductive Expr where
  | const : Int → Expr
  | var : Nat → Expr
  | zero
  | plus : Expr → Expr → Expr
  | neg : Expr → Expr
  | times : Expr → Expr → Expr

instance : Add Expr := ⟨.plus⟩
instance : Mul Expr := ⟨.times⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun x y => x + -y⟩
instance : OfNat Expr 0 := ⟨.zero⟩

namespace Expr
def eval (v : Env) : Expr → Int
  | const c => c
  | var i => v i
  | zero => 0
  | plus p q => eval v p + eval v q
  | neg p => -eval v p
  | times p q => eval v p * eval v q

def expand : Expr → Terms
  | const c => .term c .nil .nil
  | var i => .term 1 (i :: .nil) .nil
  | zero => .nil
  | plus p q => .plus (expand p) (expand q)
  | neg p => .scale (-1) .nil (expand p)
  | times p q => .times (expand p) (expand q)

theorem valExpand (v : Env) (e : Expr) : (expand e).val v = eval v e := by
  induction e with
  | const c =>
    change c * 1 + 0 = c
    rw [addZero, mulOne]
  | var i =>
    change 1 * (v i * 1) + 0 = v i
    rw [addZero, oneMul, mulOne]
  | zero => rfl
  | plus p q hp hq => rw [expand, Terms.valPlus, hp, hq]; rfl
  | neg p hp =>
    rw [expand, Terms.valScale, product, mulOne, negMul, oneMul, hp]; rfl
  | times p q hp hq => rw [expand, Terms.valTimes, hp, hq]; rfl

theorem identity (v : Env) (p q : Expr)
    (h : (Tree.collect (expand (p-q))).zero = true) : eval v p = eval v q := by
  have e := Tree.valZero v _ h
  rw [Tree.valCollect, valExpand] at e
  exact (inverse (eval v p) (-eval v q) e).trans (negNeg _)
end Expr

def env : List Int → Env
  | .nil, _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => env xs n

/- Constructive-helper kernel receipts. -/
#print axioms diffStep
#print axioms diffShift
#print axioms diffZero
#print axioms zeroDiff
#print axioms addComm
#print axioms addZero
#print axioms zeroAdd
#print axioms negNeg
#print axioms diffNeg
#print axioms addDiff
#print axioms negAddDiff
#print axioms parts
#print axioms moveDiff
#print axioms addAssoc
#print axioms addSwap
#print axioms negCancel
#print axioms inverse
#print axioms negSum
#print axioms mulComm
#print axioms mulZero
#print axioms zeroMul
#print axioms mulOne
#print axioms oneMul
#print axioms scaleDiff
#print axioms negScale
#print axioms diffAdd
#print axioms scaleAdd
#print axioms mulAdd
#print axioms addMul
#print axioms negMul
#print axioms mulNeg
#print axioms mulAssoc
#print axioms mulSwap
#print axioms square
#print axioms productInsert
#print axioms productJoin
#print axioms Terms.valPlus
#print axioms Terms.valScale
#print axioms Terms.valTimes
#print axioms Tree.valSingle
#print axioms Tree.valAddTerm
#print axioms Tree.valCollect
#print axioms Tree.valZero
#print axioms Expr.valExpand
#print axioms Expr.identity

end CayleyZero

set_option maxRecDepth 4096
namespace CayleyAtlas
open CayleyZero

/-- Squared integer-quaternion norm `N(q) = w^2 + x^2 + y^2 + z^2`. -/
def nq (w x y z : Int) : Int := w*w + x*x + y*y + z*z

def qmulW (w1 x1 y1 z1 w2 x2 y2 z2 : Int) : Int :=
  w1*w2 - x1*x2 - y1*y2 - z1*z2

def qmulX (w1 x1 y1 z1 w2 x2 y2 z2 : Int) : Int :=
  w1*x2 + x1*w2 + y1*z2 - z1*y2

def qmulY (w1 x1 y1 z1 w2 x2 y2 z2 : Int) : Int :=
  w1*y2 - x1*z2 + y1*w2 + z1*x2

def qmulZ (w1 x1 y1 z1 w2 x2 y2 z2 : Int) : Int :=
  w1*z2 + x1*y2 - y1*x2 + z1*w2

/-- Exact integer rotation numerator `M(q)` for `R(q) = M(q) / N(q)`. -/
def m00 (w x y z : Int) : Int := w*w + x*x - y*y - z*z
def m01 (w x y z : Int) : Int := 2*(x*y - w*z)
def m02 (w x y z : Int) : Int := 2*(x*z + w*y)
def m10 (w x y z : Int) : Int := 2*(x*y + w*z)
def m11 (w x y z : Int) : Int := w*w - x*x + y*y - z*z
def m12 (w x y z : Int) : Int := 2*(y*z - w*x)
def m20 (w x y z : Int) : Int := 2*(x*z - w*y)
def m21 (w x y z : Int) : Int := 2*(y*z + w*x)
def m22 (w x y z : Int) : Int := w*w - x*x - y*y + z*z

/-- Cleared-denominator Cayley-Rodrigues numerator `(w^2 - ||v||^2) I + 2 v v^T + 2 w [v]_x`. -/
def c00 (w x y z : Int) : Int := (w*w - (x*x + y*y + z*z)) + 2*(x*x)
def c01 (w x y z : Int) : Int := 2*(x*y) - 2*(w*z)
def c02 (w x y z : Int) : Int := 2*(x*z) + 2*(w*y)
def c10 (w x y z : Int) : Int := 2*(x*y) + 2*(w*z)
def c11 (w x y z : Int) : Int := (w*w - (x*x + y*y + z*z)) + 2*(y*y)
def c12 (w x y z : Int) : Int := 2*(y*z) - 2*(w*x)
def c20 (w x y z : Int) : Int := 2*(x*z) - 2*(w*y)
def c21 (w x y z : Int) : Int := 2*(y*z) + 2*(w*x)
def c22 (w x y z : Int) : Int := (w*w - (x*x + y*y + z*z)) + 2*(z*z)

/-- Left quaternion multiplication by `i = (0, 1, 0, 0)` (x-hinge chart map). -/
def hingeXW (w x y z : Int) : Int := qmulW 0 1 0 0 w x y z
def hingeXX (w x y z : Int) : Int := qmulX 0 1 0 0 w x y z
def hingeXY (w x y z : Int) : Int := qmulY 0 1 0 0 w x y z
def hingeXZ (w x y z : Int) : Int := qmulZ 0 1 0 0 w x y z

/-- Left quaternion multiplication by `j = (0, 0, 1, 0)` (y-hinge chart map). -/
def hingeYW (w x y z : Int) : Int := qmulW 0 0 1 0 w x y z
def hingeYX (w x y z : Int) : Int := qmulX 0 0 1 0 w x y z
def hingeYY (w x y z : Int) : Int := qmulY 0 0 1 0 w x y z
def hingeYZ (w x y z : Int) : Int := qmulZ 0 0 1 0 w x y z

/-- Left quaternion multiplication by `k = (0, 0, 0, 1)` (z-hinge chart map). -/
def hingeZW (w x y z : Int) : Int := qmulW 0 0 0 1 w x y z
def hingeZX (w x y z : Int) : Int := qmulX 0 0 0 1 w x y z
def hingeZY (w x y z : Int) : Int := qmulY 0 0 0 1 w x y z
def hingeZZ (w x y z : Int) : Int := qmulZ 0 0 0 1 w x y z

/-- Euler four-square / quaternion norm multiplicativity `N(q1 q2) = N(q1) N(q2)`. -/
theorem norm_multiplicative (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    nq (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = nq w1 x1 y1 z1 * nq w2 x2 y2 z2 := by
  dsimp only [nq, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env (((((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7)))) + ((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))))) + ((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))))) + ((((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 4) * (.var 4)) + ((.var 5) * (.var 5))) + ((.var 6) * (.var 6))) + ((.var 7) * (.var 7))))
  exact Expr.identity env _ _ rfl

#print axioms norm_multiplicative

/-- Exact squared norm of row 0 of `M(q)` equals `N(q)^2`. -/
theorem orthonormal_row0_norm (w x y z : Int) :
    m00 w x y z * m00 w x y z + m01 w x y z * m01 w x y z + m02 w x y z * m02 w x y z = nq w x y z * nq w x y z := by
  dsimp only [m00, m01, m02, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms orthonormal_row0_norm

/-- Exact squared norm of row 1 of `M(q)` equals `N(q)^2`. -/
theorem orthonormal_row1_norm (w x y z : Int) :
    m10 w x y z * m10 w x y z + m11 w x y z * m11 w x y z + m12 w x y z * m12 w x y z = nq w x y z * nq w x y z := by
  dsimp only [m10, m11, m12, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))))) + (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms orthonormal_row1_norm

/-- Exact squared norm of row 2 of `M(q)` equals `N(q)^2`. -/
theorem orthonormal_row2_norm (w x y z : Int) :
    m20 w x y z * m20 w x y z + m21 w x y z * m21 w x y z + m22 w x y z * m22 w x y z = nq w x y z * nq w x y z := by
  dsimp only [m20, m21, m22, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))) + (((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms orthonormal_row2_norm

/-- Rows 0 and 1 of `M(q)` are exactly orthogonal. -/
theorem orthogonal_rows01 (w x y z : Int) :
    m00 w x y z * m10 w x y z + m01 w x y z * m11 w x y z + m02 w x y z * m12 w x y z = 0 := by
  dsimp only [m00, m01, m02, m10, m11, m12]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))))) = Expr.eval env (.const 0)
  exact Expr.identity env _ _ rfl

#print axioms orthogonal_rows01

/-- Rows 0 and 2 of `M(q)` are exactly orthogonal. -/
theorem orthogonal_rows02 (w x y z : Int) :
    m00 w x y z * m20 w x y z + m01 w x y z * m21 w x y z + m02 w x y z * m22 w x y z = 0 := by
  dsimp only [m00, m01, m02, m20, m21, m22]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env (.const 0)
  exact Expr.identity env _ _ rfl

#print axioms orthogonal_rows02

/-- Rows 1 and 2 of `M(q)` are exactly orthogonal. -/
theorem orthogonal_rows12 (w x y z : Int) :
    m10 w x y z * m20 w x y z + m11 w x y z * m21 w x y z + m12 w x y z * m22 w x y z = 0 := by
  dsimp only [m10, m11, m12, m20, m21, m22]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) + (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env (.const 0)
  exact Expr.identity env _ _ rfl

#print axioms orthogonal_rows12

/-- Exact determinant `det(M(q)) = N(q)^3` (orientation-preserving `SO(3)` numerator). -/
theorem determinant_norm_cube (w x y z : Int) :
    m00 w x y z * (m11 w x y z * m22 w x y z - m12 w x y z * m21 w x y z) - m01 w x y z * (m10 w x y z * m22 w x y z - m12 w x y z * m20 w x y z) + m02 w x y z * (m10 w x y z * m21 w x y z - m11 w x y z * m20 w x y z) = nq w x y z * nq w x y z * nq w x y z := by
  dsimp only [m00, m01, m02, m10, m11, m12, m20, m21, m22, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) - (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))))) - (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * ((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) - (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * ((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))) - ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))))))) = Expr.eval env (((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms determinant_norm_cube

/-- Exact homomorphism entry `M(q1 q2)_{00} = (M(q1) M(q2))_{00}`. -/
theorem compose_m00 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m00 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m00 w1 x1 y1 z1 * m00 w2 x2 y2 z2 + m01 w1 x1 y1 z1 * m10 w2 x2 y2 z2 + m02 w1 x1 y1 z1 * m20 w2 x2 y2 z2 := by
  dsimp only [m00, m01, m02, m10, m20, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env (((((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7)))) + ((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))))) - ((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))))) - ((((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))))) = Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((.var 4) * (.var 4)) + ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) - ((.var 7) * (.var 7)))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 5) * (.var 6)) + ((.var 4) * (.var 7)))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 5) * (.var 7)) - ((.var 4) * (.var 6))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m00

/-- Exact homomorphism entry `M(q1 q2)_{01} = (M(q1) M(q2))_{01}`. -/
theorem compose_m01 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m01 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m00 w1 x1 y1 z1 * m01 w2 x2 y2 z2 + m01 w1 x1 y1 z1 * m11 w2 x2 y2 z2 + m02 w1 x1 y1 z1 * m21 w2 x2 y2 z2 := by
  dsimp only [m01, m00, m02, m11, m21, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5)))) - ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))))) = Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 5) * (.var 6)) - ((.var 4) * (.var 7))))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) + ((.var 6) * (.var 6))) - ((.var 7) * (.var 7))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 6) * (.var 7)) + ((.var 4) * (.var 5))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m01

/-- Exact homomorphism entry `M(q1 q2)_{02} = (M(q1) M(q2))_{02}`. -/
theorem compose_m02 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m02 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m00 w1 x1 y1 z1 * m02 w2 x2 y2 z2 + m01 w1 x1 y1 z1 * m12 w2 x2 y2 z2 + m02 w1 x1 y1 z1 * m22 w2 x2 y2 z2 := by
  dsimp only [m02, m00, m01, m12, m22, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))) + ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5)))))) = Expr.eval env ((((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 5) * (.var 7)) + ((.var 4) * (.var 6))))) + (((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 6) * (.var 7)) - ((.var 4) * (.var 5)))))) + (((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2)))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) + ((.var 7) * (.var 7)))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m02

/-- Exact homomorphism entry `M(q1 q2)_{10} = (M(q1) M(q2))_{10}`. -/
theorem compose_m10 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m10 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m10 w1 x1 y1 z1 * m00 w2 x2 y2 z2 + m11 w1 x1 y1 z1 * m10 w2 x2 y2 z2 + m12 w1 x1 y1 z1 * m20 w2 x2 y2 z2 := by
  dsimp only [m10, m11, m12, m00, m20, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5)))) + ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * (((((.var 4) * (.var 4)) + ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) - ((.var 7) * (.var 7)))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 5) * (.var 6)) + ((.var 4) * (.var 7)))))) + (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 5) * (.var 7)) - ((.var 4) * (.var 6))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m10

/-- Exact homomorphism entry `M(q1 q2)_{11} = (M(q1) M(q2))_{11}`. -/
theorem compose_m11 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m11 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m10 w1 x1 y1 z1 * m01 w2 x2 y2 z2 + m11 w1 x1 y1 z1 * m11 w2 x2 y2 z2 + m12 w1 x1 y1 z1 * m21 w2 x2 y2 z2 := by
  dsimp only [m11, m10, m12, m01, m21, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env (((((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7)))) - ((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))))) + ((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))))) - ((((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 5) * (.var 6)) - ((.var 4) * (.var 7))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) + ((.var 6) * (.var 6))) - ((.var 7) * (.var 7))))) + (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 6) * (.var 7)) + ((.var 4) * (.var 5))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m11

/-- Exact homomorphism entry `M(q1 q2)_{12} = (M(q1) M(q2))_{12}`. -/
theorem compose_m12 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m12 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m10 w1 x1 y1 z1 * m02 w2 x2 y2 z2 + m11 w1 x1 y1 z1 * m12 w2 x2 y2 z2 + m12 w1 x1 y1 z1 * m22 w2 x2 y2 z2 := by
  dsimp only [m12, m10, m11, m02, m22, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))) - ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6)))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))) * ((.const 2) * (((.var 5) * (.var 7)) + ((.var 4) * (.var 6))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))) * ((.const 2) * (((.var 6) * (.var 7)) - ((.var 4) * (.var 5)))))) + (((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) + ((.var 7) * (.var 7)))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m12

/-- Exact homomorphism entry `M(q1 q2)_{20} = (M(q1) M(q2))_{20}`. -/
theorem compose_m20 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m20 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m20 w1 x1 y1 z1 * m00 w2 x2 y2 z2 + m21 w1 x1 y1 z1 * m10 w2 x2 y2 z2 + m22 w1 x1 y1 z1 * m20 w2 x2 y2 z2 := by
  dsimp only [m20, m21, m22, m00, m10, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))) - ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5)))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))) * (((((.var 4) * (.var 4)) + ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) - ((.var 7) * (.var 7)))) + (((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 5) * (.var 6)) + ((.var 4) * (.var 7)))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * ((.const 2) * (((.var 5) * (.var 7)) - ((.var 4) * (.var 6))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m20

/-- Exact homomorphism entry `M(q1 q2)_{21} = (M(q1) M(q2))_{21}`. -/
theorem compose_m21 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m21 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m20 w1 x1 y1 z1 * m01 w2 x2 y2 z2 + m21 w1 x1 y1 z1 * m11 w2 x2 y2 z2 + m22 w1 x1 y1 z1 * m21 w2 x2 y2 z2 := by
  dsimp only [m21, m20, m22, m01, m11, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env ((.const 2) * (((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4)))) + ((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6)))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 5) * (.var 6)) - ((.var 4) * (.var 7))))) + (((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) + ((.var 6) * (.var 6))) - ((.var 7) * (.var 7))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * ((.const 2) * (((.var 6) * (.var 7)) + ((.var 4) * (.var 5))))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m21

/-- Exact homomorphism entry `M(q1 q2)_{22} = (M(q1) M(q2))_{22}`. -/
theorem compose_m22 (w1 x1 y1 z1 w2 x2 y2 z2 : Int) :
    m22 (qmulW w1 x1 y1 z1 w2 x2 y2 z2) (qmulX w1 x1 y1 z1 w2 x2 y2 z2) (qmulY w1 x1 y1 z1 w2 x2 y2 z2) (qmulZ w1 x1 y1 z1 w2 x2 y2 z2) = m20 w1 x1 y1 z1 * m02 w2 x2 y2 z2 + m21 w1 x1 y1 z1 * m12 w2 x2 y2 z2 + m22 w1 x1 y1 z1 * m22 w2 x2 y2 z2 := by
  dsimp only [m22, m20, m21, m02, m12, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w1
    | 1 => x1
    | 2 => y1
    | 3 => z1
    | 4 => w2
    | 5 => x2
    | 6 => y2
    | 7 => z2
    | _ => 0
  change Expr.eval env (((((((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7))) * (((((.var 0) * (.var 4)) - ((.var 1) * (.var 5))) - ((.var 2) * (.var 6))) - ((.var 3) * (.var 7)))) - ((((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))) * (((((.var 0) * (.var 5)) + ((.var 1) * (.var 4))) + ((.var 2) * (.var 7))) - ((.var 3) * (.var 6))))) - ((((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))) * (((((.var 0) * (.var 6)) - ((.var 1) * (.var 7))) + ((.var 2) * (.var 4))) + ((.var 3) * (.var 5))))) + ((((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))) * (((((.var 0) * (.var 7)) + ((.var 1) * (.var 6))) - ((.var 2) * (.var 5))) + ((.var 3) * (.var 4))))) = Expr.eval env (((((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))) * ((.const 2) * (((.var 5) * (.var 7)) + ((.var 4) * (.var 6))))) + (((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))) * ((.const 2) * (((.var 6) * (.var 7)) - ((.var 4) * (.var 5)))))) + ((((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (((((.var 4) * (.var 4)) - ((.var 5) * (.var 5))) - ((.var 6) * (.var 6))) + ((.var 7) * (.var 7)))))
  exact Expr.identity env _ _ rfl

#print axioms compose_m22

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (0,0). -/
theorem cayley_rodrigues_equiv_m00 (w x y z : Int) :
    c00 w x y z = m00 w x y z := by
  dsimp only [c00, m00]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) - ((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) + ((.const 2) * ((.var 1) * (.var 1)))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m00

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (0,1). -/
theorem cayley_rodrigues_equiv_m01 (w x y z : Int) :
    c01 w x y z = m01 w x y z := by
  dsimp only [c01, m01]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 1) * (.var 2))) - ((.const 2) * ((.var 0) * (.var 3)))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m01

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (0,2). -/
theorem cayley_rodrigues_equiv_m02 (w x y z : Int) :
    c02 w x y z = m02 w x y z := by
  dsimp only [c02, m02]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 1) * (.var 3))) + ((.const 2) * ((.var 0) * (.var 2)))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m02

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (1,0). -/
theorem cayley_rodrigues_equiv_m10 (w x y z : Int) :
    c10 w x y z = m10 w x y z := by
  dsimp only [c10, m10]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 1) * (.var 2))) + ((.const 2) * ((.var 0) * (.var 3)))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m10

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (1,1). -/
theorem cayley_rodrigues_equiv_m11 (w x y z : Int) :
    c11 w x y z = m11 w x y z := by
  dsimp only [c11, m11]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) - ((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) + ((.const 2) * ((.var 2) * (.var 2)))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m11

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (1,2). -/
theorem cayley_rodrigues_equiv_m12 (w x y z : Int) :
    c12 w x y z = m12 w x y z := by
  dsimp only [c12, m12]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 2) * (.var 3))) - ((.const 2) * ((.var 0) * (.var 1)))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m12

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (2,0). -/
theorem cayley_rodrigues_equiv_m20 (w x y z : Int) :
    c20 w x y z = m20 w x y z := by
  dsimp only [c20, m20]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 1) * (.var 3))) - ((.const 2) * ((.var 0) * (.var 2)))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m20

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (2,1). -/
theorem cayley_rodrigues_equiv_m21 (w x y z : Int) :
    c21 w x y z = m21 w x y z := by
  dsimp only [c21, m21]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((.var 2) * (.var 3))) + ((.const 2) * ((.var 0) * (.var 1)))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m21

/-- Cleared Cayley-Rodrigues formula matches quaternion rotation numerator at entry (2,2). -/
theorem cayley_rodrigues_equiv_m22 (w x y z : Int) :
    c22 w x y z = m22 w x y z := by
  dsimp only [c22, m22]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) - ((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) + ((.const 2) * ((.var 3) * (.var 3)))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_rodrigues_equiv_m22

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{00} = N(q) (w I + [v]_x)_{00}`. -/
theorem cayley_transform_eq_m00 (w x y z : Int) :
    w * m00 w x y z + z * m10 w x y z + (-y) * m20 w x y z = nq w x y z * w := by
  dsimp only [m00, m10, m20, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))) + ((.var 3) * ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))))) + ((-(.var 2)) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 0))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m00

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{01} = N(q) (w I + [v]_x)_{01}`. -/
theorem cayley_transform_eq_m01 (w x y z : Int) :
    w * m01 w x y z + z * m11 w x y z + (-y) * m21 w x y z = nq w x y z * (-z) := by
  dsimp only [m01, m11, m21, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))) + ((.var 3) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))))) + ((-(.var 2)) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (-(.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m01

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{02} = N(q) (w I + [v]_x)_{02}`. -/
theorem cayley_transform_eq_m02 (w x y z : Int) :
    w * m02 w x y z + z * m12 w x y z + (-y) * m22 w x y z = nq w x y z * y := by
  dsimp only [m02, m12, m22, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 0) * ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))) + ((.var 3) * ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))))) + ((-(.var 2)) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 2))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m02

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{10} = N(q) (w I + [v]_x)_{10}`. -/
theorem cayley_transform_eq_m10 (w x y z : Int) :
    (-z) * m00 w x y z + w * m10 w x y z + x * m20 w x y z = nq w x y z * z := by
  dsimp only [m00, m10, m20, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((-(.var 3)) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))) + ((.var 0) * ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))))) + ((.var 1) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 3))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m10

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{11} = N(q) (w I + [v]_x)_{11}`. -/
theorem cayley_transform_eq_m11 (w x y z : Int) :
    (-z) * m01 w x y z + w * m11 w x y z + x * m21 w x y z = nq w x y z * w := by
  dsimp only [m01, m11, m21, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((-(.var 3)) * ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))) + ((.var 0) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))))) + ((.var 1) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 0))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m11

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{12} = N(q) (w I + [v]_x)_{12}`. -/
theorem cayley_transform_eq_m12 (w x y z : Int) :
    (-z) * m02 w x y z + w * m12 w x y z + x * m22 w x y z = nq w x y z * (-x) := by
  dsimp only [m02, m12, m22, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((-(.var 3)) * ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))) + ((.var 0) * ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))))) + ((.var 1) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (-(.var 1)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m12

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{20} = N(q) (w I + [v]_x)_{20}`. -/
theorem cayley_transform_eq_m20 (w x y z : Int) :
    y * m00 w x y z + (-x) * m10 w x y z + w * m20 w x y z = nq w x y z * (-y) := by
  dsimp only [m00, m10, m20, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 2) * (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))) + ((-(.var 1)) * ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3)))))) + ((.var 0) * ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (-(.var 2)))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m20

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{21} = N(q) (w I + [v]_x)_{21}`. -/
theorem cayley_transform_eq_m21 (w x y z : Int) :
    y * m01 w x y z + (-x) * m11 w x y z + w * m21 w x y z = nq w x y z * x := by
  dsimp only [m01, m11, m21, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 2) * ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))) + ((-(.var 1)) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3))))) + ((.var 0) * ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1)))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 1))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m21

/-- Cleared Cayley transform defining equation `((w I - [v]_x) M(q))_{22} = N(q) (w I + [v]_x)_{22}`. -/
theorem cayley_transform_eq_m22 (w x y z : Int) :
    y * m02 w x y z + (-x) * m12 w x y z + w * m22 w x y z = nq w x y z * w := by
  dsimp only [m02, m12, m22, nq]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((.var 2) * ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))) + ((-(.var 1)) * ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1)))))) + ((.var 0) * (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) = Expr.eval env ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) * (.var 0))
  exact Expr.identity env _ _ rfl

#print axioms cayley_transform_eq_m22

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (0,0): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{00} = M(q)_{00}`. -/
theorem hinge_x_chart_equiv_m00 (w x y z : Int) :
    c00 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = m00 w x y z := by
  dsimp only [c00, m00, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m00

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (0,1): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{01} = M(q)_{01}`. -/
theorem hinge_x_chart_equiv_m01 (w x y z : Int) :
    c01 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = m01 w x y z := by
  dsimp only [c01, m01, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0)))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m01

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (0,2): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{02} = M(q)_{02}`. -/
theorem hinge_x_chart_equiv_m02 (w x y z : Int) :
    c02 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = m02 w x y z := by
  dsimp only [c02, m02, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1)))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m02

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (1,0): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{10} = M(q)_{10}`. -/
theorem hinge_x_chart_equiv_m10 (w x y z : Int) :
    -(c10 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m10 w x y z := by
  dsimp only [c10, m10, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m10

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (1,1): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{11} = M(q)_{11}`. -/
theorem hinge_x_chart_equiv_m11 (w x y z : Int) :
    -(c11 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m11 w x y z := by
  dsimp only [c11, m11, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m11

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (1,2): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{12} = M(q)_{12}`. -/
theorem hinge_x_chart_equiv_m12 (w x y z : Int) :
    -(c12 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m12 w x y z := by
  dsimp only [c12, m12, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m12

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (2,0): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{20} = M(q)_{20}`. -/
theorem hinge_x_chart_equiv_m20 (w x y z : Int) :
    -(c20 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m20 w x y z := by
  dsimp only [c20, m20, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m20

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (2,1): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{21} = M(q)_{21}`. -/
theorem hinge_x_chart_equiv_m21 (w x y z : Int) :
    -(c21 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m21 w x y z := by
  dsimp only [c21, m21, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m21

/-- Chart equivalence for `i = (0,1,0,0)` with `D_x = diag(1,-1,-1)` at entry (2,2): `(D_x = diag(1,-1,-1) * C(i = (0,1,0,0) * q))_{22} = M(q)_{22}`. -/
theorem hinge_x_chart_equiv_m22 (w x y z : Int) :
    -(c22 (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z)) = m22 w x y z := by
  dsimp only [c22, m22, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_chart_equiv_m22

/-- Squared quaternion norm invariance under `i = (0,1,0,0)` chart hinge. -/
theorem hinge_x_norm_invariant (w x y z : Int) :
    nq (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = nq w x y z := by
  dsimp only [nq, hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) + ((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))) + ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_norm_invariant

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (0,0): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{00} = M(q)_{00}`. -/
theorem hinge_y_chart_equiv_m00 (w x y z : Int) :
    -(c00 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m00 w x y z := by
  dsimp only [c00, m00, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m00

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (0,1): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{01} = M(q)_{01}`. -/
theorem hinge_y_chart_equiv_m01 (w x y z : Int) :
    -(c01 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m01 w x y z := by
  dsimp only [c01, m01, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m01

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (0,2): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{02} = M(q)_{02}`. -/
theorem hinge_y_chart_equiv_m02 (w x y z : Int) :
    -(c02 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m02 w x y z := by
  dsimp only [c02, m02, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m02

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (1,0): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{10} = M(q)_{10}`. -/
theorem hinge_y_chart_equiv_m10 (w x y z : Int) :
    c10 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z) = m10 w x y z := by
  dsimp only [c10, m10, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0)))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m10

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (1,1): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{11} = M(q)_{11}`. -/
theorem hinge_y_chart_equiv_m11 (w x y z : Int) :
    c11 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z) = m11 w x y z := by
  dsimp only [c11, m11, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1)))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m11

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (1,2): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{12} = M(q)_{12}`. -/
theorem hinge_y_chart_equiv_m12 (w x y z : Int) :
    c12 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z) = m12 w x y z := by
  dsimp only [c12, m12, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2)))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m12

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (2,0): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{20} = M(q)_{20}`. -/
theorem hinge_y_chart_equiv_m20 (w x y z : Int) :
    -(c20 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m20 w x y z := by
  dsimp only [c20, m20, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m20

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (2,1): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{21} = M(q)_{21}`. -/
theorem hinge_y_chart_equiv_m21 (w x y z : Int) :
    -(c21 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m21 w x y z := by
  dsimp only [c21, m21, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m21

/-- Chart equivalence for `j = (0,0,1,0)` with `D_y = diag(-1,1,-1)` at entry (2,2): `(D_y = diag(-1,1,-1) * C(j = (0,0,1,0) * q))_{22} = M(q)_{22}`. -/
theorem hinge_y_chart_equiv_m22 (w x y z : Int) :
    -(c22 (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z)) = m22 w x y z := by
  dsimp only [c22, m22, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_chart_equiv_m22

/-- Squared quaternion norm invariance under `j = (0,0,1,0)` chart hinge. -/
theorem hinge_y_norm_invariant (w x y z : Int) :
    nq (hingeYW w x y z) (hingeYX w x y z) (hingeYY w x y z) (hingeYZ w x y z) = nq w x y z := by
  dsimp only [nq, hingeYW, hingeYX, hingeYY, hingeYZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 1) * (.var 2))) - ((.const 0) * (.var 3)))) + ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 3))) - ((.const 0) * (.var 2))))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 1) * (.var 1))) + ((.const 0) * (.var 0))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_y_norm_invariant

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (0,0): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{00} = M(q)_{00}`. -/
theorem hinge_z_chart_equiv_m00 (w x y z : Int) :
    -(c00 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m00 w x y z := by
  dsimp only [c00, m00, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m00

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (0,1): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{01} = M(q)_{01}`. -/
theorem hinge_z_chart_equiv_m01 (w x y z : Int) :
    -(c01 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m01 w x y z := by
  dsimp only [c01, m01, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m01

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (0,2): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{02} = M(q)_{02}`. -/
theorem hinge_z_chart_equiv_m02 (w x y z : Int) :
    -(c02 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m02 w x y z := by
  dsimp only [c02, m02, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m02

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (1,0): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{10} = M(q)_{10}`. -/
theorem hinge_z_chart_equiv_m10 (w x y z : Int) :
    -(c10 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m10 w x y z := by
  dsimp only [c10, m10, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m10

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (1,1): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{11} = M(q)_{11}`. -/
theorem hinge_z_chart_equiv_m11 (w x y z : Int) :
    -(c11 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m11 w x y z := by
  dsimp only [c11, m11, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m11

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (1,2): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{12} = M(q)_{12}`. -/
theorem hinge_z_chart_equiv_m12 (w x y z : Int) :
    -(c12 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z)) = m12 w x y z := by
  dsimp only [c12, m12, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (-(((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m12

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (2,0): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{20} = M(q)_{20}`. -/
theorem hinge_z_chart_equiv_m20 (w x y z : Int) :
    c20 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z) = m20 w x y z := by
  dsimp only [c20, m20, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))) - ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1)))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m20

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (2,1): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{21} = M(q)_{21}`. -/
theorem hinge_z_chart_equiv_m21 (w x y z : Int) :
    c21 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z) = m21 w x y z := by
  dsimp only [c21, m21, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((.const 2) * ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))) + ((.const 2) * ((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2)))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m21

/-- Chart equivalence for `k = (0,0,0,1)` with `D_z = diag(-1,-1,1)` at entry (2,2): `(D_z = diag(-1,-1,1) * C(k = (0,0,0,1) * q))_{22} = M(q)_{22}`. -/
theorem hinge_z_chart_equiv_m22 (w x y z : Int) :
    c22 (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z) = m22 w x y z := by
  dsimp only [c22, m22, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3)))) - ((((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0)))))) + ((.const 2) * ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0)))))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_chart_equiv_m22

/-- Squared quaternion norm invariance under `k = (0,0,0,1)` chart hinge. -/
theorem hinge_z_norm_invariant (w x y z : Int) :
    nq (hingeZW w x y z) (hingeZX w x y z) (hingeZY w x y z) (hingeZZ w x y z) = nq w x y z := by
  dsimp only [nq, hingeZW, hingeZX, hingeZY, hingeZZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 0) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 1) * (.var 3)))) + ((((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 1) * (.var 2))))) + ((((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 0) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 1) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 0) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 1) * (.var 0))))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms hinge_z_norm_invariant

/-- Double x-hinge returns `-q` on component `w` (`i * (i * q) = -q`). -/
theorem hinge_x_involution_w (w x y z : Int) :
    hingeXW (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = -w := by
  dsimp only [hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 0) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) - ((.const 1) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))) - ((.const 0) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) - ((.const 0) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) = Expr.eval env (-(.var 0))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_involution_w

/-- Double x-hinge returns `-q` on component `x` (`i * (i * q) = -q`). -/
theorem hinge_x_involution_x (w x y z : Int) :
    hingeXX (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = -x := by
  dsimp only [hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 0) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))) + ((.const 1) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))))) + ((.const 0) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) - ((.const 0) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) = Expr.eval env (-(.var 1))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_involution_x

/-- Double x-hinge returns `-q` on component `y` (`i * (i * q) = -q`). -/
theorem hinge_x_involution_y (w x y z : Int) :
    hingeXY (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = -y := by
  dsimp only [hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 0) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1)))) - ((.const 1) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))) + ((.const 0) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))))) + ((.const 0) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))) = Expr.eval env (-(.var 2))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_involution_y

/-- Double x-hinge returns `-q` on component `z` (`i * (i * q) = -q`). -/
theorem hinge_x_involution_z (w x y z : Int) :
    hingeXZ (hingeXW w x y z) (hingeXX w x y z) (hingeXY w x y z) (hingeXZ w x y z) = -z := by
  dsimp only [hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((.const 0) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0)))) + ((.const 1) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) - ((.const 0) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))))) + ((.const 0) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))))) = Expr.eval env (-(.var 3))
  exact Expr.identity env _ _ rfl

#print axioms hinge_x_involution_z

/-- Double-cover sign invariance `M(-q)_{00} = M(q)_{00}`. -/
theorem sign_invariant_m00 (w x y z : Int) :
    m00 (-w) (-x) (-y) (-z) = m00 w x y z := by
  dsimp only [m00]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((-(.var 0)) * (-(.var 0))) + ((-(.var 1)) * (-(.var 1)))) - ((-(.var 2)) * (-(.var 2)))) - ((-(.var 3)) * (-(.var 3)))) = Expr.eval env (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m00

/-- Double-cover sign invariance `M(-q)_{01} = M(q)_{01}`. -/
theorem sign_invariant_m01 (w x y z : Int) :
    m01 (-w) (-x) (-y) (-z) = m01 w x y z := by
  dsimp only [m01]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 1)) * (-(.var 2))) - ((-(.var 0)) * (-(.var 3))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) - ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m01

/-- Double-cover sign invariance `M(-q)_{02} = M(q)_{02}`. -/
theorem sign_invariant_m02 (w x y z : Int) :
    m02 (-w) (-x) (-y) (-z) = m02 w x y z := by
  dsimp only [m02]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 1)) * (-(.var 3))) + ((-(.var 0)) * (-(.var 2))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) + ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m02

/-- Double-cover sign invariance `M(-q)_{10} = M(q)_{10}`. -/
theorem sign_invariant_m10 (w x y z : Int) :
    m10 (-w) (-x) (-y) (-z) = m10 w x y z := by
  dsimp only [m10]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 1)) * (-(.var 2))) + ((-(.var 0)) * (-(.var 3))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 2)) + ((.var 0) * (.var 3))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m10

/-- Double-cover sign invariance `M(-q)_{11} = M(q)_{11}`. -/
theorem sign_invariant_m11 (w x y z : Int) :
    m11 (-w) (-x) (-y) (-z) = m11 w x y z := by
  dsimp only [m11]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((-(.var 0)) * (-(.var 0))) - ((-(.var 1)) * (-(.var 1)))) + ((-(.var 2)) * (-(.var 2)))) - ((-(.var 3)) * (-(.var 3)))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) - ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m11

/-- Double-cover sign invariance `M(-q)_{12} = M(q)_{12}`. -/
theorem sign_invariant_m12 (w x y z : Int) :
    m12 (-w) (-x) (-y) (-z) = m12 w x y z := by
  dsimp only [m12]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 2)) * (-(.var 3))) - ((-(.var 0)) * (-(.var 1))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) - ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m12

/-- Double-cover sign invariance `M(-q)_{20} = M(q)_{20}`. -/
theorem sign_invariant_m20 (w x y z : Int) :
    m20 (-w) (-x) (-y) (-z) = m20 w x y z := by
  dsimp only [m20]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 1)) * (-(.var 3))) - ((-(.var 0)) * (-(.var 2))))) = Expr.eval env ((.const 2) * (((.var 1) * (.var 3)) - ((.var 0) * (.var 2))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m20

/-- Double-cover sign invariance `M(-q)_{21} = M(q)_{21}`. -/
theorem sign_invariant_m21 (w x y z : Int) :
    m21 (-w) (-x) (-y) (-z) = m21 w x y z := by
  dsimp only [m21]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env ((.const 2) * (((-(.var 2)) * (-(.var 3))) + ((-(.var 0)) * (-(.var 1))))) = Expr.eval env ((.const 2) * (((.var 2) * (.var 3)) + ((.var 0) * (.var 1))))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m21

/-- Double-cover sign invariance `M(-q)_{22} = M(q)_{22}`. -/
theorem sign_invariant_m22 (w x y z : Int) :
    m22 (-w) (-x) (-y) (-z) = m22 w x y z := by
  dsimp only [m22]
  let env : Nat → Int := fun
    | 0 => w
    | 1 => x
    | 2 => y
    | 3 => z
    | _ => 0
  change Expr.eval env (((((-(.var 0)) * (-(.var 0))) - ((-(.var 1)) * (-(.var 1)))) - ((-(.var 2)) * (-(.var 2)))) + ((-(.var 3)) * (-(.var 3)))) = Expr.eval env (((((.var 0) * (.var 0)) - ((.var 1) * (.var 1))) - ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms sign_invariant_m22


/-! ## Constructive order layer, universal four-chart cover, and hysteresis safety -/

theorem add_neg_self_z (x : Int) : x + (-x) = 0 := by
  rw [addComm, negCancel]

#print axioms add_neg_self_z

theorem add_cancel_self_right (a d : Int) : (a + d) - a = d := by
  rw [Int.sub_eq_add_neg]
  calc
    a + d + -a = a + -a + d := by
      rw [addAssoc a d (-a), addComm d (-a), ← addAssoc a (-a) d]
    _ = 0 + d := by rw [add_neg_self_z]
    _ = d := zeroAdd d

#print axioms add_cancel_self_right

theorem le_of_add_eq {a b d : Int} (h : a + d = b) (hd : Int.NonNeg d) : a ≤ b := by
  change Int.NonNeg (b - a)
  rw [← h, add_cancel_self_right]
  exact hd

#print axioms le_of_add_eq

theorem nn_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a+b) := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m+n)

#print axioms nn_add

theorem nn_scale2 {a : Int} (ha : Int.NonNeg a) : Int.NonNeg (2*a) := by
  cases ha with
  | mk n => exact Int.NonNeg.mk (2*n)

#print axioms nn_scale2

theorem not_nn_neg_of_pos {n : Int} (h : 0 < n) : ¬ Int.NonNeg (-n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => cases h
    | succ k =>
      intro hn
      cases hn
  | negSucc k => cases h

#print axioms not_nn_neg_of_pos

def maxNat (a b : Nat) : Nat := if Nat.ble b a then a else b

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases hb : Nat.ble b a with
  | true => exact Nat.le_refl a
  | false =>
    cases Nat.le_total a b with
    | inl h => exact h
    | inr h =>
      have ht : Nat.ble b a = true := Nat.ble_eq_true_of_le h
      rw [hb] at ht
      cases ht

#print axioms le_maxNat_left

theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases hb : Nat.ble b a with
  | true => exact Nat.le_of_ble_eq_true hb
  | false => exact Nat.le_refl b

#print axioms le_maxNat_right

theorem maxNat_eq_or (a b : Nat) : maxNat a b = a ∨ maxNat a b = b := by
  unfold maxNat
  cases Nat.ble b a with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

#print axioms maxNat_eq_or

theorem nat_four_succ (m : Nat) : 4*m = 3*m+m := Nat.succ_mul 3 m

#print axioms nat_four_succ

theorem nat_four_mul_expand (m : Nat) : 4*m = (m+m)+(m+m) := by
  rw [nat_four_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
  rw [Nat.zero_mul, Nat.zero_add]
  exact Nat.add_assoc (m+m) m m

#print axioms nat_four_mul_expand

def maxNat4 (a b c d : Nat) := maxNat (maxNat a b) (maxNat c d)

theorem pigeonhole4_nat (a b c d : Nat) : a+b+c+d ≤ 4*maxNat4 a b c d := by
  let m := maxNat4 a b c d
  have ha : a ≤ m := Nat.le_trans (le_maxNat_left a b) (le_maxNat_left (maxNat a b) (maxNat c d))
  have hb : b ≤ m := Nat.le_trans (le_maxNat_right a b) (le_maxNat_left (maxNat a b) (maxNat c d))
  have hc : c ≤ m := Nat.le_trans (le_maxNat_left c d) (le_maxNat_right (maxNat a b) (maxNat c d))
  have hd : d ≤ m := Nat.le_trans (le_maxNat_right c d) (le_maxNat_right (maxNat a b) (maxNat c d))
  have hab : a+b ≤ m+m := Nat.add_le_add ha hb
  have hcd : c+d ≤ m+m := Nat.add_le_add hc hd
  have hsum : (a+b)+(c+d) ≤ (m+m)+(m+m) := Nat.add_le_add hab hcd
  rw [nat_four_mul_expand, Nat.add_assoc (a+b) c d]
  exact hsum

#print axioms pigeonhole4_nat

def maxSqNat4 (w x y z : Int) : Nat :=
  maxNat4 (w.natAbs*w.natAbs) (x.natAbs*x.natAbs) (y.natAbs*y.natAbs) (z.natAbs*z.natAbs)

/-- Four-chart quaternion pigeonhole: one of the four squared quaternion
components is at least one quarter of the squared norm. -/
theorem four_chart_pigeonhole (w x y z : Int) :
    nq w x y z ≤ 4 * Int.ofNat (maxSqNat4 w x y z) := by
  have hp := pigeonhole4_nat (w.natAbs*w.natAbs) (x.natAbs*x.natAbs) (y.natAbs*y.natAbs) (z.natAbs*z.natAbs)
  obtain ⟨d, hd⟩ := Nat.le.dest hp
  have hcast : Int.ofNat (w.natAbs*w.natAbs) + Int.ofNat (x.natAbs*x.natAbs) + Int.ofNat (y.natAbs*y.natAbs) + Int.ofNat (z.natAbs*z.natAbs) + Int.ofNat d =
      4 * Int.ofNat (maxNat4 (w.natAbs*w.natAbs) (x.natAbs*x.natAbs) (y.natAbs*y.natAbs) (z.natAbs*z.natAbs)) := by
    exact congrArg Int.ofNat hd
  rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hcast
  rw [Int.natAbs_mul_self, Int.natAbs_mul_self, Int.natAbs_mul_self, Int.natAbs_mul_self] at hcast
  exact le_of_add_eq hcast (Int.NonNeg.mk d)

#print axioms four_chart_pigeonhole

/-- If a positive integer is bounded by `4 * k` for a natural `k`, then `0 < k`. -/
theorem pos_of_four_mul_ge_pos {n : Int} {k : Nat} (hn : 0 < n) (hle : n ≤ 4 * Int.ofNat k) :
    0 < Int.ofNat k := by
  cases k with
  | zero =>
    have h0 : (4 : Int) * Int.ofNat 0 = 0 := rfl
    rw [h0] at hle
    have hneg : Int.NonNeg (-n) := by
      change Int.NonNeg (0 - n) at hle
      rw [Int.sub_eq_add_neg, zeroAdd] at hle
      exact hle
    exact False.elim (not_nn_neg_of_pos hn hneg)
  | succ k =>
    refine le_of_add_eq ?_ (Int.NonNeg.mk k)
    change Int.ofNat (1 + k) = Int.ofNat (k + 1)
    rw [Nat.add_comm]

#print axioms pos_of_four_mul_ge_pos

/-- In the primary chart, `x^2 + y^2 + z^2 <= w^2` implies `N(q) <= 2 w^2`,
so the Cayley condition factor `1 + ||u_0||^2` is at most `2`. -/
theorem chart0_condition_number_bound (w x y z : Int)
    (h : (((x * x) + (y * y)) + (z * z)) ≤ (w * w)) :
    nq w x y z ≤ 2*(w*w) := by
  have e : (((w * w) - (((x * x) + (y * y)) + (z * z)))) = ((2 * (w * w)) - ((((w * w) + (x * x)) + (y * y)) + (z * z))) := by
    let env : Nat → Int := fun
      | 0 => w
      | 1 => x
      | 2 => y
      | 3 => z
      | _ => 0
    change Expr.eval env (((.var 0) * (.var 0)) - ((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) =
      Expr.eval env (((.const 2) * ((.var 0) * (.var 0))) - (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
    exact Expr.identity env _ _ rfl
  change Int.NonNeg ((2*(w*w)) - ((((w*w)+(x*x))+(y*y))+(z*z)))
  rw [← e]
  exact h

#print axioms chart0_condition_number_bound

/-- Cleared integer form of the universal chart denominator bound: if the selected
component satisfies `N(q) <= 4 a^2`, then the squared Rodrigues numerator is at most
`3 a^2`, i.e., `||u||^2 <= 3` in exact rational coordinates. -/
theorem chart_rodrigues_norm_bound3 (a x y z : Int)
    (h : nq a x y z ≤ 4*(a*a)) :
    (((x * x) + (y * y)) + (z * z)) ≤ 3*(a*a) := by
  have e : ((4 * (a * a)) - ((((a * a) + (x * x)) + (y * y)) + (z * z))) =
      ((3 * (a * a)) - (((x * x) + (y * y)) + (z * z))) := by
    let env : Nat → Int := fun
      | 0 => a
      | 1 => x
      | 2 => y
      | 3 => z
      | _ => 0
    change Expr.eval env (((.const 4) * ((.var 0) * (.var 0))) - (((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3)))) =
      Expr.eval env (((.const 3) * ((.var 0) * (.var 0))) - ((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))
    exact Expr.identity env _ _ rfl
  change Int.NonNeg (3*(a*a) - (((x*x)+(y*y))+(z*z)))
  rw [← e]
  exact h

#print axioms chart_rodrigues_norm_bound3

/-- Permutation invariance of `nq` when rotating components for the x-, y-, and z-charts. -/
theorem nq_perm_x (w x y z : Int) : nq w x y z = nq x w y z := by
  dsimp only [nq]
  let env : Nat → Int := fun | 0 => w | 1 => x | 2 => y | 3 => z | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2)) + ((.var 3) * (.var 3))) =
    Expr.eval env ((((.var 1) * (.var 1)) + ((.var 0) * (.var 0))) + ((.var 2) * (.var 2)) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms nq_perm_x

theorem nq_perm_y (w x y z : Int) : nq w x y z = nq y w x z := by
  dsimp only [nq]
  let env : Nat → Int := fun | 0 => w | 1 => x | 2 => y | 3 => z | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2)) + ((.var 3) * (.var 3))) =
    Expr.eval env ((((.var 2) * (.var 2)) + ((.var 0) * (.var 0))) + ((.var 1) * (.var 1)) + ((.var 3) * (.var 3)))
  exact Expr.identity env _ _ rfl

#print axioms nq_perm_y

theorem nq_perm_z (w x y z : Int) : nq w x y z = nq z w x y := by
  dsimp only [nq]
  let env : Nat → Int := fun | 0 => w | 1 => x | 2 => y | 3 => z | _ => 0
  change Expr.eval env ((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2)) + ((.var 3) * (.var 3))) =
    Expr.eval env ((((.var 3) * (.var 3)) + ((.var 0) * (.var 0))) + ((.var 1) * (.var 1)) + ((.var 2) * (.var 2)))
  exact Expr.identity env _ _ rfl

#print axioms nq_perm_z

/-- Universal four-chart cover of `SO(3)`: for every nonzero integer quaternion
`(w, x, y, z)`, at least one of the four charts (`id`, `i`, `j`, `k`) has a
strictly positive squared scalar denominator and cleared Rodrigues norm at most `3`. -/
theorem four_chart_universal_cover (w x y z : Int) (hn : 0 < nq w x y z) :
    (0 < w*w ∧ x*x + y*y + z*z ≤ 3*(w*w)) ∨
    (0 < x*x ∧ w*w + y*y + z*z ≤ 3*(x*x)) ∨
    (0 < y*y ∧ w*w + x*x + z*z ≤ 3*(y*y)) ∨
    (0 < z*z ∧ w*w + x*x + y*y ≤ 3*(z*z)) := by
  have hp := four_chart_pigeonhole w x y z
  have hpos := pos_of_four_mul_ge_pos hn hp
  unfold maxSqNat4 maxNat4 at hp hpos
  cases maxNat_eq_or (maxNat (w.natAbs*w.natAbs) (x.natAbs*x.natAbs)) (maxNat (y.natAbs*y.natAbs) (z.natAbs*z.natAbs)) with
  | inl hab =>
    rw [hab] at hp hpos
    cases maxNat_eq_or (w.natAbs*w.natAbs) (x.natAbs*x.natAbs) with
    | inl hw =>
      rw [hw, Int.ofNat_eq_natCast, Int.natAbs_mul_self] at hp hpos
      exact Or.inl ⟨hpos, chart_rodrigues_norm_bound3 w x y z hp⟩
    | inr hx =>
      rw [hx, Int.ofNat_eq_natCast, Int.natAbs_mul_self] at hp hpos
      rw [nq_perm_x] at hp
      exact Or.inr (Or.inl ⟨hpos, chart_rodrigues_norm_bound3 x w y z hp⟩)
  | inr hcd =>
    rw [hcd] at hp hpos
    cases maxNat_eq_or (y.natAbs*y.natAbs) (z.natAbs*z.natAbs) with
    | inl hy =>
      rw [hy, Int.ofNat_eq_natCast, Int.natAbs_mul_self] at hp hpos
      rw [nq_perm_y] at hp
      exact Or.inr (Or.inr (Or.inl ⟨hpos, chart_rodrigues_norm_bound3 y w x z hp⟩))
    | inr hz =>
      rw [hz, Int.ofNat_eq_natCast, Int.natAbs_mul_self] at hp hpos
      rw [nq_perm_z] at hp
      exact Or.inr (Or.inr (Or.inr ⟨hpos, chart_rodrigues_norm_bound3 z w x y hp⟩))

#print axioms four_chart_universal_cover

/-- Inside the primary chart active band `N(q) < 2 w^2`, the primary denominator
cannot vanish (`0 < w^2`) and the cleared Rodrigues norm satisfies `||u_0||^2 < 1`. -/
theorem chart0_active_nonsingular (w x y z : Int)
    (hn : 0 < nq w x y z)
    (hlt : nq w x y z < 2*(w*w)) :
    0 < w*w ∧ (x*x + y*y + z*z) < w*w := by
  have h1 : Int.NonNeg (2*(w*w) - (nq w x y z + 1)) := hlt
  have h2 : Int.NonNeg (nq w x y z - 1) := hn
  have hsum := nn_add h1 h2
  have ew : (2*(w*w) - (nq w x y z + 1)) + (nq w x y z - 1) = 2*(w*w - 1) := by
    let env : Nat → Int := fun | 0 => w | 4 => nq w x y z | _ => 0
    change Expr.eval env (((.const 2) * ((.var 0) * (.var 0))) - ((.var 4) + (.const 1)) + ((.var 4) - (.const 1))) =
      Expr.eval env ((.const 2) * (((.var 0) * (.var 0)) - (.const 1)))
    exact Expr.identity env _ _ rfl
  rw [ew] at hsum
  have hwpos : 0 < w*w := by
    have hnn : Int.NonNeg (w*w - 1) := by
      cases hq : (w*w - 1) with
      | ofNat k => exact Int.NonNeg.mk k
      | negSucc k =>
        rw [hq] at hsum
        cases hsum
    exact hnn
  have hrod : (x*x + y*y + z*z) < w*w := by
    change Int.NonNeg (w*w - ((x*x + y*y + z*z) + 1))
    have er : 2*(w*w) - (nq w x y z + 1) = w*w - ((x*x + y*y + z*z) + 1) := by
      dsimp only [nq]
      let env : Nat → Int := fun | 0 => w | 1 => x | 2 => y | 3 => z | _ => 0
      change Expr.eval env (((.const 2) * ((.var 0) * (.var 0))) - ((((((.var 0) * (.var 0)) + ((.var 1) * (.var 1))) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) + (.const 1))) =
        Expr.eval env (((.var 0) * (.var 0)) - (((((.var 1) * (.var 1)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))) + (.const 1)))
      exact Expr.identity env _ _ rfl
    rw [← er]
    exact h1
  exact ⟨hwpos, hrod⟩

#print axioms chart0_active_nonsingular

/-- Exact antipodal contraction under the x-hinge: whenever `4 (w^2 + y^2 + z^2) <= x^2`,
the hinged quaternion `i * q = (-x, w, -z, y)` has cleared Rodrigues squared norm at most `1/4`. -/
theorem hinge_x_antipodal_contraction (w x y z : Int)
    (h : 4 * (w*w + y*y + z*z) ≤ x*x) :
    4 * (hingeXX w x y z * hingeXX w x y z + hingeXY w x y z * hingeXY w x y z + hingeXZ w x y z * hingeXZ w x y z) ≤
      hingeXW w x y z * hingeXW w x y z := by
  have e : x*x - 4 * (w*w + y*y + z*z) =
      hingeXW w x y z * hingeXW w x y z -
      4 * (hingeXX w x y z * hingeXX w x y z + hingeXY w x y z * hingeXY w x y z + hingeXZ w x y z * hingeXZ w x y z) := by
    dsimp only [hingeXW, hingeXX, hingeXY, hingeXZ, qmulW, qmulX, qmulY, qmulZ]
    let env : Nat → Int := fun | 0 => w | 1 => x | 2 => y | 3 => z | _ => 0
    change Expr.eval env (((.var 1) * (.var 1)) - ((.const 4) * ((((.var 0) * (.var 0)) + ((.var 2) * (.var 2))) + ((.var 3) * (.var 3))))) =
      Expr.eval env ((((((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3))) * (((((.const 0) * (.var 0)) - ((.const 1) * (.var 1))) - ((.const 0) * (.var 2))) - ((.const 0) * (.var 3)))) - ((.const 4) * ((((((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2))) * (((((.const 0) * (.var 1)) + ((.const 1) * (.var 0))) + ((.const 0) * (.var 3))) - ((.const 0) * (.var 2)))) + ((((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))) * (((((.const 0) * (.var 2)) - ((.const 1) * (.var 3))) + ((.const 0) * (.var 0))) + ((.const 0) * (.var 1))))) + ((((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))) * (((((.const 0) * (.var 3)) + ((.const 1) * (.var 2))) - ((.const 0) * (.var 1))) + ((.const 0) * (.var 0))))))))
    exact Expr.identity env _ _ rfl
  change Int.NonNeg _
  rw [← e]
  exact h

#print axioms hinge_x_antipodal_contraction

/-- Exact hysteresis non-overlap: the lower exit band `2 w^2 <= N(q)` and
upper return band `3 N(q) <= 4 w^2` cannot hold simultaneously for a nonzero quaternion:
their positive combination `2 (N - 2 w^2) + (4 w^2 - 3 N)` is `-N`, contradicting `N > 0`. -/
theorem hysteresis_bands_disjoint (w x y z : Int)
    (hn : 0 < nq w x y z)
    (hlo : 2*(w*w) ≤ nq w x y z)
    (hhi : 3*(nq w x y z) ≤ 4*(w*w)) : False := by
  have hlo' : Int.NonNeg (nq w x y z - 2*(w*w)) := hlo
  have hhi' : Int.NonNeg (4*(w*w) - 3*(nq w x y z)) := hhi
  have hsum := nn_add (nn_scale2 hlo') hhi'
  have e : ((2 * ((nq w x y z) - (2 * (w * w)))) + ((4 * (w * w)) - (3 * (nq w x y z)))) =
      (-(nq w x y z)) := by
    let env : Nat → Int := fun
      | 0 => w
      | 4 => nq w x y z
      | _ => 0
    change Expr.eval env (((.const 2) * ((.var 4) - ((.const 2) * ((.var 0) * (.var 0))))) + (((.const 4) * ((.var 0) * (.var 0))) - ((.const 3) * (.var 4)))) =
      Expr.eval env (-(.var 4))
    exact Expr.identity env _ _ rfl
  rw [e] at hsum
  exact not_nn_neg_of_pos hn hsum

#print axioms hysteresis_bands_disjoint

end CayleyAtlas
