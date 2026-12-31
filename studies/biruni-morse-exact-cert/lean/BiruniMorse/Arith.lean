/-!
Pure-`Init`, zero-axiom (`[]`) exact arithmetic over `Nat`, Grothendieck integers `Z`,
and positive-denominator rationals `Q`, together with a reflective commutative-semiring
normalizer for `Nat` and `Z` polynomial identities.
-/

namespace BiruniMorse

/-! ### 1. Zero-axiom `Nat` arithmetic and order lemmas -/

theorem nat_zero_add (a : Nat) : 0 + a = a := by
  induction a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact Eq.symm (nat_zero_add a)
  | succ k ih => exact Eq.trans (congrArg Nat.succ ih) (Eq.symm (nat_succ_add k a))

theorem nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_zero_mul (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih

theorem nat_succ_mul (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change (Nat.succ a) * k + Nat.succ a = a * k + a + Nat.succ k
    have h1 : (Nat.succ a) * k + Nat.succ a = (a * k + k) + Nat.succ a :=
      congrArg (· + Nat.succ a) ih
    have h2 : (a * k + k) + Nat.succ a = Nat.succ ((a * k + k) + a) := rfl
    have h3 : (a * k + k) + a = a * k + (k + a) := nat_add_assoc (a * k) k a
    have h4 : a * k + (k + a) = a * k + (a + k) := congrArg (a * k + ·) (nat_add_comm k a)
    have h5 : a * k + (a + k) = (a * k + a) + k := Eq.symm (nat_add_assoc (a * k) a k)
    exact Eq.trans h1 (Eq.trans h2 (congrArg Nat.succ (Eq.trans h3 (Eq.trans h4 h5))))

theorem nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact Eq.symm (nat_zero_mul a)
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    exact Eq.trans (congrArg (· + a) ih) (Eq.symm (nat_succ_mul k a))

theorem nat_mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change a * (b + k) + a = a * b + (a * k + a)
    exact Eq.trans (congrArg (· + a) ih) (nat_add_assoc (a * b) (a * k) a)

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h1 := nat_mul_comm (a + b) c
  have h2 := nat_mul_add c a b
  have h3 : c * a + c * b = a * c + b * c :=
    Eq.trans (congrArg (· + c * b) (nat_mul_comm c a)) (congrArg (a * c + ·) (nat_mul_comm c b))
  exact Eq.trans h1 (Eq.trans h2 h3)

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    exact Eq.trans (congrArg (· + a * b) ih) (Eq.symm (nat_mul_add a (b * k) b))

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a
theorem nat_one_mul (a : Nat) : 1 * a = a := Eq.trans (nat_mul_comm 1 a) (nat_mul_one a)

theorem nat_succ_inj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  Nat.noConfusion h (fun h' => h')

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (nat_succ_inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b :=
  nat_add_right_cancel (Eq.trans (nat_add_comm a c) (Eq.trans h (nat_add_comm c b)))

theorem nat_le_refl (a : Nat) : a ≤ a := Nat.le.refl

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem nat_zero_le (a : Nat) : 0 ≤ a := by
  induction a with
  | zero => exact Nat.le.refl
  | succ _ ih => exact Nat.le.step ih

theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_pred_le_pred {x y : Nat} (h : x ≤ y) : Nat.pred x ≤ Nat.pred y := by
  induction h with
  | refl => exact Nat.le.refl
  | @step m _ ih =>
    cases m with
    | zero => exact ih
    | succ _ => exact Nat.le.step ih

theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  nat_pred_le_pred h

theorem nat_not_succ_le_zero (a : Nat) (h : Nat.succ a ≤ 0) : False := by
  cases h

theorem nat_not_lt_self (a : Nat) (h : a < a) : False := by
  induction a with
  | zero => exact nat_not_succ_le_zero 0 h
  | succ _ ih => exact ih (nat_le_of_succ_le_succ h)

theorem nat_le_antisymm {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k => exact False.elim (nat_not_succ_le_zero k h2)
  | succ k ih =>
    cases b with
    | zero => exact False.elim (nat_not_succ_le_zero k h1)
    | succ m => exact congrArg Nat.succ (ih (nat_le_of_succ_le_succ h1) (nat_le_of_succ_le_succ h2))

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  induction c with
  | zero => exact h
  | succ _ ih => exact nat_succ_le_succ ih

theorem nat_add_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_le_add_right h c

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left h2 b)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ _ ih => exact ih (nat_le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_le_of_add_le_add_right h

theorem nat_add_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  change Nat.succ (a + c) ≤ b + c
  rw [← nat_succ_add]
  exact nat_add_le_add_right h c

theorem nat_add_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  rw [nat_add_comm c a, nat_add_comm c b]
  exact nat_add_lt_add_right h c

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b := by
  change Nat.succ a ≤ b
  apply nat_le_of_add_le_add_right (c := c)
  rw [nat_succ_add]
  exact h

theorem nat_lt_of_add_lt_add_left {a b c : Nat} (h : c + a < c + b) : a < b := by
  rw [nat_add_comm c a, nat_add_comm c b] at h
  exact nat_lt_of_add_lt_add_right h

theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  nat_le_trans h1 (nat_le_trans (Nat.le.step Nat.le.refl) h2)

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (nat_succ_le_succ h1) h2

theorem nat_le_of_lt {a b : Nat} (h : a < b) : a ≤ b :=
  nat_le_trans (Nat.le.step Nat.le.refl) h

theorem nat_not_lt_of_le {a b : Nat} (h1 : a ≤ b) (h2 : b < a) : False :=
  nat_not_lt_self a (nat_lt_of_le_of_lt h1 h2)

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le.refl
  | succ _ ih => exact nat_add_le_add ih h

theorem nat_mul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_le_mul_right h c

theorem nat_mul_lt_mul_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  cases c with
  | zero => exact False.elim (nat_not_succ_le_zero 0 hc)
  | succ k =>
    change a * k + a < b * k + b
    exact nat_lt_of_le_of_lt (nat_add_le_add_right (nat_mul_le_mul_right (nat_le_of_lt h) k) a)
      (nat_add_lt_add_left h (b * k))

theorem nat_mul_lt_mul_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_lt_mul_right h hc

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  induction a generalizing b with
  | zero => exact nat_zero_le b
  | succ k ih =>
    cases b with
    | zero =>
      have hpos : 0 < Nat.succ k * c := by
        cases c with
        | zero => exact False.elim (nat_not_succ_le_zero 0 hc)
        | succ m =>
          rw [nat_succ_mul]
          exact nat_lt_of_le_of_lt (nat_zero_le (k * Nat.succ m))
            (nat_add_lt_add_left (nat_succ_le_succ (nat_zero_le m)) (k * Nat.succ m))
      have h0 : Nat.succ k * c ≤ 0 := by
        rw [nat_zero_mul] at h
        exact h
      exact False.elim (nat_not_lt_self 0 (nat_lt_of_lt_of_le hpos h0))
    | succ m =>
      rw [nat_succ_mul, nat_succ_mul] at h
      exact nat_succ_le_succ (ih (nat_le_of_add_le_add_right h))

theorem nat_mul_right_cancel {a b c : Nat} (h : a * c = b * c) (hc : 0 < c) : a = b := by
  have h1 : a * c ≤ b * c := by rw [h]; exact Nat.le.refl
  have h2 : b * c ≤ a * c := by rw [h]; exact Nat.le.refl
  exact nat_le_antisymm (nat_le_of_mul_le_mul_right h1 hc) (nat_le_of_mul_le_mul_right h2 hc)

theorem nat_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := nat_mul_lt_mul_right ha hb
  rw [nat_zero_mul] at h
  exact h

inductive NatTri (a b : Nat) : Type where
  | lt : a < b → NatTri a b
  | eq : a = b → NatTri a b
  | gt : b < a → NatTri a b

def natTri : (a b : Nat) → NatTri a b
  | 0, 0 => .eq rfl
  | 0, Nat.succ k => .lt (nat_succ_le_succ (nat_zero_le k))
  | Nat.succ k, 0 => .gt (nat_succ_le_succ (nat_zero_le k))
  | Nat.succ a, Nat.succ b =>
    match natTri a b with
    | .lt h => .lt (nat_succ_le_succ h)
    | .eq h => .eq (congrArg Nat.succ h)
    | .gt h => .gt (nat_succ_le_succ h)

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) (hc : 0 < c) : a < b := by
  match natTri a b with
  | .lt hlt => exact hlt
  | .eq heq =>
    rw [heq] at h
    exact False.elim (nat_not_lt_self _ h)
  | .gt hgt =>
    exact False.elim (nat_not_lt_self _ (nat_lt_trans h (nat_mul_lt_mul_right hgt hc)))

theorem nat_succ_sub_succ (a b : Nat) : Nat.succ a - Nat.succ b = a - b := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

theorem nat_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => exact False.elim (nat_not_succ_le_zero k h)
    | succ m =>
      have hkm : k ≤ m := nat_le_of_succ_le_succ h
      rw [nat_succ_sub_succ m k]
      exact congrArg Nat.succ (ih hkm)

theorem nat_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  have hadd : (b - a) + a = b := nat_sub_add_cancel (nat_le_of_lt h)
  cases hd : b - a with
  | zero =>
    rw [hd, nat_zero_add] at hadd
    rw [hadd] at h
    exact False.elim (nat_not_lt_self _ h)
  | succ k => exact nat_succ_le_succ (nat_zero_le k)

theorem nat_pred_succ_of_pos {a : Nat} (h : 0 < a) : (a - 1) + 1 = a :=
  nat_sub_add_cancel h

/-! ### 2. Zero-axiom reflective `Nat` commutative-semiring normalizer -/

inductive NExpr : Type where
  | const : Nat → NExpr
  | var : Nat → NExpr
  | add : NExpr → NExpr → NExpr
  | mul : NExpr → NExpr → NExpr

def NExpr.eval (env : Nat → Nat) : NExpr → Nat
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

def cmpNat : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, Nat.succ _ => .lt
  | Nat.succ _, 0 => .gt
  | Nat.succ a, Nat.succ b => cmpNat a b

theorem cmpNat_eq {a b : Nat} (h : cmpNat a b = .eq) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ _ => exact Ordering.noConfusion h
  | succ _ ih =>
    cases b with
    | zero => exact Ordering.noConfusion h
    | succ _ => exact congrArg Nat.succ (ih h)

def cmpList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpNat x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => cmpList xs ys

theorem cmpList_eq {xs ys : List Nat} (h : cmpList xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact Ordering.noConfusion h
  | cons x xs ih =>
    cases ys with
    | nil => exact Ordering.noConfusion h
    | cons y ys =>
      dsimp [cmpList] at h
      cases hxy : cmpNat x y with
      | lt => rw [hxy] at h; exact Ordering.noConfusion h
      | gt => rw [hxy] at h; exact Ordering.noConfusion h
      | eq =>
        rw [hxy] at h
        have hx : x = y := cmpNat_eq hxy
        have hxs : xs = ys := ih h
        rw [hx, hxs]

def evalMon (env : Nat → Nat) : List Nat → Nat
  | [] => 1
  | v :: vs => env v * evalMon env vs

def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws =>
    match cmpNat v w with
    | .lt => v :: w :: ws
    | .eq => v :: w :: ws
    | .gt => w :: insertVar v ws

theorem evalMon_insertVar (env : Nat → Nat) (v : Nat) (m : List Nat) :
    evalMon env (insertVar v m) = env v * evalMon env m := by
  induction m with
  | nil => rfl
  | cons w ws ih =>
    dsimp [insertVar]
    cases cmpNat v w with
    | lt => rfl
    | eq => rfl
    | gt =>
      dsimp [evalMon]
      rw [ih, ← nat_mul_assoc, nat_mul_comm (env w) (env v), nat_mul_assoc]

def mulMon : List Nat → List Nat → List Nat
  | [], m2 => m2
  | v :: vs, m2 => insertVar v (mulMon vs m2)

theorem evalMon_mulMon (env : Nat → Nat) (m1 m2 : List Nat) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil =>
    dsimp [mulMon, evalMon]
    exact Eq.symm (nat_one_mul _)
  | cons v vs ih =>
    dsimp [mulMon, evalMon]
    rw [evalMon_insertVar, ih, nat_mul_assoc]

abbrev NPoly := List (List Nat × Nat)

def evalPoly (env : Nat → Nat) : NPoly → Nat
  | [] => 0
  | (m, c) :: rest => c * evalMon env m + evalPoly env rest

def insertTerm (m : List Nat) : Nat → NPoly → NPoly
  | 0, p => p
  | Nat.succ c, [] => [(m, Nat.succ c)]
  | Nat.succ c, (m', c') :: rest =>
    match cmpList m m' with
    | .lt => (m, Nat.succ c) :: (m', c') :: rest
    | .eq => (m', c' + Nat.succ c) :: rest
    | .gt => (m', c') :: insertTerm m (Nat.succ c) rest

theorem evalPoly_insertTerm (env : Nat → Nat) (m : List Nat) (c : Nat) (p : NPoly) :
    evalPoly env (insertTerm m c p) = c * evalMon env m + evalPoly env p := by
  cases c with
  | zero =>
    cases p <;> dsimp [insertTerm] <;> rw [nat_zero_mul, nat_zero_add]
  | succ k =>
    induction p with
    | nil => rfl
    | cons hd rest ih =>
      cases hd with
      | mk m' c' =>
        dsimp [insertTerm]
        cases hcmp : cmpList m m' with
        | lt => rfl
        | eq =>
          have hm : m = m' := cmpList_eq hcmp
          dsimp [evalPoly]
          rw [hm, nat_add_mul,
              nat_add_comm (c' * evalMon env m') (Nat.succ k * evalMon env m'), nat_add_assoc]
        | gt =>
          dsimp [evalPoly]
          rw [ih, ← nat_add_assoc,
              nat_add_comm (c' * evalMon env m') (Nat.succ k * evalMon env m), nat_add_assoc]

def addPoly : NPoly → NPoly → NPoly
  | [], q => q
  | (m, c) :: rest, q => insertTerm m c (addPoly rest q)

theorem evalPoly_addPoly (env : Nat → Nat) (p q : NPoly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil =>
    dsimp [addPoly, evalPoly]
    exact Eq.symm (nat_zero_add _)
  | cons hd rest ih =>
    cases hd with
    | mk m c =>
      dsimp [addPoly, evalPoly]
      rw [evalPoly_insertTerm, ih, nat_add_assoc]

def scalePoly (m : List Nat) (c : Nat) : NPoly → NPoly
  | [] => []
  | (m', c') :: rest => insertTerm (mulMon m m') (c * c') (scalePoly m c rest)

theorem evalPoly_scalePoly (env : Nat → Nat) (m : List Nat) (c : Nat) (p : NPoly) :
    evalPoly env (scalePoly m c p) = (c * evalMon env m) * evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with
    | mk m' c' =>
      dsimp [scalePoly, evalPoly]
      rw [evalPoly_insertTerm, ih, evalMon_mulMon, nat_mul_add]
      apply congrArg (· + (c * evalMon env m) * evalPoly env rest)
      rw [nat_mul_assoc c c', ← nat_mul_assoc c' (evalMon env m),
          nat_mul_comm c' (evalMon env m), nat_mul_assoc (evalMon env m) c',
          ← nat_mul_assoc c (evalMon env m)]

def mulPoly : NPoly → NPoly → NPoly
  | [], _ => []
  | (m, c) :: rest, q => addPoly (scalePoly m c q) (mulPoly rest q)

theorem evalPoly_mulPoly (env : Nat → Nat) (p q : NPoly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil =>
    dsimp [mulPoly, evalPoly]
    exact Eq.symm (nat_zero_mul _)
  | cons hd rest ih =>
    cases hd with
    | mk m c =>
      dsimp [mulPoly, evalPoly]
      rw [evalPoly_addPoly, evalPoly_scalePoly, ih, nat_add_mul]

def NExpr.norm : NExpr → NPoly
  | .const c => insertTerm [] c []
  | .var i => [([i], 1)]
  | .add a b => addPoly a.norm b.norm
  | .mul a b => mulPoly a.norm b.norm

theorem NExpr.eval_norm (env : Nat → Nat) (e : NExpr) :
    e.eval env = evalPoly env e.norm := by
  induction e with
  | const c =>
    dsimp [NExpr.eval, NExpr.norm]
    rw [evalPoly_insertTerm]
    dsimp [evalMon, evalPoly]
    rw [nat_mul_one]
  | var i =>
    dsimp [NExpr.eval, NExpr.norm, evalPoly, evalMon]
    rw [nat_mul_one, nat_one_mul]
  | add a b iha ihb =>
    dsimp [NExpr.eval, NExpr.norm]
    rw [evalPoly_addPoly, iha, ihb]
  | mul a b iha ihb =>
    dsimp [NExpr.eval, NExpr.norm]
    rw [evalPoly_mulPoly, iha, ihb]

theorem nexpr_eq (env : Nat → Nat) (a b : NExpr) (h : a.norm = b.norm) :
    a.eval env = b.eval env :=
  Eq.trans (a.eval_norm env) (Eq.trans (congrArg (evalPoly env) h) (Eq.symm (b.eval_norm env)))

/-! ### 3. Grothendieck integers `Z` (`pos - neg`, zero axioms) -/

structure Z where
  pos : Nat
  neg : Nat

namespace Z

def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def ofNat (n : Nat) : Z := ⟨n, 0⟩
def negOfNat (n : Nat) : Z := ⟨0, n⟩
def neg' (a : Z) : Z := ⟨a.neg, a.pos⟩
def add (a b : Z) : Z := ⟨a.pos + b.pos, a.neg + b.neg⟩
def sub (a b : Z) : Z := add a (neg' b)
def mul (a b : Z) : Z := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

def Eqv (a b : Z) : Prop := a.pos + b.neg = b.pos + a.neg
def Lt (a b : Z) : Prop := a.pos + b.neg < b.pos + a.neg
def Le (a b : Z) : Prop := a.pos + b.neg ≤ b.pos + a.neg

/-! Reflective `ZExpr` ring prover built on `NExpr` (zero axioms). -/
inductive ZExpr : Type where
  | const : Nat → ZExpr
  | var : Nat → ZExpr
  | neg : ZExpr → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | sub : ZExpr → ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr

def ZExpr.eval (env : Nat → Z) : ZExpr → Z
  | .const c => Z.ofNat c
  | .var i => env i
  | .neg a => Z.neg' (a.eval env)
  | .add a b => Z.add (a.eval env) (b.eval env)
  | .sub a b => Z.sub (a.eval env) (b.eval env)
  | .mul a b => Z.mul (a.eval env) (b.eval env)

def ZExpr.toPair : ZExpr → NExpr × NExpr
  | .const c => (.const c, .const 0)
  | .var i => (.var (2 * i), .var (2 * i + 1))
  | .neg a => let p := a.toPair; (p.2, p.1)
  | .add a b => let pa := a.toPair; let pb := b.toPair; (.add pa.1 pb.1, .add pa.2 pb.2)
  | .sub a b => let pa := a.toPair; let pb := b.toPair; (.add pa.1 pb.2, .add pa.2 pb.1)
  | .mul a b =>
    let pa := a.toPair; let pb := b.toPair
    (.add (.mul pa.1 pb.1) (.mul pa.2 pb.2), .add (.mul pa.1 pb.2) (.mul pa.2 pb.1))

def envPair (env : Nat → Z) : Nat → Nat
  | 0 => (env 0).pos
  | 1 => (env 0).neg
  | Nat.succ (Nat.succ k) => envPair (fun i => env (i + 1)) k

theorem envPair_even (env : Nat → Z) (i : Nat) : envPair env (2 * i) = (env i).pos := by
  induction i generalizing env with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * Nat.succ k = Nat.succ (Nat.succ (2 * k)) := rfl
    rw [hstep]
    exact ih (fun j => env (j + 1))

theorem envPair_odd (env : Nat → Z) (i : Nat) : envPair env (2 * i + 1) = (env i).neg := by
  induction i generalizing env with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * Nat.succ k + 1 = Nat.succ (Nat.succ (2 * k + 1)) := rfl
    rw [hstep]
    exact ih (fun j => env (j + 1))

theorem ZExpr.eval_toPair (env : Nat → Z) (e : ZExpr) :
    (e.toPair.1.eval (envPair env) = (e.eval env).pos) ∧
    (e.toPair.2.eval (envPair env) = (e.eval env).neg) := by
  induction e with
  | const c => exact ⟨rfl, rfl⟩
  | var i => exact ⟨envPair_even env i, envPair_odd env i⟩
  | neg a ih => exact ⟨ih.2, ih.1⟩
  | add a b iha ihb =>
    exact ⟨by dsimp [ZExpr.toPair, ZExpr.eval, Z.add, NExpr.eval]; rw [iha.1, ihb.1],
           by dsimp [ZExpr.toPair, ZExpr.eval, Z.add, NExpr.eval]; rw [iha.2, ihb.2]⟩
  | sub a b iha ihb =>
    exact ⟨by dsimp [ZExpr.toPair, ZExpr.eval, Z.sub, Z.add, Z.neg', NExpr.eval]; rw [iha.1, ihb.2],
           by dsimp [ZExpr.toPair, ZExpr.eval, Z.sub, Z.add, Z.neg', NExpr.eval]; rw [iha.2, ihb.1]⟩
  | mul a b iha ihb =>
    exact ⟨by dsimp [ZExpr.toPair, ZExpr.eval, Z.mul, NExpr.eval]; rw [iha.1, iha.2, ihb.1, ihb.2],
           by dsimp [ZExpr.toPair, ZExpr.eval, Z.mul, NExpr.eval]; rw [iha.1, iha.2, ihb.1, ihb.2]⟩

theorem zexpr_eqv (env : Nat → Z) (a b : ZExpr)
    (h : (NExpr.add a.toPair.1 b.toPair.2).norm = (NExpr.add b.toPair.1 a.toPair.2).norm) :
    Eqv (a.eval env) (b.eval env) := by
  have heq := nexpr_eq (envPair env) (.add a.toPair.1 b.toPair.2) (.add b.toPair.1 a.toPair.2) h
  have ha := a.eval_toPair env
  have hb := b.eval_toPair env
  dsimp [NExpr.eval] at heq
  rw [ha.1, ha.2, hb.1, hb.2] at heq
  exact heq

theorem eqv_refl (a : Z) : Eqv a a := rfl
theorem eqv_symm {a b : Z} (h : Eqv a b) : Eqv b a := Eq.symm h

theorem eqv_trans {a b c : Z} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  apply nat_add_right_cancel (c := b.pos + b.neg)
  have hL : (a.pos + c.neg) + (b.pos + b.neg) = (a.pos + b.neg) + (b.pos + c.neg) := by
    let env := fun i => match i with | 0 => a.pos | 1 => c.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
  have hR : (c.pos + a.neg) + (b.pos + b.neg) = (b.pos + a.neg) + (c.pos + b.neg) := by
    let env := fun i => match i with | 0 => c.pos | 1 => a.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 2) (.var 1)) (.add (.var 0) (.var 3))) rfl
  rw [hL, hR, h1, h2]

theorem add_congr {a1 a2 b1 b2 : Z} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv add at *
  have hL : (a1.pos + b1.pos) + (a2.neg + b2.neg) = (a1.pos + a2.neg) + (b1.pos + b2.neg) := by
    let env := fun i => match i with | 0 => a1.pos | 1 => b1.pos | 2 => a2.neg | _ => b2.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  have hR : (a2.pos + b2.pos) + (a1.neg + b1.neg) = (a2.pos + a1.neg) + (b2.pos + b1.neg) := by
    let env := fun i => match i with | 0 => a2.pos | 1 => b2.pos | 2 => a1.neg | _ => b1.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  rw [hL, hR, ha, hb]

theorem neg_congr {a b : Z} (h : Eqv a b) : Eqv (neg' a) (neg' b) := by
  unfold Eqv neg' at *
  rw [nat_add_comm a.neg b.pos, nat_add_comm b.neg a.pos]
  exact Eq.symm h

theorem mul_congr_left {a1 a2 b : Z} (ha : Eqv a1 a2) : Eqv (mul a1 b) (mul a2 b) := by
  unfold Eqv mul at *
  have hL : (a1.pos * b.pos + a1.neg * b.neg) + (a2.pos * b.neg + a2.neg * b.pos) =
            (a1.pos + a2.neg) * b.pos + (a2.pos + a1.neg) * b.neg := by
    let env := fun i => match i with
      | 0 => a1.pos | 1 => a1.neg | 2 => a2.pos | 3 => a2.neg | 4 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
            (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.add (.mul (.add (.var 0) (.var 3)) (.var 4))
            (.mul (.add (.var 2) (.var 1)) (.var 5))) rfl
  have hR : (a2.pos * b.pos + a2.neg * b.neg) + (a1.pos * b.neg + a1.neg * b.pos) =
            (a2.pos + a1.neg) * b.pos + (a1.pos + a2.neg) * b.neg := by
    let env := fun i => match i with
      | 0 => a1.pos | 1 => a1.neg | 2 => a2.pos | 3 => a2.neg | 4 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))
            (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
      (.add (.mul (.add (.var 2) (.var 1)) (.var 4))
            (.mul (.add (.var 0) (.var 3)) (.var 5))) rfl
  rw [hL, hR, ha]

theorem mul_comm (a b : Z) : Eqv (mul a b) (mul b a) :=
  zexpr_eqv (fun i => match i with | 0 => a | _ => b)
    (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)) rfl

theorem mul_congr {a1 a2 b1 b2 : Z} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (mul a1 b1) (mul a2 b2) :=
  eqv_trans (mul_congr_left ha)
    (eqv_trans (mul_comm a2 b1) (eqv_trans (mul_congr_left hb) (mul_comm b2 a2)))

theorem add_comm (a b : Z) : Eqv (add a b) (add b a) :=
  zexpr_eqv (fun i => match i with | 0 => a | _ => b)
    (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)) rfl

theorem add_assoc (a b c : Z) : Eqv (add (add a b) c) (add a (add b c)) :=
  zexpr_eqv (fun i => match i with | 0 => a | 1 => b | _ => c)
    (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))) rfl

theorem add_zero (a : Z) : Eqv (add a zero) a := rfl
theorem zero_add (a : Z) : Eqv (add zero a) a := eqv_trans (add_comm zero a) (add_zero a)
theorem add_neg (a : Z) : Eqv (add a (neg' a)) zero :=
  zexpr_eqv (fun _ => a) (.add (.var 0) (.neg (.var 0))) (.const 0) rfl
theorem neg_neg (a : Z) : Eqv (neg' (neg' a)) a := rfl
theorem mul_one (a : Z) : Eqv (mul a one) a :=
  zexpr_eqv (fun _ => a) (.mul (.var 0) (.const 1)) (.var 0) rfl
theorem one_mul (a : Z) : Eqv (mul one a) a := eqv_trans (mul_comm one a) (mul_one a)
theorem mul_zero (a : Z) : Eqv (mul a zero) zero := rfl
theorem zero_mul (a : Z) : Eqv (mul zero a) zero := eqv_trans (mul_comm zero a) (mul_zero a)

theorem mul_assoc (a b c : Z) : Eqv (mul (mul a b) c) (mul a (mul b c)) :=
  zexpr_eqv (fun i => match i with | 0 => a | 1 => b | _ => c)
    (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl

theorem mul_add (a b c : Z) : Eqv (mul a (add b c)) (add (mul a b) (mul a c)) :=
  zexpr_eqv (fun i => match i with | 0 => a | 1 => b | _ => c)
    (.mul (.var 0) (.add (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) rfl

theorem add_mul (a b c : Z) : Eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  zexpr_eqv (fun i => match i with | 0 => a | 1 => b | _ => c)
    (.mul (.add (.var 0) (.var 1)) (.var 2)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) rfl

theorem neg_mul (a b : Z) : Eqv (mul (neg' a) b) (neg' (mul a b)) :=
  zexpr_eqv (fun i => match i with | 0 => a | _ => b)
    (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.var 0) (.var 1))) rfl

theorem mul_neg (a b : Z) : Eqv (mul a (neg' b)) (neg' (mul a b)) :=
  zexpr_eqv (fun i => match i with | 0 => a | _ => b)
    (.mul (.var 0) (.neg (.var 1))) (.neg (.mul (.var 0) (.var 1))) rfl

theorem ofNat_mul (m n : Nat) : Eqv (mul (ofNat m) (ofNat n)) (ofNat (m * n)) := by
  unfold Eqv mul ofNat
  let env := fun i => match i with | 0 => m | _ => n
  exact nexpr_eq env
    (.add (.add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.const 0))) (.const 0))
    (.add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))) rfl

theorem ofNat_add (m n : Nat) : Eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := rfl

theorem mul_ofNat_right_cancel {a b : Z} {k : Nat} (hk : 0 < k)
    (h : Eqv (mul a (ofNat k)) (mul b (ofNat k))) : Eqv a b := by
  unfold Eqv mul ofNat at *
  have hL : (a.pos * k + a.neg * 0) + (b.pos * 0 + b.neg * k) = (a.pos + b.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))))
      (.mul (.add (.var 0) (.var 3)) (.var 4)) rfl
  have hR : (b.pos * k + b.neg * 0) + (a.pos * 0 + a.neg * k) = (b.pos + a.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
      (.mul (.add (.var 2) (.var 1)) (.var 4)) rfl
  rw [hL, hR] at h
  exact nat_mul_right_cancel h hk

theorem lt_congr {a1 a2 b1 b2 : Z} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Lt a1 b1) : Lt a2 b2 := by
  unfold Eqv Lt at *
  apply nat_lt_of_add_lt_add_right (c := a1.neg + b1.pos)
  have hL : (a2.pos + b2.neg) + (a1.neg + b1.pos) = (a2.pos + a1.neg) + (b1.pos + b2.neg) := by
    let env := fun i => match i with | 0 => a2.pos | 1 => b2.neg | 2 => a1.neg | _ => b1.pos
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
  have hL2 : (a1.pos + a2.neg) + (b2.pos + b1.neg) = (a1.pos + b1.neg) + (b2.pos + a2.neg) := by
    let env := fun i => match i with | 0 => a1.pos | 1 => a2.neg | 2 => b2.pos | _ => b1.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
  have hR : (b2.pos + a2.neg) + (a1.neg + b1.pos) = (b1.pos + a1.neg) + (b2.pos + a2.neg) := by
    let env := fun i => match i with | 0 => b2.pos | 1 => a2.neg | 2 => a1.neg | _ => b1.pos
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 3) (.var 2)) (.add (.var 0) (.var 1))) rfl
  rw [hL, ← ha, hb, hL2, hR]
  exact nat_add_lt_add_right h (b2.pos + a2.neg)

theorem le_congr {a1 a2 b1 b2 : Z} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Le a1 b1) : Le a2 b2 := by
  unfold Eqv Le at *
  apply nat_le_of_add_le_add_right (c := a1.neg + b1.pos)
  have hL : (a2.pos + b2.neg) + (a1.neg + b1.pos) = (a2.pos + a1.neg) + (b1.pos + b2.neg) := by
    let env := fun i => match i with | 0 => a2.pos | 1 => b2.neg | 2 => a1.neg | _ => b1.pos
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 3) (.var 1))) rfl
  have hL2 : (a1.pos + a2.neg) + (b2.pos + b1.neg) = (a1.pos + b1.neg) + (b2.pos + a2.neg) := by
    let env := fun i => match i with | 0 => a1.pos | 1 => a2.neg | 2 => b2.pos | _ => b1.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
  have hR : (b2.pos + a2.neg) + (a1.neg + b1.pos) = (b1.pos + a1.neg) + (b2.pos + a2.neg) := by
    let env := fun i => match i with | 0 => b2.pos | 1 => a2.neg | 2 => a1.neg | _ => b1.pos
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 3) (.var 2)) (.add (.var 0) (.var 1))) rfl
  rw [hL, ← ha, hb, hL2, hR]
  exact nat_add_le_add_right h (b2.pos + a2.neg)

theorem lt_of_mul_ofNat_lt {a b : Z} {k : Nat} (hk : 0 < k)
    (h : Lt (mul a (ofNat k)) (mul b (ofNat k))) : Lt a b := by
  unfold Lt mul ofNat at *
  have hL : (a.pos * k + a.neg * 0) + (b.pos * 0 + b.neg * k) = (a.pos + b.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))))
      (.mul (.add (.var 0) (.var 3)) (.var 4)) rfl
  have hR : (b.pos * k + b.neg * 0) + (a.pos * 0 + a.neg * k) = (b.pos + a.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
      (.mul (.add (.var 2) (.var 1)) (.var 4)) rfl
  rw [hL, hR] at h
  exact nat_lt_of_mul_lt_mul_right h hk

theorem mul_ofNat_lt_of_lt {a b : Z} {k : Nat} (hk : 0 < k) (h : Lt a b) :
    Lt (mul a (ofNat k)) (mul b (ofNat k)) := by
  unfold Lt mul ofNat at *
  have hL : (a.pos * k + a.neg * 0) + (b.pos * 0 + b.neg * k) = (a.pos + b.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))))
      (.mul (.add (.var 0) (.var 3)) (.var 4)) rfl
  have hR : (b.pos * k + b.neg * 0) + (a.pos * 0 + a.neg * k) = (b.pos + a.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
      (.mul (.add (.var 2) (.var 1)) (.var 4)) rfl
  rw [hL, hR]
  exact nat_mul_lt_mul_right h hk

theorem mul_ofNat_le_of_le {a b : Z} {k : Nat} (h : Le a b) :
    Le (mul a (ofNat k)) (mul b (ofNat k)) := by
  unfold Le mul ofNat at *
  have hL : (a.pos * k + a.neg * 0) + (b.pos * 0 + b.neg * k) = (a.pos + b.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))))
      (.mul (.add (.var 0) (.var 3)) (.var 4)) rfl
  have hR : (b.pos * k + b.neg * 0) + (a.pos * 0 + a.neg * k) = (b.pos + a.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
      (.mul (.add (.var 2) (.var 1)) (.var 4)) rfl
  rw [hL, hR]
  exact nat_mul_le_mul_right h k

theorem le_of_mul_ofNat_le {a b : Z} {k : Nat} (hk : 0 < k)
    (h : Le (mul a (ofNat k)) (mul b (ofNat k))) : Le a b := by
  unfold Le mul ofNat at *
  have hL : (a.pos * k + a.neg * 0) + (b.pos * 0 + b.neg * k) = (a.pos + b.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 4))))
      (.mul (.add (.var 0) (.var 3)) (.var 4)) rfl
  have hR : (b.pos * k + b.neg * 0) + (a.pos * 0 + a.neg * k) = (b.pos + a.neg) * k := by
    let env := fun i => match i with | 0 => a.pos | 1 => a.neg | 2 => b.pos | 3 => b.neg | _ => k
    exact nexpr_eq env
      (.add (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
      (.mul (.add (.var 2) (.var 1)) (.var 4)) rfl
  rw [hL, hR] at h
  exact nat_le_of_mul_le_mul_right h hk

theorem lt_zero_iff (a : Z) : Lt a zero ↔ a.pos < a.neg := by
  unfold Lt zero
  rw [nat_zero_add]
  exact Iff.rfl

theorem zero_lt_iff (a : Z) : Lt zero a ↔ a.neg < a.pos := by
  unfold Lt zero
  rw [nat_zero_add]
  exact Iff.rfl

theorem zero_le_iff (a : Z) : Le zero a ↔ a.neg ≤ a.pos := by
  unfold Le zero
  rw [nat_zero_add]
  exact Iff.rfl

theorem mul_pos_of_pos_of_pos {a b : Z} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (mul a b) := by
  unfold Lt zero mul at *
  rw [nat_zero_add] at *
  have hda : a.neg + (a.pos - a.neg) = a.pos := by
    rw [nat_add_comm]; exact nat_sub_add_cancel (nat_le_of_lt ha)
  have hdb : b.neg + (b.pos - b.neg) = b.pos := by
    rw [nat_add_comm]; exact nat_sub_add_cancel (nat_le_of_lt hb)
  have hpa : 0 < a.pos - a.neg := nat_sub_pos_of_lt ha
  have hpb : 0 < b.pos - b.neg := nat_sub_pos_of_lt hb
  have hprod : 0 < (a.pos - a.neg) * (b.pos - b.neg) := nat_mul_pos hpa hpb
  have hid : (a.pos * b.neg + a.neg * b.pos) + (a.pos - a.neg) * (b.pos - b.neg) =
             a.pos * b.pos + a.neg * b.neg := by
    generalize a.pos - a.neg = da at hda
    generalize b.pos - b.neg = db at hdb
    rw [← hda, ← hdb]
    let env := fun i => match i with
      | 0 => a.neg | 1 => da | 2 => b.neg | _ => db
    exact nexpr_eq env
      (.add (.add (.mul (.add (.var 0) (.var 1)) (.var 2))
                  (.mul (.var 0) (.add (.var 2) (.var 3))))
            (.mul (.var 1) (.var 3)))
      (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
            (.mul (.var 0) (.var 2))) rfl
  rw [← hid]
  have h1 := nat_add_lt_add_left hprod (a.pos * b.neg + a.neg * b.pos)
  exact h1

theorem mul_nonneg_of_nonneg_of_nonneg {a b : Z} (ha : Le zero a) (hb : Le zero b) :
    Le zero (mul a b) := by
  unfold Le zero mul at *
  rw [nat_zero_add] at *
  have hda : a.neg + (a.pos - a.neg) = a.pos := by
    rw [nat_add_comm]; exact nat_sub_add_cancel ha
  have hdb : b.neg + (b.pos - b.neg) = b.pos := by
    rw [nat_add_comm]; exact nat_sub_add_cancel hb
  have hid : (a.pos * b.neg + a.neg * b.pos) + (a.pos - a.neg) * (b.pos - b.neg) =
             a.pos * b.pos + a.neg * b.neg := by
    generalize a.pos - a.neg = da at hda
    generalize b.pos - b.neg = db at hdb
    rw [← hda, ← hdb]
    let env := fun i => match i with
      | 0 => a.neg | 1 => da | 2 => b.neg | _ => db
    exact nexpr_eq env
      (.add (.add (.mul (.add (.var 0) (.var 1)) (.var 2))
                  (.mul (.var 0) (.add (.var 2) (.var 3))))
            (.mul (.var 1) (.var 3)))
      (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
            (.mul (.var 0) (.var 2))) rfl
  rw [← hid]
  exact nat_add_le_add_left (nat_zero_le _) (a.pos * b.neg + a.neg * b.pos)

theorem neg_pos_of_neg {a : Z} (h : Lt a zero) : Lt zero (neg' a) := by
  unfold Lt zero neg' at *
  rw [nat_zero_add] at *
  exact h

theorem neg_lt_neg {a b : Z} (h : Lt a b) : Lt (neg' b) (neg' a) := by
  unfold Lt neg' at *
  rw [nat_add_comm b.neg a.pos, nat_add_comm a.neg b.pos]
  exact h

theorem neg_le_neg {a b : Z} (h : Le a b) : Le (neg' b) (neg' a) := by
  unfold Le neg' at *
  rw [nat_add_comm b.neg a.pos, nat_add_comm a.neg b.pos]
  exact h

theorem add_lt_add_right {a b : Z} (h : Lt a b) (c : Z) : Lt (add a c) (add b c) := by
  unfold Lt add at *
  have hL : (a.pos + c.pos) + (b.neg + c.neg) = (a.pos + b.neg) + (c.pos + c.neg) := by
    let env := fun i => match i with | 0 => a.pos | 1 => c.pos | 2 => b.neg | _ => c.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  have hR : (b.pos + c.pos) + (a.neg + c.neg) = (b.pos + a.neg) + (c.pos + c.neg) := by
    let env := fun i => match i with | 0 => b.pos | 1 => c.pos | 2 => a.neg | _ => c.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  rw [hL, hR]
  exact nat_add_lt_add_right h (c.pos + c.neg)

theorem add_le_add_right {a b : Z} (h : Le a b) (c : Z) : Le (add a c) (add b c) := by
  unfold Le add at *
  have hL : (a.pos + c.pos) + (b.neg + c.neg) = (a.pos + b.neg) + (c.pos + c.neg) := by
    let env := fun i => match i with | 0 => a.pos | 1 => c.pos | 2 => b.neg | _ => c.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  have hR : (b.pos + c.pos) + (a.neg + c.neg) = (b.pos + a.neg) + (c.pos + c.neg) := by
    let env := fun i => match i with | 0 => b.pos | 1 => c.pos | 2 => a.neg | _ => c.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
  rw [hL, hR]
  exact nat_add_le_add_right h (c.pos + c.neg)

theorem lt_trans {a b c : Z} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  unfold Lt at *
  apply nat_lt_of_add_lt_add_right (c := b.pos + b.neg)
  have hL : (a.pos + c.neg) + (b.pos + b.neg) = (a.pos + b.neg) + (b.pos + c.neg) := by
    let env := fun i => match i with | 0 => a.pos | 1 => c.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
  have hR : (c.pos + a.neg) + (b.pos + b.neg) = (b.pos + a.neg) + (c.pos + b.neg) := by
    let env := fun i => match i with | 0 => c.pos | 1 => a.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 2) (.var 1)) (.add (.var 0) (.var 3))) rfl
  rw [hL, hR]
  exact nat_lt_trans (nat_add_lt_add_right h1 (b.pos + c.neg)) (nat_add_lt_add_left h2 (b.pos + a.neg))

theorem le_trans {a b c : Z} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  unfold Le at *
  apply nat_le_of_add_le_add_right (c := b.pos + b.neg)
  have hL : (a.pos + c.neg) + (b.pos + b.neg) = (a.pos + b.neg) + (b.pos + c.neg) := by
    let env := fun i => match i with | 0 => a.pos | 1 => c.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1))) rfl
  have hR : (c.pos + a.neg) + (b.pos + b.neg) = (b.pos + a.neg) + (c.pos + b.neg) := by
    let env := fun i => match i with | 0 => c.pos | 1 => a.neg | 2 => b.pos | _ => b.neg
    exact nexpr_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 2) (.var 1)) (.add (.var 0) (.var 3))) rfl
  rw [hL, hR]
  exact nat_add_le_add h1 h2

end Z

/-! ### 4. Positive-denominator rationals `Q` (`num / (denPred + 1)`, zero axioms) -/

structure Q where
  num : Z
  denPred : Nat

namespace Q

def d (q : Q) : Nat := q.denPred + 1
theorem d_pos (q : Q) : 0 < q.d := nat_succ_le_succ (nat_zero_le q.denPred)

def ofZ (z : Z) : Q := ⟨z, 0⟩
def ofNat (n : Nat) : Q := ⟨Z.ofNat n, 0⟩
def zero : Q := ofNat 0
def one : Q := ofNat 1

def mkDenPred (z : Z) (p : Nat) : Q := ⟨z, p⟩

def mulDenPred (a b : Nat) : Nat := a * b + a + b

theorem mulDenPred_succ (a b : Nat) : mulDenPred a b + 1 = (a + 1) * (b + 1) := by
  unfold mulDenPred
  let env := fun i => match i with | 0 => a | _ => b
  exact nexpr_eq env
    (.add (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1)) (.const 1))
    (.mul (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1))) rfl

def add (a b : Q) : Q :=
  ⟨Z.add (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d)), mulDenPred a.denPred b.denPred⟩

def neg (a : Q) : Q := ⟨Z.neg' a.num, a.denPred⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨Z.mul a.num b.num, mulDenPred a.denPred b.denPred⟩

def abs (a : Q) : Q :=
  match natTri a.num.pos a.num.neg with
  | .lt _ => neg a
  | .eq _ => a
  | .gt _ => a

def inv (a : Q) : Q :=
  match natTri a.num.pos a.num.neg with
  | .eq _ => zero
  | .gt _ => ⟨Z.ofNat a.d, (a.num.pos - a.num.neg) - 1⟩
  | .lt _ => ⟨Z.negOfNat a.d, (a.num.neg - a.num.pos) - 1⟩

def div (a b : Q) : Q := mul a (inv b)

def Eqv (a b : Q) : Prop :=
  Z.Eqv (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))

def Lt (a b : Q) : Prop :=
  Z.Lt (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))

def Le (a b : Q) : Prop :=
  Z.Le (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))

theorem eqv_refl (a : Q) : Eqv a a := Z.eqv_refl _
theorem eqv_symm {a b : Q} (h : Eqv a b) : Eqv b a := Z.eqv_symm h

theorem eqv_trans {a b c : Q} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  apply Z.mul_ofNat_right_cancel (k := b.d) (d_pos b)
  have s1 : Z.Eqv (Z.mul (Z.mul a.num (Z.ofNat c.d)) (Z.ofNat b.d))
                  (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.ofNat c.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => a.num | 1 => Z.ofNat b.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.var 2)) rfl
  have s2 : Z.Eqv (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.ofNat c.d)) := Z.mul_congr_left h1
  have s3 : Z.Eqv (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul b.num (Z.ofNat c.d)) (Z.ofNat a.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => b.num | 1 => Z.ofNat a.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have s4 : Z.Eqv (Z.mul (Z.mul b.num (Z.ofNat c.d)) (Z.ofNat a.d))
                  (Z.mul (Z.mul c.num (Z.ofNat b.d)) (Z.ofNat a.d)) := Z.mul_congr_left h2
  have s5 : Z.Eqv (Z.mul (Z.mul c.num (Z.ofNat b.d)) (Z.ofNat a.d))
                  (Z.mul (Z.mul c.num (Z.ofNat a.d)) (Z.ofNat b.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => c.num | 1 => Z.ofNat a.d | _ => Z.ofNat b.d)
      (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.var 2)) rfl
  exact Z.eqv_trans s1 (Z.eqv_trans s2 (Z.eqv_trans s3 (Z.eqv_trans s4 s5)))

theorem add_d (a b : Q) : (add a b).d = a.d * b.d := mulDenPred_succ a.denPred b.denPred
theorem mul_d (a b : Q) : (mul a b).d = a.d * b.d := mulDenPred_succ a.denPred b.denPred

theorem add_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at *
  rw [add_d a1 b1, add_d a2 b2]
  dsimp [add]
  have hL : Z.Eqv
      (Z.mul (Z.add (Z.mul a1.num (Z.ofNat b1.d)) (Z.mul b1.num (Z.ofNat a1.d))) (Z.ofNat (a2.d * b2.d)))
      (Z.add (Z.mul (Z.mul a1.num (Z.ofNat a2.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d)))
             (Z.mul (Z.mul b1.num (Z.ofNat b2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d)))) := by
    have hm := Z.eqv_symm (Z.ofNat_mul a2.d b2.d)
    apply Z.eqv_trans (Z.mul_congr (Z.eqv_refl _) hm)
    exact Z.zexpr_eqv (fun i => match i with
      | 0 => a1.num | 1 => b1.num | 2 => Z.ofNat a1.d | 3 => Z.ofNat b1.d
      | 4 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 4) (.var 5)))
      (.add (.mul (.mul (.var 0) (.var 4)) (.mul (.var 3) (.var 5)))
            (.mul (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4)))) rfl
  have hR : Z.Eqv
      (Z.mul (Z.add (Z.mul a2.num (Z.ofNat b2.d)) (Z.mul b2.num (Z.ofNat a2.d))) (Z.ofNat (a1.d * b1.d)))
      (Z.add (Z.mul (Z.mul a2.num (Z.ofNat a1.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d)))
             (Z.mul (Z.mul b2.num (Z.ofNat b1.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d)))) := by
    have hm := Z.eqv_symm (Z.ofNat_mul a1.d b1.d)
    apply Z.eqv_trans (Z.mul_congr (Z.eqv_refl _) hm)
    exact Z.zexpr_eqv (fun i => match i with
      | 0 => a2.num | 1 => b2.num | 2 => Z.ofNat a1.d | 3 => Z.ofNat b1.d
      | 4 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
      (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 3)))
      (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 5)))
            (.mul (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4)))) rfl
  exact Z.eqv_trans hL
    (Z.eqv_trans (Z.add_congr (Z.mul_congr_left ha) (Z.mul_congr_left hb)) (Z.eqv_symm hR))

theorem neg_congr {a b : Q} (h : Eqv a b) : Eqv (neg a) (neg b) := by
  unfold Eqv neg at *
  exact Z.eqv_trans (Z.neg_mul a.num (Z.ofNat b.d))
    (Z.eqv_trans (Z.neg_congr h) (Z.eqv_symm (Z.neg_mul b.num (Z.ofNat a.d))))

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (mul a1 b1) (mul a2 b2) := by
  unfold Eqv at *
  rw [mul_d a1 b1, mul_d a2 b2]
  dsimp [mul]
  have hL : Z.Eqv
      (Z.mul (Z.mul a1.num b1.num) (Z.ofNat (a2.d * b2.d)))
      (Z.mul (Z.mul a1.num (Z.ofNat a2.d)) (Z.mul b1.num (Z.ofNat b2.d))) := by
    apply Z.eqv_trans (Z.mul_congr (Z.eqv_refl _) (Z.eqv_symm (Z.ofNat_mul a2.d b2.d)))
    exact Z.zexpr_eqv (fun i => match i with
      | 0 => a1.num | 1 => b1.num | 2 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl
  have hR : Z.Eqv
      (Z.mul (Z.mul a2.num b2.num) (Z.ofNat (a1.d * b1.d)))
      (Z.mul (Z.mul a2.num (Z.ofNat a1.d)) (Z.mul b2.num (Z.ofNat b1.d))) := by
    apply Z.eqv_trans (Z.mul_congr (Z.eqv_refl _) (Z.eqv_symm (Z.ofNat_mul a1.d b1.d)))
    exact Z.zexpr_eqv (fun i => match i with
      | 0 => a2.num | 1 => b2.num | 2 => Z.ofNat a1.d | _ => Z.ofNat b1.d)
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl
  exact Z.eqv_trans hL (Z.eqv_trans (Z.mul_congr ha hb) (Z.eqv_symm hR))

theorem add_comm (a b : Q) : Eqv (add a b) (add b a) := by
  unfold Eqv
  rw [add_d a b, add_d b a, nat_mul_comm b.d a.d]
  dsimp [add]
  exact Z.mul_congr_left (Z.add_comm _ _)

theorem add_assoc (a b c : Q) : Eqv (add (add a b) c) (add a (add b c)) := by
  unfold Eqv
  have h1 : (add (add a b) c).d = a.d * b.d * c.d := by rw [add_d, add_d]
  have h2 : (add a (add b c)).d = a.d * (b.d * c.d) := by rw [add_d, add_d]
  have h3 : (add a b).d = a.d * b.d := add_d a b
  have h4 : (add b c).d = b.d * c.d := add_d b c
  rw [h1, h2]
  change Z.Eqv
    (Z.mul (Z.add (Z.mul (add a b).num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat (add a b).d))) (Z.ofNat (a.d * (b.d * c.d))))
    (Z.mul (Z.add (Z.mul a.num (Z.ofNat (add b c).d)) (Z.mul (add b c).num (Z.ofNat a.d))) (Z.ofNat (a.d * b.d * c.d)))
  rw [h3, h4]
  change Z.Eqv
    (Z.mul (Z.add (Z.mul (Z.add (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))) (Z.ofNat c.d))
                  (Z.mul c.num (Z.ofNat (a.d * b.d))))
           (Z.ofNat (a.d * (b.d * c.d))))
    (Z.mul (Z.add (Z.mul a.num (Z.ofNat (b.d * c.d)))
                  (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))) (Z.ofNat a.d)))
           (Z.ofNat (a.d * b.d * c.d)))
  have hd1 := Z.eqv_symm (Z.ofNat_mul a.d (b.d * c.d))
  have hd2 := Z.eqv_symm (Z.ofNat_mul b.d c.d)
  have hd3 := Z.eqv_symm (Z.ofNat_mul (a.d * b.d) c.d)
  have hd4 := Z.eqv_symm (Z.ofNat_mul a.d b.d)
  have hL : Z.Eqv
      (Z.mul (Z.add (Z.mul (Z.add (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))) (Z.ofNat c.d))
                    (Z.mul c.num (Z.ofNat (a.d * b.d))))
             (Z.ofNat (a.d * (b.d * c.d))))
      (Z.mul (Z.add (Z.mul (Z.add (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))) (Z.ofNat c.d))
                    (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.ofNat b.d))))
             (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))) :=
    Z.mul_congr (Z.add_congr (Z.eqv_refl _) (Z.mul_congr (Z.eqv_refl _) hd4))
      (Z.eqv_trans hd1 (Z.mul_congr (Z.eqv_refl _) hd2))
  have hR : Z.Eqv
      (Z.mul (Z.add (Z.mul a.num (Z.ofNat (b.d * c.d)))
                    (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))) (Z.ofNat a.d)))
             (Z.ofNat (a.d * b.d * c.d)))
      (Z.mul (Z.add (Z.mul a.num (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))
                    (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))) (Z.ofNat a.d)))
             (Z.mul (Z.mul (Z.ofNat a.d) (Z.ofNat b.d)) (Z.ofNat c.d))) :=
    Z.mul_congr (Z.add_congr (Z.mul_congr (Z.eqv_refl _) hd2) (Z.eqv_refl _))
      (Z.eqv_trans hd3 (Z.mul_congr hd4 (Z.eqv_refl _)))
  have hmid : Z.Eqv
      (Z.mul (Z.add (Z.mul (Z.add (Z.mul a.num (Z.ofNat b.d)) (Z.mul b.num (Z.ofNat a.d))) (Z.ofNat c.d))
                    (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.ofNat b.d))))
             (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d))))
      (Z.mul (Z.add (Z.mul a.num (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))
                    (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))) (Z.ofNat a.d)))
             (Z.mul (Z.mul (Z.ofNat a.d) (Z.ofNat b.d)) (Z.ofNat c.d))) :=
    Z.zexpr_eqv (fun i => match i with
      | 0 => a.num | 1 => b.num | 2 => c.num
      | 3 => Z.ofNat a.d | 4 => Z.ofNat b.d | _ => Z.ofNat c.d)
      (.mul (.add (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.var 5))
                  (.mul (.var 2) (.mul (.var 3) (.var 4))))
            (.mul (.var 3) (.mul (.var 4) (.var 5))))
      (.mul (.add (.mul (.var 0) (.mul (.var 4) (.var 5)))
                  (.mul (.add (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))) (.var 3)))
            (.mul (.mul (.var 3) (.var 4)) (.var 5))) rfl
  exact Z.eqv_trans hL (Z.eqv_trans hmid (Z.eqv_symm hR))

theorem add_zero (a : Q) : Eqv (add a zero) a := by
  unfold Eqv
  rw [add_d a zero]
  dsimp [add, zero, ofNat, d]
  rw [nat_mul_one]
  exact Z.zexpr_eqv (fun i => match i with | 0 => a.num | _ => Z.ofNat (a.denPred + 1))
    (.mul (.add (.mul (.var 0) (.const 1)) (.mul (.const 0) (.var 1))) (.var 1))
    (.mul (.var 0) (.var 1)) rfl

theorem zero_add (a : Q) : Eqv (add zero a) a := eqv_trans (add_comm zero a) (add_zero a)

theorem add_neg (a : Q) : Eqv (add a (neg a)) zero := by
  unfold Eqv
  rw [add_d a (neg a)]
  dsimp [add, neg, zero, ofNat, d]
  exact Z.zexpr_eqv (fun i => match i with | 0 => a.num | 1 => Z.ofNat (a.denPred + 1) | _ => Z.ofNat ((a.denPred + 1) * (a.denPred + 1)))
    (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 0)) (.var 1))) (.const 1))
    (.mul (.const 0) (.var 2)) rfl

theorem neg_neg (a : Q) : Eqv (neg (neg a)) a := eqv_refl a

theorem mul_comm (a b : Q) : Eqv (mul a b) (mul b a) := by
  unfold Eqv
  rw [mul_d a b, mul_d b a, nat_mul_comm b.d a.d]
  dsimp [mul]
  exact Z.mul_congr_left (Z.mul_comm _ _)

theorem mul_assoc (a b c : Q) : Eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eqv
  rw [mul_d (mul a b) c, mul_d a b, mul_d a (mul b c), mul_d b c, nat_mul_assoc a.d b.d c.d]
  dsimp [mul]
  exact Z.mul_congr_left (Z.mul_assoc _ _ _)

theorem mul_one (a : Q) : Eqv (mul a one) a := by
  unfold Eqv
  rw [mul_d a one]
  dsimp [mul, one, ofNat, d]
  rw [nat_mul_one]
  exact Z.mul_congr_left (Z.mul_one _)

theorem one_mul (a : Q) : Eqv (mul one a) a := eqv_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : Eqv (mul a zero) zero := by
  unfold Eqv
  dsimp [mul, zero, ofNat, d]
  exact Z.zexpr_eqv (fun i => match i with | 0 => a.num | _ => Z.ofNat ((mulDenPred a.denPred 0) + 1))
    (.mul (.mul (.var 0) (.const 0)) (.const 1)) (.mul (.const 0) (.var 1)) rfl

theorem zero_mul (a : Q) : Eqv (mul zero a) zero := eqv_trans (mul_comm zero a) (mul_zero a)

theorem mul_add (a b c : Q) : Eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold Eqv
  have h1 : (mul a (add b c)).d = a.d * (b.d * c.d) := by rw [mul_d, add_d]
  have h2 : (add (mul a b) (mul a c)).d = a.d * b.d * (a.d * c.d) := by rw [add_d, mul_d, mul_d]
  have h3 : (mul a b).d = a.d * b.d := mul_d a b
  have h4 : (mul a c).d = a.d * c.d := mul_d a c
  rw [h1, h2]
  change Z.Eqv
    (Z.mul (Z.mul a.num (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))))
           (Z.ofNat (a.d * b.d * (a.d * c.d))))
    (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.ofNat (mul a c).d))
                  (Z.mul (Z.mul a.num c.num) (Z.ofNat (mul a b).d)))
           (Z.ofNat (a.d * (b.d * c.d))))
  rw [h3, h4]
  have hd1 := Z.eqv_symm (Z.ofNat_mul (a.d * b.d) (a.d * c.d))
  have hd2 := Z.eqv_symm (Z.ofNat_mul a.d b.d)
  have hd3 := Z.eqv_symm (Z.ofNat_mul a.d c.d)
  have hd4 := Z.eqv_symm (Z.ofNat_mul a.d (b.d * c.d))
  have hd5 := Z.eqv_symm (Z.ofNat_mul b.d c.d)
  have hL : Z.Eqv
      (Z.mul (Z.mul a.num (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))))
             (Z.ofNat (a.d * b.d * (a.d * c.d))))
      (Z.mul (Z.mul a.num (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))))
             (Z.mul (Z.mul (Z.ofNat a.d) (Z.ofNat b.d)) (Z.mul (Z.ofNat a.d) (Z.ofNat c.d)))) :=
    Z.mul_congr (Z.eqv_refl _) (Z.eqv_trans hd1 (Z.mul_congr hd2 hd3))
  have hR : Z.Eqv
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.ofNat (a.d * c.d)))
                    (Z.mul (Z.mul a.num c.num) (Z.ofNat (a.d * b.d))))
             (Z.ofNat (a.d * (b.d * c.d))))
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.mul (Z.ofNat a.d) (Z.ofNat c.d)))
                    (Z.mul (Z.mul a.num c.num) (Z.mul (Z.ofNat a.d) (Z.ofNat b.d))))
             (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))) :=
    Z.mul_congr (Z.add_congr (Z.mul_congr (Z.eqv_refl _) hd3) (Z.mul_congr (Z.eqv_refl _) hd2))
      (Z.eqv_trans hd4 (Z.mul_congr (Z.eqv_refl _) hd5))
  have hmid : Z.Eqv
      (Z.mul (Z.mul a.num (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))))
             (Z.mul (Z.mul (Z.ofNat a.d) (Z.ofNat b.d)) (Z.mul (Z.ofNat a.d) (Z.ofNat c.d))))
      (Z.mul (Z.add (Z.mul (Z.mul a.num b.num) (Z.mul (Z.ofNat a.d) (Z.ofNat c.d)))
                    (Z.mul (Z.mul a.num c.num) (Z.mul (Z.ofNat a.d) (Z.ofNat b.d))))
             (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))) :=
    Z.zexpr_eqv (fun i => match i with
      | 0 => a.num | 1 => b.num | 2 => c.num
      | 3 => Z.ofNat a.d | 4 => Z.ofNat b.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.add (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))))
            (.mul (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 5))))
      (.mul (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 5)))
                  (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 4))))
            (.mul (.var 3) (.mul (.var 4) (.var 5)))) rfl
  exact Z.eqv_trans hL (Z.eqv_trans hmid (Z.eqv_symm hR))

theorem add_mul (a b c : Q) : Eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eqv_trans (mul_comm (add a b) c)
    (eqv_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem neg_mul (a b : Q) : Eqv (mul (neg a) b) (neg (mul a b)) := by
  unfold Eqv
  dsimp [mul, neg]
  exact Z.mul_congr_left (Z.neg_mul a.num b.num)

theorem mul_neg (a b : Q) : Eqv (mul a (neg b)) (neg (mul a b)) :=
  eqv_trans (mul_comm a (neg b)) (eqv_trans (neg_mul b a) (neg_congr (mul_comm b a)))

theorem neg_add (a b : Q) : Eqv (neg (add a b)) (add (neg a) (neg b)) := by
  unfold Eqv
  dsimp [neg, add]
  exact Z.mul_congr_left
    (Z.zexpr_eqv (fun i => match i with | 0 => a.num | 1 => b.num | 2 => Z.ofNat a.d | _ => Z.ofNat b.d)
      (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))) rfl)

theorem eqv_zero_iff (a : Q) : Eqv a zero ↔ a.num.pos = a.num.neg := by
  unfold Eqv zero ofNat d Z.Eqv Z.mul Z.ofNat
  dsimp only
  have hL : (a.num.pos * (0 + 1) + a.num.neg * 0) + (0 * 0 + 0 * (a.denPred + 1)) = a.num.pos := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 2))))
      (.var 0) rfl
  have hR : (0 * (a.denPred + 1) + 0 * 0) + (a.num.pos * 0 + a.num.neg * (0 + 1)) = a.num.neg := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (.var 1) rfl
  constructor
  · intro h; rw [hL, hR] at h; exact h
  · intro h; rw [hL, hR]; exact h

theorem zero_lt_iff (a : Q) : Lt zero a ↔ a.num.neg < a.num.pos := by
  unfold Lt zero ofNat d Z.Lt Z.mul Z.ofNat
  dsimp only
  have hL : (0 * (a.denPred + 1) + 0 * 0) + (a.num.pos * 0 + a.num.neg * (0 + 1)) = a.num.neg := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (.var 1) rfl
  have hR : (a.num.pos * (0 + 1) + a.num.neg * 0) + (0 * 0 + 0 * (a.denPred + 1)) = a.num.pos := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 2))))
      (.var 0) rfl
  rw [hL, hR]

theorem lt_zero_iff (a : Q) : Lt a zero ↔ a.num.pos < a.num.neg := by
  unfold Lt zero ofNat d Z.Lt Z.mul Z.ofNat
  dsimp only
  have hL : (a.num.pos * (0 + 1) + a.num.neg * 0) + (0 * 0 + 0 * (a.denPred + 1)) = a.num.pos := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 2))))
      (.var 0) rfl
  have hR : (0 * (a.denPred + 1) + 0 * 0) + (a.num.pos * 0 + a.num.neg * (0 + 1)) = a.num.neg := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (.var 1) rfl
  rw [hL, hR]

theorem zero_le_iff (a : Q) : Le zero a ↔ a.num.neg ≤ a.num.pos := by
  unfold Le zero ofNat d Z.Le Z.mul Z.ofNat
  dsimp only
  have hL : (0 * (a.denPred + 1) + 0 * 0) + (a.num.pos * 0 + a.num.neg * (0 + 1)) = a.num.neg := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (.var 1) rfl
  have hR : (a.num.pos * (0 + 1) + a.num.neg * 0) + (0 * 0 + 0 * (a.denPred + 1)) = a.num.pos := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 2))))
      (.var 0) rfl
  rw [hL, hR]

theorem le_zero_iff (a : Q) : Le a zero ↔ a.num.pos ≤ a.num.neg := by
  unfold Le zero ofNat d Z.Le Z.mul Z.ofNat
  dsimp only
  have hL : (a.num.pos * (0 + 1) + a.num.neg * 0) + (0 * 0 + 0 * (a.denPred + 1)) = a.num.pos := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.var 2))))
      (.var 0) rfl
  have hR : (0 * (a.denPred + 1) + 0 * 0) + (a.num.pos * 0 + a.num.neg * (0 + 1)) = a.num.neg := by
    let env := fun i => match i with | 0 => a.num.pos | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (.var 1) rfl
  rw [hL, hR]

theorem mul_inv_cancel (a : Q) (h : ¬ Eqv a zero) : Eqv (mul a (inv a)) one := by
  unfold inv
  cases ht : natTri a.num.pos a.num.neg with
  | eq heq => exact False.elim (h ((eqv_zero_iff a).2 heq))
  | gt hgt =>
    unfold Eqv
    rw [mul_d]
    dsimp [mul, one, ofNat, d]
    have hdiff : (a.num.pos - a.num.neg - 1) + 1 = a.num.pos - a.num.neg :=
      nat_pred_succ_of_pos (nat_sub_pos_of_lt hgt)
    have hadd : (a.num.pos - a.num.neg) + a.num.neg = a.num.pos :=
      nat_sub_add_cancel (nat_le_of_lt hgt)
    rw [hdiff]
    unfold Z.Eqv Z.mul Z.ofNat
    generalize a.num.pos - a.num.neg = k at hadd
    rw [← hadd]
    let env := fun i => match i with
      | 0 => k | 1 => a.num.neg | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.mul (.var 1) (.const 0))) (.const 1))
                  (.mul (.add (.mul (.add (.var 0) (.var 1)) (.const 0)) (.mul (.var 1) (.var 2))) (.const 0)))
            (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.mul (.var 2) (.var 0)))))
      (.add (.add (.mul (.const 1) (.mul (.var 2) (.var 0))) (.mul (.const 0) (.const 0)))
            (.add (.mul (.add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.mul (.var 1) (.const 0))) (.const 0))
                  (.mul (.add (.mul (.add (.var 0) (.var 1)) (.const 0)) (.mul (.var 1) (.var 2))) (.const 1)))) rfl
  | lt hlt =>
    unfold Eqv
    rw [mul_d]
    dsimp [mul, one, ofNat, d]
    have hdiff : (a.num.neg - a.num.pos - 1) + 1 = a.num.neg - a.num.pos :=
      nat_pred_succ_of_pos (nat_sub_pos_of_lt hlt)
    have hadd : (a.num.neg - a.num.pos) + a.num.pos = a.num.neg :=
      nat_sub_add_cancel (nat_le_of_lt hlt)
    rw [hdiff]
    unfold Z.Eqv Z.mul Z.ofNat Z.negOfNat
    generalize a.num.neg - a.num.pos = k at hadd
    rw [← hadd]
    let env := fun i => match i with
      | 0 => k | 1 => a.num.pos | _ => a.denPred + 1
    exact nexpr_eq env
      (.add (.add (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.add (.var 0) (.var 1)) (.var 2))) (.const 1))
                  (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.add (.var 0) (.var 1)) (.const 0))) (.const 0)))
            (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.mul (.var 2) (.var 0)))))
      (.add (.add (.mul (.const 1) (.mul (.var 2) (.var 0))) (.mul (.const 0) (.const 0)))
            (.add (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.add (.var 0) (.var 1)) (.var 2))) (.const 0))
                  (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.add (.var 0) (.var 1)) (.const 0))) (.const 1)))) rfl

theorem inv_mul_cancel (a : Q) (h : ¬ Eqv a zero) : Eqv (mul (inv a) a) one :=
  eqv_trans (mul_comm (inv a) a) (mul_inv_cancel a h)

theorem inv_congr {a b : Q} (hab : Eqv a b) (ha : ¬ Eqv a zero) : Eqv (inv a) (inv b) := by
  have hb : ¬ Eqv b zero := fun hbz => ha (eqv_trans hab hbz)
  have h1 : Eqv (inv a) (mul (inv a) one) := eqv_symm (mul_one (inv a))
  have h2 : Eqv (mul (inv a) one) (mul (inv a) (mul b (inv b))) :=
    mul_congr (eqv_refl _) (eqv_symm (mul_inv_cancel b hb))
  have h3 : Eqv (mul (inv a) (mul b (inv b))) (mul (mul (inv a) b) (inv b)) :=
    eqv_symm (mul_assoc (inv a) b (inv b))
  have h4 : Eqv (mul (mul (inv a) b) (inv b)) (mul (mul (inv a) a) (inv b)) :=
    mul_congr (mul_congr (eqv_refl _) (eqv_symm hab)) (eqv_refl _)
  have h5 : Eqv (mul (mul (inv a) a) (inv b)) (mul one (inv b)) :=
    mul_congr (inv_mul_cancel a ha) (eqv_refl _)
  have h6 : Eqv (mul one (inv b)) (inv b) := one_mul (inv b)
  exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 (eqv_trans h4 (eqv_trans h5 h6))))

theorem div_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (hb1 : ¬ Eqv b1 zero) :
    Eqv (div a1 b1) (div a2 b2) :=
  mul_congr ha (inv_congr hb hb1)

/-! ### 5. Exact rational order, trichotomy, sign, and completing-the-square lemmas -/

inductive QTri (a b : Q) : Type where
  | lt : Lt a b → QTri a b
  | eq : Eqv a b → QTri a b
  | gt : Lt b a → QTri a b

def qTri (a b : Q) : QTri a b :=
  let lhs := Z.mul a.num (Z.ofNat b.d)
  let rhs := Z.mul b.num (Z.ofNat a.d)
  match natTri (lhs.pos + rhs.neg) (rhs.pos + lhs.neg) with
  | .lt h => .lt h
  | .eq h => .eq h
  | .gt h => .gt h

theorem lt_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Lt a1 b1) : Lt a2 b2 := by
  unfold Eqv Lt at *
  apply Z.lt_of_mul_ofNat_lt (k := a1.d * b1.d) (nat_mul_pos (d_pos a1) (d_pos b1))
  have h1 := Z.mul_ofNat_lt_of_lt (k := a2.d * b2.d) (nat_mul_pos (d_pos a2) (d_pos b2)) h
  have hL : Z.Eqv
      (Z.mul (Z.mul a1.num (Z.ofNat b1.d)) (Z.ofNat (a2.d * b2.d)))
      (Z.mul (Z.mul a2.num (Z.ofNat b2.d)) (Z.ofNat (a1.d * b1.d))) := by
    have s1 := Z.mul_congr (Z.eqv_refl (Z.mul a1.num (Z.ofNat b1.d))) (Z.eqv_symm (Z.ofNat_mul a2.d b2.d))
    have s2 : Z.Eqv (Z.mul (Z.mul a1.num (Z.ofNat b1.d)) (Z.mul (Z.ofNat a2.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul a1.num (Z.ofNat a2.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => a1.num | 1 => Z.ofNat b1.d | 2 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl
    have s3 := Z.mul_congr_left ha (b := Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d))
    have s4 : Z.Eqv (Z.mul (Z.mul a2.num (Z.ofNat a1.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul a2.num (Z.ofNat b2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat b1.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => a2.num | 1 => Z.ofNat a1.d | 2 => Z.ofNat b1.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
    have s5 := Z.mul_congr (Z.eqv_refl (Z.mul a2.num (Z.ofNat b2.d))) (Z.ofNat_mul a1.d b1.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 (Z.eqv_trans s3 (Z.eqv_trans s4 s5)))
  have hR : Z.Eqv
      (Z.mul (Z.mul b1.num (Z.ofNat a1.d)) (Z.ofNat (a2.d * b2.d)))
      (Z.mul (Z.mul b2.num (Z.ofNat a2.d)) (Z.ofNat (a1.d * b1.d))) := by
    have s1 := Z.mul_congr (Z.eqv_refl (Z.mul b1.num (Z.ofNat a1.d))) (Z.eqv_symm (Z.ofNat_mul a2.d b2.d))
    have s2 : Z.Eqv (Z.mul (Z.mul b1.num (Z.ofNat a1.d)) (Z.mul (Z.ofNat a2.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul b1.num (Z.ofNat b2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => b1.num | 1 => Z.ofNat a1.d | 2 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
    have s3 := Z.mul_congr_left hb (b := Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d))
    have s4 : Z.Eqv (Z.mul (Z.mul b2.num (Z.ofNat b1.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d)))
                    (Z.mul (Z.mul b2.num (Z.ofNat a2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat b1.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => b2.num | 1 => Z.ofNat b1.d | 2 => Z.ofNat a1.d | _ => Z.ofNat a2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) rfl
    have s5 := Z.mul_congr (Z.eqv_refl (Z.mul b2.num (Z.ofNat a2.d))) (Z.ofNat_mul a1.d b1.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 (Z.eqv_trans s3 (Z.eqv_trans s4 s5)))
  exact Z.lt_congr hL hR h1

theorem le_congr {a1 a2 b1 b2 : Q} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Le a1 b1) : Le a2 b2 := by
  unfold Eqv Le at *
  apply Z.le_of_mul_ofNat_le (k := a1.d * b1.d) (nat_mul_pos (d_pos a1) (d_pos b1))
  have h1 := Z.mul_ofNat_le_of_le (k := a2.d * b2.d) h
  have hL : Z.Eqv
      (Z.mul (Z.mul a1.num (Z.ofNat b1.d)) (Z.ofNat (a2.d * b2.d)))
      (Z.mul (Z.mul a2.num (Z.ofNat b2.d)) (Z.ofNat (a1.d * b1.d))) := by
    have s1 := Z.mul_congr (Z.eqv_refl (Z.mul a1.num (Z.ofNat b1.d))) (Z.eqv_symm (Z.ofNat_mul a2.d b2.d))
    have s2 : Z.Eqv (Z.mul (Z.mul a1.num (Z.ofNat b1.d)) (Z.mul (Z.ofNat a2.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul a1.num (Z.ofNat a2.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => a1.num | 1 => Z.ofNat b1.d | 2 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl
    have s3 := Z.mul_congr_left ha (b := Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d))
    have s4 : Z.Eqv (Z.mul (Z.mul a2.num (Z.ofNat a1.d)) (Z.mul (Z.ofNat b1.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul a2.num (Z.ofNat b2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat b1.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => a2.num | 1 => Z.ofNat a1.d | 2 => Z.ofNat b1.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
    have s5 := Z.mul_congr (Z.eqv_refl (Z.mul a2.num (Z.ofNat b2.d))) (Z.ofNat_mul a1.d b1.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 (Z.eqv_trans s3 (Z.eqv_trans s4 s5)))
  have hR : Z.Eqv
      (Z.mul (Z.mul b1.num (Z.ofNat a1.d)) (Z.ofNat (a2.d * b2.d)))
      (Z.mul (Z.mul b2.num (Z.ofNat a2.d)) (Z.ofNat (a1.d * b1.d))) := by
    have s1 := Z.mul_congr (Z.eqv_refl (Z.mul b1.num (Z.ofNat a1.d))) (Z.eqv_symm (Z.ofNat_mul a2.d b2.d))
    have s2 : Z.Eqv (Z.mul (Z.mul b1.num (Z.ofNat a1.d)) (Z.mul (Z.ofNat a2.d) (Z.ofNat b2.d)))
                    (Z.mul (Z.mul b1.num (Z.ofNat b2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => b1.num | 1 => Z.ofNat a1.d | 2 => Z.ofNat a2.d | _ => Z.ofNat b2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) rfl
    have s3 := Z.mul_congr_left hb (b := Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d))
    have s4 : Z.Eqv (Z.mul (Z.mul b2.num (Z.ofNat b1.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat a2.d)))
                    (Z.mul (Z.mul b2.num (Z.ofNat a2.d)) (Z.mul (Z.ofNat a1.d) (Z.ofNat b1.d))) :=
      Z.zexpr_eqv (fun i => match i with | 0 => b2.num | 1 => Z.ofNat b1.d | 2 => Z.ofNat a1.d | _ => Z.ofNat a2.d)
        (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (.mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) rfl
    have s5 := Z.mul_congr (Z.eqv_refl (Z.mul b2.num (Z.ofNat a2.d))) (Z.ofNat_mul a1.d b1.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 (Z.eqv_trans s3 (Z.eqv_trans s4 s5)))
  exact Z.le_congr hL hR h1

theorem le_refl (a : Q) : Le a a := nat_le_refl _
theorem le_of_lt {a b : Q} (h : Lt a b) : Le a b := nat_le_of_lt h
theorem lt_irrefl (a : Q) (h : Lt a a) : False := nat_not_lt_self _ h
theorem not_lt_of_le {a b : Q} (h1 : Le a b) (h2 : Lt b a) : False := nat_not_lt_of_le h1 h2

theorem ne_zero_of_pos {a : Q} (h : Lt zero a) : ¬ Eqv a zero :=
  fun hz => lt_irrefl zero (lt_congr (eqv_refl zero) hz h)

theorem ne_zero_of_neg {a : Q} (h : Lt a zero) : ¬ Eqv a zero :=
  fun hz => lt_irrefl zero (lt_congr hz (eqv_refl zero) h)

theorem lt_trans {a b c : Q} (h1 : Lt a b) (h2 : Lt b c) : Lt a c := by
  unfold Lt at *
  apply Z.lt_of_mul_ofNat_lt (k := b.d) (d_pos b)
  have m1 := Z.mul_ofNat_lt_of_lt (k := c.d) (d_pos c) h1
  have m2 := Z.mul_ofNat_lt_of_lt (k := a.d) (d_pos a) h2
  have s1 : Z.Eqv (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul a.num (Z.ofNat c.d)) (Z.ofNat b.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => a.num | 1 => Z.ofNat b.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have s2 : Z.Eqv (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul b.num (Z.ofNat c.d)) (Z.ofNat a.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => b.num | 1 => Z.ofNat a.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have s3 : Z.Eqv (Z.mul (Z.mul c.num (Z.ofNat b.d)) (Z.ofNat a.d))
                  (Z.mul (Z.mul c.num (Z.ofNat a.d)) (Z.ofNat b.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => c.num | 1 => Z.ofNat b.d | _ => Z.ofNat a.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  exact Z.lt_trans (Z.lt_congr s1 s2 m1) (Z.lt_congr (Z.eqv_refl _) s3 m2)

theorem le_trans {a b c : Q} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  unfold Le at *
  apply Z.le_of_mul_ofNat_le (k := b.d) (d_pos b)
  have m1 := Z.mul_ofNat_le_of_le (k := c.d) h1
  have m2 := Z.mul_ofNat_le_of_le (k := a.d) h2
  have s1 : Z.Eqv (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul a.num (Z.ofNat c.d)) (Z.ofNat b.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => a.num | 1 => Z.ofNat b.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have s2 : Z.Eqv (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.ofNat c.d))
                  (Z.mul (Z.mul b.num (Z.ofNat c.d)) (Z.ofNat a.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => b.num | 1 => Z.ofNat a.d | _ => Z.ofNat c.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  have s3 : Z.Eqv (Z.mul (Z.mul c.num (Z.ofNat b.d)) (Z.ofNat a.d))
                  (Z.mul (Z.mul c.num (Z.ofNat a.d)) (Z.ofNat b.d)) :=
    Z.zexpr_eqv (fun i => match i with | 0 => c.num | 1 => Z.ofNat b.d | _ => Z.ofNat a.d)
      (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
  exact Z.le_trans (Z.le_congr s1 s2 m1) (Z.le_congr (Z.eqv_refl _) s3 m2)

theorem lt_of_lt_of_le {a b c : Q} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  match qTri b c with
  | .lt hbc => exact lt_trans h1 hbc
  | .eq hbc => exact lt_congr (eqv_refl a) hbc h1
  | .gt hcb => exact False.elim (not_lt_of_le h2 hcb)

theorem lt_of_le_of_lt {a b c : Q} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  match qTri a b with
  | .lt hab => exact lt_trans hab h2
  | .eq hab => exact lt_congr (eqv_symm hab) (eqv_refl c) h2
  | .gt hba => exact False.elim (not_lt_of_le h1 hba)

theorem add_lt_add_right {a b : Q} (h : Lt a b) (c : Q) : Lt (add a c) (add b c) := by
  unfold Lt at *
  rw [add_d a c, add_d b c]
  dsimp [add]
  have h1 := Z.mul_ofNat_lt_of_lt (k := c.d * c.d) (nat_mul_pos (d_pos c) (d_pos c)) h
  have h2 := Z.add_lt_add_right h1 (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d))))
  have hL : Z.Eqv
      (Z.add (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.ofNat (c.d * c.d)))
             (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
      (Z.mul (Z.add (Z.mul a.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat a.d))) (Z.ofNat (b.d * c.d))) := by
    have s1 := Z.add_congr (Z.mul_congr (Z.eqv_refl (Z.mul a.num (Z.ofNat b.d))) (Z.eqv_symm (Z.ofNat_mul c.d c.d)))
                           (Z.eqv_refl (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
    have s2 : Z.Eqv
        (Z.add (Z.mul (Z.mul a.num (Z.ofNat b.d)) (Z.mul (Z.ofNat c.d) (Z.ofNat c.d)))
               (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
        (Z.mul (Z.add (Z.mul a.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat a.d)))
               (Z.mul (Z.ofNat b.d) (Z.ofNat c.d))) :=
      Z.zexpr_eqv (fun i => match i with
        | 0 => a.num | 1 => c.num | 2 => Z.ofNat a.d | 3 => Z.ofNat b.d | _ => Z.ofNat c.d)
        (.add (.mul (.mul (.var 0) (.var 3)) (.mul (.var 4) (.var 4)))
              (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
        (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 2)))
              (.mul (.var 3) (.var 4))) rfl
    have s3 := Z.mul_congr (Z.eqv_refl (Z.add (Z.mul a.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat a.d)))) (Z.ofNat_mul b.d c.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 s3)
  have hR : Z.Eqv
      (Z.add (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.ofNat (c.d * c.d)))
             (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
      (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d))) (Z.ofNat (a.d * c.d))) := by
    have s1 := Z.add_congr (Z.mul_congr (Z.eqv_refl (Z.mul b.num (Z.ofNat a.d))) (Z.eqv_symm (Z.ofNat_mul c.d c.d)))
                           (Z.eqv_refl (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
    have s2 : Z.Eqv
        (Z.add (Z.mul (Z.mul b.num (Z.ofNat a.d)) (Z.mul (Z.ofNat c.d) (Z.ofNat c.d)))
               (Z.mul c.num (Z.mul (Z.ofNat a.d) (Z.mul (Z.ofNat b.d) (Z.ofNat c.d)))))
        (Z.mul (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d)))
               (Z.mul (Z.ofNat a.d) (Z.ofNat c.d))) :=
      Z.zexpr_eqv (fun i => match i with
        | 0 => b.num | 1 => c.num | 2 => Z.ofNat a.d | 3 => Z.ofNat b.d | _ => Z.ofNat c.d)
        (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 4) (.var 4)))
              (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
        (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3)))
              (.mul (.var 2) (.var 4))) rfl
    have s3 := Z.mul_congr (Z.eqv_refl (Z.add (Z.mul b.num (Z.ofNat c.d)) (Z.mul c.num (Z.ofNat b.d)))) (Z.ofNat_mul a.d c.d)
    exact Z.eqv_trans s1 (Z.eqv_trans s2 s3)
  exact Z.lt_congr hL hR h2

theorem add_lt_add_left {a b : Q} (h : Lt a b) (c : Q) : Lt (add c a) (add c b) :=
  lt_congr (add_comm a c) (add_comm b c) (add_lt_add_right h c)

theorem add_le_add_right {a b : Q} (h : Le a b) (c : Q) : Le (add a c) (add b c) := by
  match qTri a b with
  | .lt hab => exact le_of_lt (add_lt_add_right hab c)
  | .eq hab => exact le_congr (eqv_refl _) (add_congr hab (eqv_refl c)) (le_refl _)
  | .gt hba => exact False.elim (not_lt_of_le h hba)

theorem add_le_add_left {a b : Q} (h : Le a b) (c : Q) : Le (add c a) (add c b) :=
  le_congr (add_comm a c) (add_comm b c) (add_le_add_right h c)

theorem add_le_add {a b c d : Q} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_pos_of_pos_of_nonneg {a b : Q} (ha : Lt zero a) (hb : Le zero b) : Lt zero (add a b) :=
  lt_of_lt_of_le ha (le_congr (add_zero a) (eqv_refl _) (add_le_add_left hb a))

theorem add_pos_of_nonneg_of_pos {a b : Q} (ha : Le zero a) (hb : Lt zero b) : Lt zero (add a b) :=
  lt_congr (eqv_refl zero) (add_comm b a) (add_pos_of_pos_of_nonneg hb ha)

theorem add_nonneg {a b : Q} (ha : Le zero a) (hb : Le zero b) : Le zero (add a b) :=
  le_congr (add_zero zero) (eqv_refl _) (add_le_add ha hb)

theorem add_nonpos {a b : Q} (ha : Le a zero) (hb : Le b zero) : Le (add a b) zero :=
  le_congr (eqv_refl _) (add_zero zero) (add_le_add ha hb)

theorem add_neg_of_neg_of_nonpos {a b : Q} (ha : Lt a zero) (hb : Le b zero) : Lt (add a b) zero :=
  lt_of_le_of_lt (le_congr (eqv_refl _) (add_zero a) (add_le_add_left hb a)) ha

theorem add_neg_of_nonpos_of_neg {a b : Q} (ha : Le a zero) (hb : Lt b zero) : Lt (add a b) zero :=
  lt_congr (add_comm b a) (eqv_refl zero) (add_neg_of_neg_of_nonpos hb ha)

theorem neg_lt_neg {a b : Q} (h : Lt a b) : Lt (neg b) (neg a) := by
  unfold Lt neg at *
  exact Z.lt_congr (Z.eqv_symm (Z.neg_mul b.num (Z.ofNat a.d)))
    (Z.eqv_symm (Z.neg_mul a.num (Z.ofNat b.d))) (Z.neg_lt_neg h)

theorem neg_le_neg {a b : Q} (h : Le a b) : Le (neg b) (neg a) := by
  unfold Le neg at *
  exact Z.le_congr (Z.eqv_symm (Z.neg_mul b.num (Z.ofNat a.d)))
    (Z.eqv_symm (Z.neg_mul a.num (Z.ofNat b.d))) (Z.neg_le_neg h)

theorem neg_pos_of_neg {a : Q} (h : Lt a zero) : Lt zero (neg a) :=
  lt_congr (eqv_refl zero) (eqv_refl (neg a)) (neg_lt_neg h)

theorem neg_neg_of_pos {a : Q} (h : Lt zero a) : Lt (neg a) zero :=
  lt_congr (eqv_refl (neg a)) (eqv_refl zero) (neg_lt_neg h)

theorem neg_nonneg_of_nonpos {a : Q} (h : Le a zero) : Le zero (neg a) :=
  le_congr (eqv_refl zero) (eqv_refl (neg a)) (neg_le_neg h)

theorem mul_pos_of_pos_of_pos {a b : Q} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (mul a b) := by
  have ha' : Z.Lt Z.zero a.num := (Z.zero_lt_iff a.num).2 ((zero_lt_iff a).1 ha)
  have hb' : Z.Lt Z.zero b.num := (Z.zero_lt_iff b.num).2 ((zero_lt_iff b).1 hb)
  have hab : Z.Lt Z.zero (Z.mul a.num b.num) := Z.mul_pos_of_pos_of_pos ha' hb'
  exact (zero_lt_iff (mul a b)).2 ((Z.zero_lt_iff _).1 hab)

theorem mul_nonneg_of_nonneg_of_nonneg {a b : Q} (ha : Le zero a) (hb : Le zero b) :
    Le zero (mul a b) := by
  have ha' : Z.Le Z.zero a.num := (Z.zero_le_iff a.num).2 ((zero_le_iff a).1 ha)
  have hb' : Z.Le Z.zero b.num := (Z.zero_le_iff b.num).2 ((zero_le_iff b).1 hb)
  have hab : Z.Le Z.zero (Z.mul a.num b.num) := Z.mul_nonneg_of_nonneg_of_nonneg ha' hb'
  exact (zero_le_iff (mul a b)).2 ((Z.zero_le_iff _).1 hab)

theorem mul_neg_of_neg_of_pos {a b : Q} (ha : Lt a zero) (hb : Lt zero b) : Lt (mul a b) zero := by
  have hpos : Lt zero (mul (neg a) b) := mul_pos_of_pos_of_pos (neg_pos_of_neg ha) hb
  have hpos' : Lt zero (neg (mul a b)) := lt_congr (eqv_refl zero) (neg_mul a b) hpos
  exact lt_congr (neg_neg (mul a b)) (eqv_refl zero) (neg_neg_of_pos hpos')

theorem mul_pos_of_neg_of_neg {a b : Q} (ha : Lt a zero) (hb : Lt b zero) : Lt zero (mul a b) := by
  have h1 : Lt zero (mul (neg a) (neg b)) :=
    mul_pos_of_pos_of_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  have heq : Eqv (mul (neg a) (neg b)) (mul a b) :=
    eqv_trans (neg_mul a (neg b)) (eqv_trans (neg_congr (mul_neg a b)) (neg_neg (mul a b)))
  exact lt_congr (eqv_refl zero) heq h1

theorem mul_nonpos_of_nonpos_of_nonneg {a b : Q} (ha : Le a zero) (hb : Le zero b) :
    Le (mul a b) zero := by
  have h1 : Le zero (mul (neg a) b) := mul_nonneg_of_nonneg_of_nonneg (neg_nonneg_of_nonpos ha) hb
  have h2 : Le zero (neg (mul a b)) := le_congr (eqv_refl zero) (neg_mul a b) h1
  exact le_congr (neg_neg (mul a b)) (eqv_refl zero) (neg_le_neg h2)

theorem sq_nonneg (a : Q) : Le zero (mul a a) := by
  match qTri zero a with
  | .lt h => exact le_of_lt (mul_pos_of_pos_of_pos h h)
  | .eq h => exact le_congr (eqv_refl zero) (eqv_symm (eqv_trans (mul_congr (eqv_symm h) (eqv_symm h)) (mul_zero zero))) (le_refl zero)
  | .gt h => exact le_of_lt (mul_pos_of_neg_of_neg h h)

theorem sq_pos_of_ne_zero {a : Q} (h : ¬ Eqv a zero) : Lt zero (mul a a) := by
  match qTri zero a with
  | .lt hpos => exact mul_pos_of_pos_of_pos hpos hpos
  | .eq heq => exact False.elim (h (eqv_symm heq))
  | .gt hneg => exact mul_pos_of_neg_of_neg hneg hneg

theorem sub_nonneg_of_le {a b : Q} (h : Le a b) : Le zero (sub b a) :=
  le_congr (add_neg a) (eqv_refl _) (add_le_add_right h (neg a))

theorem le_of_sub_nonneg {a b : Q} (h : Le zero (sub b a)) : Le a b := by
  have h1 := add_le_add_right h a
  have hL : Eqv (add zero a) a := zero_add a
  have hR : Eqv (add (sub b a) a) b :=
    eqv_trans (add_assoc b (neg a) a)
      (eqv_trans (add_congr (eqv_refl b) (eqv_trans (add_comm (neg a) a) (add_neg a))) (add_zero b))
  exact le_congr hL hR h1

theorem abs_nonneg (a : Q) : Le zero (abs a) := by
  unfold abs
  cases ht : natTri a.num.pos a.num.neg with
  | lt hlt => exact le_of_lt (neg_pos_of_neg ((lt_zero_iff a).2 hlt))
  | eq heq => exact (zero_le_iff a).2 (by rw [heq]; exact nat_le_refl _)
  | gt hgt => exact le_of_lt ((zero_lt_iff a).2 hgt)

theorem le_abs (a : Q) : Le a (abs a) := by
  unfold abs
  cases ht : natTri a.num.pos a.num.neg with
  | lt hlt =>
    have h1 : Lt a zero := (lt_zero_iff a).2 hlt
    exact le_of_lt (lt_trans h1 (neg_pos_of_neg h1))
  | eq _ => exact le_refl a
  | gt _ => exact le_refl a

theorem neg_le_abs (a : Q) : Le (neg a) (abs a) := by
  unfold abs
  cases ht : natTri a.num.pos a.num.neg with
  | lt _ => exact le_refl (neg a)
  | eq heq =>
    have hz : Eqv a zero := (eqv_zero_iff a).2 heq
    exact le_congr (eqv_symm (eqv_trans (neg_congr hz) (eqv_refl zero))) (eqv_symm hz) (le_refl zero)
  | gt hgt =>
    have h1 : Lt zero a := (zero_lt_iff a).2 hgt
    exact le_of_lt (lt_trans (neg_neg_of_pos h1) h1)

theorem abs_congr {a b : Q} (h : Eqv a b) : Eqv (abs a) (abs b) := by
  unfold abs
  cases hta : natTri a.num.pos a.num.neg with
  | lt ha =>
    have hlt : Lt a zero := (lt_zero_iff a).2 ha
    have hltb : Lt b zero := lt_congr h (eqv_refl zero) hlt
    cases htb : natTri b.num.pos b.num.neg with
    | lt _ => exact neg_congr h
    | eq hb => exact False.elim (ne_zero_of_neg hltb ((eqv_zero_iff b).2 hb))
    | gt hb => exact False.elim (lt_irrefl zero (lt_trans ((zero_lt_iff b).2 hb) hltb))
  | eq ha =>
    have hza : Eqv a zero := (eqv_zero_iff a).2 ha
    have hzb : Eqv b zero := eqv_trans (eqv_symm h) hza
    cases htb : natTri b.num.pos b.num.neg with
    | lt hb => exact False.elim (ne_zero_of_neg ((lt_zero_iff b).2 hb) hzb)
    | eq _ => exact h
    | gt hb => exact False.elim (ne_zero_of_pos ((zero_lt_iff b).2 hb) hzb)
  | gt ha =>
    have hgt : Lt zero a := (zero_lt_iff a).2 ha
    have hgtb : Lt zero b := lt_congr (eqv_refl zero) h hgt
    cases htb : natTri b.num.pos b.num.neg with
    | lt hb => exact False.elim (lt_irrefl zero (lt_trans hgtb ((lt_zero_iff b).2 hb)))
    | eq hb => exact False.elim (ne_zero_of_pos hgtb ((eqv_zero_iff b).2 hb))
    | gt _ => exact h

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : Le zero c) (h : Le a b) :
    Le (mul c a) (mul c b) := by
  have hdiff : Le zero (sub b a) := sub_nonneg_of_le h
  have hprod : Le zero (mul c (sub b a)) := mul_nonneg_of_nonneg_of_nonneg hc hdiff
  have heq : Eqv (mul c (sub b a)) (sub (mul c b) (mul c a)) :=
    eqv_trans (mul_add c b (neg a)) (add_congr (eqv_refl _) (mul_neg c a))
  exact le_of_sub_nonneg (le_congr (eqv_refl zero) heq hprod)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : Le zero c) (h : Le a b) :
    Le (mul a c) (mul b c) :=
  le_congr (mul_comm c a) (mul_comm c b) (mul_le_mul_of_nonneg_left hc h)

theorem mul_lt_mul_of_pos_left {a b c : Q} (hc : Lt zero c) (h : Lt a b) :
    Lt (mul c a) (mul c b) := by
  have hdiff : Lt zero (sub b a) :=
    lt_congr (add_neg a) (eqv_refl _) (add_lt_add_right h (neg a))
  have hprod : Lt zero (mul c (sub b a)) := mul_pos_of_pos_of_pos hc hdiff
  have heq : Eqv (mul c (sub b a)) (sub (mul c b) (mul c a)) :=
    eqv_trans (mul_add c b (neg a)) (add_congr (eqv_refl _) (mul_neg c a))
  have h3 : Lt zero (sub (mul c b) (mul c a)) := lt_congr (eqv_refl zero) heq hprod
  have h4 := add_lt_add_right h3 (mul c a)
  have hL : Eqv (add zero (mul c a)) (mul c a) := zero_add _
  have hR : Eqv (add (sub (mul c b) (mul c a)) (mul c a)) (mul c b) :=
    eqv_trans (add_assoc _ _ _)
      (eqv_trans (add_congr (eqv_refl _) (eqv_trans (add_comm _ _) (add_neg _))) (add_zero _))
  exact lt_congr hL hR h4

theorem abs_mul_abs (a b : Q) : Eqv (mul (abs a) (abs b)) (abs (mul a b)) := by
  unfold abs
  cases hta : natTri a.num.pos a.num.neg with
  | eq ha =>
    have hza : Eqv a zero := (eqv_zero_iff a).2 ha
    have hzab : Eqv (mul a b) zero := eqv_trans (mul_congr hza (eqv_refl b)) (zero_mul b)
    cases htb : natTri b.num.pos b.num.neg with
    | lt _ =>
      have hL : Eqv (mul a (neg b)) zero := eqv_trans (mul_congr hza (eqv_refl _)) (zero_mul _)
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (ne_zero_of_neg ((lt_zero_iff _).2 hab) hzab)
      | eq _ => exact eqv_trans hL (eqv_symm hzab)
      | gt hab => exact False.elim (ne_zero_of_pos ((zero_lt_iff _).2 hab) hzab)
    | eq _ =>
      have hL : Eqv (mul a b) zero := hzab
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (ne_zero_of_neg ((lt_zero_iff _).2 hab) hzab)
      | eq _ => exact eqv_refl _
      | gt hab => exact False.elim (ne_zero_of_pos ((zero_lt_iff _).2 hab) hzab)
    | gt _ =>
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (ne_zero_of_neg ((lt_zero_iff _).2 hab) hzab)
      | eq _ => exact eqv_refl _
      | gt hab => exact False.elim (ne_zero_of_pos ((zero_lt_iff _).2 hab) hzab)
  | lt ha =>
    have hna : Lt a zero := (lt_zero_iff a).2 ha
    cases htb : natTri b.num.pos b.num.neg with
    | eq hb =>
      have hzb : Eqv b zero := (eqv_zero_iff b).2 hb
      have hzab : Eqv (mul a b) zero := eqv_trans (mul_congr (eqv_refl a) hzb) (mul_zero a)
      have hL : Eqv (mul (neg a) b) zero := eqv_trans (mul_congr (eqv_refl _) hzb) (mul_zero _)
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (ne_zero_of_neg ((lt_zero_iff _).2 hab) hzab)
      | eq _ => exact eqv_trans hL (eqv_symm hzab)
      | gt hab => exact False.elim (ne_zero_of_pos ((zero_lt_iff _).2 hab) hzab)
    | lt hb =>
      have hnb : Lt b zero := (lt_zero_iff b).2 hb
      have hpos : Lt zero (mul a b) := mul_pos_of_neg_of_neg hna hnb
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (lt_irrefl zero (lt_trans hpos ((lt_zero_iff _).2 hab)))
      | eq hab => exact False.elim (ne_zero_of_pos hpos ((eqv_zero_iff _).2 hab))
      | gt _ =>
        exact eqv_trans (neg_mul a (neg b)) (eqv_trans (neg_congr (mul_neg a b)) (neg_neg _))
    | gt hb =>
      have hpb : Lt zero b := (zero_lt_iff b).2 hb
      have hneg : Lt (mul a b) zero := mul_neg_of_neg_of_pos hna hpb
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt _ => exact neg_mul a b
      | eq hab => exact False.elim (ne_zero_of_neg hneg ((eqv_zero_iff _).2 hab))
      | gt hab => exact False.elim (lt_irrefl zero (lt_trans ((zero_lt_iff _).2 hab) hneg))
  | gt ha =>
    have hpa : Lt zero a := (zero_lt_iff a).2 ha
    cases htb : natTri b.num.pos b.num.neg with
    | eq hb =>
      have hzb : Eqv b zero := (eqv_zero_iff b).2 hb
      have hzab : Eqv (mul a b) zero := eqv_trans (mul_congr (eqv_refl a) hzb) (mul_zero a)
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (ne_zero_of_neg ((lt_zero_iff _).2 hab) hzab)
      | eq _ => exact eqv_refl _
      | gt hab => exact False.elim (ne_zero_of_pos ((zero_lt_iff _).2 hab) hzab)
    | lt hb =>
      have hnb : Lt b zero := (lt_zero_iff b).2 hb
      have hneg : Lt (mul a b) zero := lt_congr (mul_comm b a) (eqv_refl zero) (mul_neg_of_neg_of_pos hnb hpa)
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt _ => exact mul_neg a b
      | eq hab => exact False.elim (ne_zero_of_neg hneg ((eqv_zero_iff _).2 hab))
      | gt hab => exact False.elim (lt_irrefl zero (lt_trans ((zero_lt_iff _).2 hab) hneg))
    | gt hb =>
      have hpb : Lt zero b := (zero_lt_iff b).2 hb
      have hpos : Lt zero (mul a b) := mul_pos_of_pos_of_pos hpa hpb
      cases htab : natTri (mul a b).num.pos (mul a b).num.neg with
      | lt hab => exact False.elim (lt_irrefl zero (lt_trans hpos ((lt_zero_iff _).2 hab)))
      | eq hab => exact False.elim (ne_zero_of_pos hpos ((eqv_zero_iff _).2 hab))
      | gt _ => exact eqv_refl _

theorem neg_abs_mul_sq_add_le (c x y : Q) :
    Le (mul (neg (abs c)) (add (mul x x) (mul y y)))
       (add (mul c (mul x y)) (mul c (mul x y))) := by
  -- Proof: |c|*(x^2 + y^2) + 2*c*x*y = |c|*(x^2 + y^2 - 2|x||y|) + 2*(|c|*|x|*|y| + c*x*y) ≥ 0
  have hsq : Le zero (mul (sub (abs x) (abs y)) (sub (abs x) (abs y))) := sq_nonneg _
  have hxx : Eqv (mul (abs x) (abs x)) (mul x x) := by
    unfold abs
    cases natTri x.num.pos x.num.neg with
    | lt _ => exact eqv_trans (neg_mul x (neg x)) (eqv_trans (neg_congr (mul_neg x x)) (neg_neg _))
    | eq _ => exact eqv_refl _
    | gt _ => exact eqv_refl _
  have hyy : Eqv (mul (abs y) (abs y)) (mul y y) := by
    unfold abs
    cases natTri y.num.pos y.num.neg with
    | lt _ => exact eqv_trans (neg_mul y (neg y)) (eqv_trans (neg_congr (mul_neg y y)) (neg_neg _))
    | eq _ => exact eqv_refl _
    | gt _ => exact eqv_refl _
  have hexp : Eqv (mul (sub (abs x) (abs y)) (sub (abs x) (abs y)))
                  (sub (add (mul x x) (mul y y)) (add (mul (abs x) (abs y)) (mul (abs x) (abs y)))) := by
    have s1 := add_mul (abs x) (neg (abs y)) (sub (abs x) (abs y))
    have s2 := add_congr (mul_add (abs x) (abs x) (neg (abs y))) (mul_add (neg (abs y)) (abs x) (neg (abs y)))
    have s3a : Eqv (mul (abs x) (neg (abs y))) (neg (mul (abs x) (abs y))) := mul_neg _ _
    have s3b : Eqv (mul (neg (abs y)) (abs x)) (neg (mul (abs x) (abs y))) :=
      eqv_trans (neg_mul _ _) (neg_congr (mul_comm _ _))
    have s3c : Eqv (mul (neg (abs y)) (neg (abs y))) (mul y y) :=
      eqv_trans (neg_mul _ _) (eqv_trans (neg_congr (mul_neg _ _)) (eqv_trans (neg_neg _) hyy))
    have s3 := add_congr (add_congr hxx s3a) (add_congr s3b s3c)
    -- (x^2 + -p) + (-p + y^2) ≈ (x^2 + y^2) + -(p + p)
    let p := mul (abs x) (abs y)
    have s4 : Eqv (add (add (mul x x) (neg p)) (add (neg p) (mul y y)))
                  (sub (add (mul x x) (mul y y)) (add p p)) := by
      have t1 := add_assoc (mul x x) (neg p) (add (neg p) (mul y y))
      have t2 := add_congr (eqv_refl (mul x x))
        (eqv_trans (eqv_symm (add_assoc (neg p) (neg p) (mul y y)))
          (add_comm (add (neg p) (neg p)) (mul y y)))
      have t3 := eqv_symm (add_assoc (mul x x) (mul y y) (add (neg p) (neg p)))
      have t4 := add_congr (eqv_refl (add (mul x x) (mul y y))) (eqv_symm (neg_add p p))
      exact eqv_trans t1 (eqv_trans t2 (eqv_trans t3 t4))
    exact eqv_trans s1 (eqv_trans s2 (eqv_trans s3 s4))
  have hamgm : Le (add (mul (abs x) (abs y)) (mul (abs x) (abs y))) (add (mul x x) (mul y y)) :=
    le_of_sub_nonneg (le_congr (eqv_refl zero) hexp hsq)
  have h1 : Le (mul (abs c) (add (mul (abs x) (abs y)) (mul (abs x) (abs y))))
               (mul (abs c) (add (mul x x) (mul y y))) :=
    mul_le_mul_of_nonneg_left (abs_nonneg c) hamgm
  have h2 : Le (neg (mul c (mul x y))) (mul (abs c) (mul (abs x) (abs y))) := by
    have ha1 := neg_le_abs (mul c (mul x y))
    have ha2 : Eqv (abs (mul c (mul x y))) (mul (abs c) (mul (abs x) (abs y))) :=
      eqv_trans (eqv_symm (abs_mul_abs c (mul x y)))
        (mul_congr (eqv_refl (abs c)) (eqv_symm (abs_mul_abs x y)))
    exact le_congr (eqv_refl _) ha2 ha1
  have h3 : Le (add (neg (mul c (mul x y))) (neg (mul c (mul x y))))
               (add (mul (abs c) (mul (abs x) (abs y))) (mul (abs c) (mul (abs x) (abs y)))) :=
    add_le_add h2 h2
  have h4 : Le (neg (add (mul c (mul x y)) (mul c (mul x y))))
               (mul (abs c) (add (mul (abs x) (abs y)) (mul (abs x) (abs y)))) :=
    le_congr (eqv_symm (neg_add _ _)) (eqv_symm (mul_add _ _ _)) h3
  have h5 : Le (neg (add (mul c (mul x y)) (mul c (mul x y))))
               (mul (abs c) (add (mul x x) (mul y y))) :=
    le_trans h4 h1
  have h6 := neg_le_neg h5
  exact le_congr (eqv_symm (neg_mul _ _)) (neg_neg _) h6

theorem abs_mul_sq_add_ge (c x y : Q) :
    Le (add (mul c (mul x y)) (mul c (mul x y)))
       (mul (abs c) (add (mul x x) (mul y y))) := by
  have h := neg_le_neg (neg_abs_mul_sq_add_le (neg c) x y)
  have habs_neg : Eqv (abs (neg c)) (abs c) := by
    unfold abs
    cases htc : natTri c.num.pos c.num.neg with
    | lt hlt =>
      have hgt : (neg c).num.neg < (neg c).num.pos := hlt
      cases htnc : natTri (neg c).num.pos (neg c).num.neg with
      | lt h' => exact False.elim (nat_not_lt_self _ (nat_lt_trans hgt h'))
      | eq h' => rw [h'] at hgt; exact False.elim (nat_not_lt_self _ hgt)
      | gt _ => exact eqv_refl _
    | eq heq =>
      cases htnc : natTri (neg c).num.pos (neg c).num.neg with
      | lt h' => rw [show (neg c).num.pos = c.num.neg from rfl, show (neg c).num.neg = c.num.pos from rfl, heq] at h'; exact False.elim (nat_not_lt_self _ h')
      | eq _ => exact eqv_trans (neg_congr ((eqv_zero_iff c).2 heq)) (eqv_symm ((eqv_zero_iff c).2 heq))
      | gt h' => rw [show (neg c).num.pos = c.num.neg from rfl, show (neg c).num.neg = c.num.pos from rfl, heq] at h'; exact False.elim (nat_not_lt_self _ h')
    | gt hgt =>
      have hlt : (neg c).num.pos < (neg c).num.neg := hgt
      cases htnc : natTri (neg c).num.pos (neg c).num.neg with
      | lt _ => exact neg_neg c
      | eq h' => rw [h'] at hlt; exact False.elim (nat_not_lt_self _ hlt)
      | gt h' => exact False.elim (nat_not_lt_self _ (nat_lt_trans hlt h'))
  have hL : Eqv (neg (add (mul (neg c) (mul x y)) (mul (neg c) (mul x y))))
                (add (mul c (mul x y)) (mul c (mul x y))) :=
    eqv_trans (neg_add _ _) (add_congr (eqv_trans (neg_congr (neg_mul _ _)) (neg_neg _))
                                       (eqv_trans (neg_congr (neg_mul _ _)) (neg_neg _)))
  have hR : Eqv (neg (mul (neg (abs (neg c))) (add (mul x x) (mul y y))))
                (mul (abs c) (add (mul x x) (mul y y))) :=
    eqv_trans (neg_congr (neg_mul _ _)) (eqv_trans (neg_neg _) (mul_congr habs_neg (eqv_refl _)))
  exact le_congr hL hR h

/-! ### 6. Reflective `QExpr` ring prover and division field lemmas (zero axioms) -/

inductive QExpr : Type where
  | const : Nat → QExpr
  | var : Nat → QExpr
  | neg : QExpr → QExpr
  | add : QExpr → QExpr → QExpr
  | sub : QExpr → QExpr → QExpr
  | mul : QExpr → QExpr → QExpr

def QExpr.eval (env : Nat → Q) : QExpr → Q
  | .const c => Q.ofNat c
  | .var i => env i
  | .neg a => Q.neg (a.eval env)
  | .add a b => Q.add (a.eval env) (b.eval env)
  | .sub a b => Q.sub (a.eval env) (b.eval env)
  | .mul a b => Q.mul (a.eval env) (b.eval env)

structure NTriple where
  p : NExpr
  n : NExpr
  d : NExpr

def QExpr.toTriple : QExpr → NTriple
  | .const c => ⟨.const c, .const 0, .const 1⟩
  | .var i => ⟨.var (3 * i), .var (3 * i + 1), .var (3 * i + 2)⟩
  | .neg a => let t := a.toTriple; ⟨t.n, t.p, t.d⟩
  | .add a b =>
    let ta := a.toTriple; let tb := b.toTriple
    ⟨.add (.mul ta.p tb.d) (.mul tb.p ta.d),
     .add (.mul ta.n tb.d) (.mul tb.n ta.d),
     .mul ta.d tb.d⟩
  | .sub a b =>
    let ta := a.toTriple; let tb := b.toTriple
    ⟨.add (.mul ta.p tb.d) (.mul tb.n ta.d),
     .add (.mul ta.n tb.d) (.mul tb.p ta.d),
     .mul ta.d tb.d⟩
  | .mul a b =>
    let ta := a.toTriple; let tb := b.toTriple
    ⟨.add (.mul ta.p tb.p) (.mul ta.n tb.n),
     .add (.mul ta.p tb.n) (.mul ta.n tb.p),
     .mul ta.d tb.d⟩

def envTriple (env : Nat → Q) : Nat → Nat
  | 0 => (env 0).num.pos
  | 1 => (env 0).num.neg
  | 2 => (env 0).d
  | Nat.succ (Nat.succ (Nat.succ k)) => envTriple (fun i => env (i + 1)) k

theorem envTriple_0 (env : Nat → Q) (i : Nat) : envTriple env (3 * i) = (env i).num.pos := by
  induction i generalizing env with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * Nat.succ k = Nat.succ (Nat.succ (Nat.succ (3 * k))) := rfl
    rw [hstep]
    exact ih (fun j => env (j + 1))

theorem envTriple_1 (env : Nat → Q) (i : Nat) : envTriple env (3 * i + 1) = (env i).num.neg := by
  induction i generalizing env with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * Nat.succ k + 1 = Nat.succ (Nat.succ (Nat.succ (3 * k + 1))) := rfl
    rw [hstep]
    exact ih (fun j => env (j + 1))

theorem envTriple_2 (env : Nat → Q) (i : Nat) : envTriple env (3 * i + 2) = (env i).d := by
  induction i generalizing env with
  | zero => rfl
  | succ k ih =>
    have hstep : 3 * Nat.succ k + 2 = Nat.succ (Nat.succ (Nat.succ (3 * k + 2))) := rfl
    rw [hstep]
    exact ih (fun j => env (j + 1))

theorem QExpr.eval_toTriple (env : Nat → Q) (e : QExpr) :
    (e.toTriple.p.eval (envTriple env) = (e.eval env).num.pos) ∧
    (e.toTriple.n.eval (envTriple env) = (e.eval env).num.neg) ∧
    (e.toTriple.d.eval (envTriple env) = (e.eval env).d) := by
  induction e with
  | const c => exact ⟨rfl, rfl, rfl⟩
  | var i => exact ⟨envTriple_0 env i, envTriple_1 env i, envTriple_2 env i⟩
  | neg a ih => exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | add a b iha ihb =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp [QExpr.toTriple, QExpr.eval, Q.add, Z.add, Z.mul, Z.ofNat, NExpr.eval]
      rw [iha.1, iha.2.2, ihb.1, ihb.2.2]
    · dsimp [QExpr.toTriple, QExpr.eval, Q.add, Z.add, Z.mul, Z.ofNat, NExpr.eval]
      rw [iha.2.1, iha.2.2, ihb.2.1, ihb.2.2]
      let ev := fun i => match i with | 0 => (a.eval env).num.pos | 1 => (a.eval env).num.neg | 2 => (a.eval env).d | 3 => (b.eval env).num.pos | 4 => (b.eval env).num.neg | _ => (b.eval env).d
      exact nexpr_eq ev
        (.add (.mul (.var 1) (.var 5)) (.mul (.var 4) (.var 2)))
        (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 5)))
              (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.var 2)))) rfl
    · dsimp [QExpr.toTriple, QExpr.eval, NExpr.eval]
      rw [iha.2.2, ihb.2.2, Q.add_d]
  | sub a b iha ihb =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp [QExpr.toTriple, QExpr.eval, Q.sub, Q.add, Q.neg, Z.add, Z.neg', Z.mul, Z.ofNat, NExpr.eval]
      rw [iha.1, iha.2.2, ihb.2.1, ihb.2.2]
      rfl
    · dsimp [QExpr.toTriple, QExpr.eval, Q.sub, Q.add, Q.neg, Z.add, Z.neg', Z.mul, Z.ofNat, NExpr.eval]
      rw [iha.2.1, iha.2.2, ihb.1, ihb.2.2]
      change (a.eval env).num.neg * (b.eval env).d + (b.eval env).num.pos * (a.eval env).d =
             ((a.eval env).num.pos * 0 + (a.eval env).num.neg * (b.eval env).d) +
             ((b.eval env).num.neg * 0 + (b.eval env).num.pos * (a.eval env).d)
      let ev := fun i => match i with | 0 => (a.eval env).num.pos | 1 => (a.eval env).num.neg | 2 => (a.eval env).d | 3 => (b.eval env).num.pos | 4 => (b.eval env).num.neg | _ => (b.eval env).d
      exact nexpr_eq ev
        (.add (.mul (.var 1) (.var 5)) (.mul (.var 3) (.var 2)))
        (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 5)))
              (.add (.mul (.var 4) (.const 0)) (.mul (.var 3) (.var 2)))) rfl
    · dsimp [QExpr.toTriple, QExpr.eval, Q.sub, NExpr.eval]
      rw [iha.2.2, ihb.2.2, Q.add_d]
      rfl
  | mul a b iha ihb =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp [QExpr.toTriple, QExpr.eval, Q.mul, Z.mul, NExpr.eval]
      rw [iha.1, iha.2.1, ihb.1, ihb.2.1]
    · dsimp [QExpr.toTriple, QExpr.eval, Q.mul, Z.mul, NExpr.eval]
      rw [iha.1, iha.2.1, ihb.1, ihb.2.1]
    · dsimp [QExpr.toTriple, QExpr.eval, NExpr.eval]
      rw [iha.2.2, ihb.2.2, Q.mul_d]

theorem qexpr_eqv (env : Nat → Q) (a b : QExpr)
    (h : (NExpr.add (.mul a.toTriple.p b.toTriple.d) (.mul b.toTriple.n a.toTriple.d)).norm =
         (NExpr.add (.mul b.toTriple.p a.toTriple.d) (.mul a.toTriple.n b.toTriple.d)).norm) :
    Eqv (a.eval env) (b.eval env) := by
  have heq := nexpr_eq (envTriple env)
    (.add (.mul a.toTriple.p b.toTriple.d) (.mul b.toTriple.n a.toTriple.d))
    (.add (.mul b.toTriple.p a.toTriple.d) (.mul a.toTriple.n b.toTriple.d)) h
  have ha := a.eval_toTriple env
  have hb := b.eval_toTriple env
  dsimp [NExpr.eval] at heq
  rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2] at heq
  unfold Eqv Z.Eqv Z.mul Z.ofNat
  dsimp only
  let ev := fun i => match i with
    | 0 => (a.eval env).num.pos | 1 => (a.eval env).num.neg | 2 => (a.eval env).d
    | 3 => (b.eval env).num.pos | 4 => (b.eval env).num.neg | _ => (b.eval env).d
  have hL : ((a.eval env).num.pos * (b.eval env).d + (a.eval env).num.neg * 0) +
            ((b.eval env).num.pos * 0 + (b.eval env).num.neg * (a.eval env).d) =
            (a.eval env).num.pos * (b.eval env).d + (b.eval env).num.neg * (a.eval env).d :=
    nexpr_eq ev
      (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.const 0)))
            (.add (.mul (.var 3) (.const 0)) (.mul (.var 4) (.var 2))))
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 4) (.var 2))) rfl
  have hR : ((b.eval env).num.pos * (a.eval env).d + (b.eval env).num.neg * 0) +
            ((a.eval env).num.pos * 0 + (a.eval env).num.neg * (b.eval env).d) =
            (b.eval env).num.pos * (a.eval env).d + (a.eval env).num.neg * (b.eval env).d :=
    nexpr_eq ev
      (.add (.add (.mul (.var 3) (.var 2)) (.mul (.var 4) (.const 0)))
            (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 5))))
      (.add (.mul (.var 3) (.var 2)) (.mul (.var 1) (.var 5))) rfl
  rw [hL, hR]
  exact heq

theorem div_mul_cancel {a b : Q} (hb : ¬ Eqv b zero) : Eqv (mul (div a b) b) a := by
  unfold div
  exact eqv_trans (mul_assoc a (inv b) b)
    (eqv_trans (mul_congr (eqv_refl a) (inv_mul_cancel b hb)) (mul_one a))

theorem mul_div_cancel {a b : Q} (hb : ¬ Eqv b zero) : Eqv (div (mul a b) b) a := by
  unfold div
  exact eqv_trans (mul_assoc a b (inv b))
    (eqv_trans (mul_congr (eqv_refl a) (mul_inv_cancel b hb)) (mul_one a))

theorem mul_cancel_right {a b c : Q} (hc : ¬ Eqv c zero) (h : Eqv (mul a c) (mul b c)) : Eqv a b := by
  have h1 := mul_congr h (eqv_refl (inv c))
  exact eqv_trans (eqv_symm (mul_div_cancel hc)) (eqv_trans h1 (mul_div_cancel hc))

theorem div_eqv_of_cross {a b c d : Q} (hb : ¬ Eqv b zero) (hd : ¬ Eqv d zero)
    (h : Eqv (mul a d) (mul c b)) : Eqv (div a b) (div c d) := by
  apply mul_cancel_right (c := mul b d)
  · intro hbd
    have h1 : Eqv (mul (mul b d) (mul (inv d) (inv b))) one := by
      have s1 := eqv_trans (mul_assoc b d (mul (inv d) (inv b)))
        (mul_congr (eqv_refl b) (eqv_trans (eqv_symm (mul_assoc d (inv d) (inv b)))
          (eqv_trans (mul_congr (mul_inv_cancel d hd) (eqv_refl (inv b))) (one_mul (inv b)))))
      exact eqv_trans s1 (mul_inv_cancel b hb)
    have h2 : Eqv (mul (mul b d) (mul (inv d) (inv b))) zero :=
      eqv_trans (mul_congr hbd (eqv_refl _)) (zero_mul _)
    have h10 : Eqv one zero := eqv_trans (eqv_symm h1) h2
    exact Nat.noConfusion ((eqv_zero_iff one).1 h10)
  · have hL : Eqv (mul (div a b) (mul b d)) (mul a d) :=
      eqv_trans (eqv_symm (mul_assoc (div a b) b d)) (mul_congr (div_mul_cancel hb) (eqv_refl d))
    have hR : Eqv (mul (div c d) (mul b d)) (mul c b) :=
      eqv_trans (mul_congr (eqv_refl (div c d)) (mul_comm b d))
        (eqv_trans (eqv_symm (mul_assoc (div c d) d b)) (mul_congr (div_mul_cancel hd) (eqv_refl b)))
    exact eqv_trans hL (eqv_trans h (eqv_symm hR))

theorem inv_pos_of_pos {a : Q} (ha : Lt zero a) : Lt zero (inv a) := by
  unfold inv
  cases ht : natTri a.num.pos a.num.neg with
  | eq heq => exact False.elim (ne_zero_of_pos ha ((eqv_zero_iff a).2 heq))
  | lt hlt => exact False.elim (lt_irrefl zero (lt_trans ha ((lt_zero_iff a).2 hlt)))
  | gt _ =>
    apply (zero_lt_iff _).2
    exact d_pos a

theorem div_pos_of_pos_of_pos {a b : Q} (ha : Lt zero a) (hb : Lt zero b) : Lt zero (div a b) :=
  mul_pos_of_pos_of_pos ha (inv_pos_of_pos hb)

theorem div_neg_of_neg_of_pos {a b : Q} (ha : Lt a zero) (hb : Lt zero b) : Lt (div a b) zero :=
  mul_neg_of_neg_of_pos ha (inv_pos_of_pos hb)

theorem div_mul_div (a b c d : Q) (hb : ¬ Eqv b zero) (hd : ¬ Eqv d zero) :
    Eqv (mul (div a b) (div c d)) (div (mul a c) (mul b d)) := by
  have hbd : ¬ Eqv (mul b d) zero := by
    intro h0
    have h1 : Eqv (mul (mul b d) (mul (inv d) (inv b))) one :=
      eqv_trans (mul_assoc b d _) (eqv_trans (mul_congr (eqv_refl b)
        (eqv_trans (eqv_symm (mul_assoc d (inv d) (inv b)))
          (eqv_trans (mul_congr (mul_inv_cancel d hd) (eqv_refl _)) (one_mul _)))) (mul_inv_cancel b hb))
    have h2 : Eqv (mul (mul b d) (mul (inv d) (inv b))) zero :=
      eqv_trans (mul_congr h0 (eqv_refl _)) (zero_mul _)
    exact Nat.noConfusion ((eqv_zero_iff one).1 (eqv_trans (eqv_symm h1) h2))
  apply mul_cancel_right (c := mul b d) hbd
  have hL : Eqv (mul (mul (div a b) (div c d)) (mul b d)) (mul a c) := by
    have s1 := qexpr_eqv (fun i => match i with | 0 => div a b | 1 => div c d | 2 => b | _ => d)
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) rfl
    exact eqv_trans s1 (mul_congr (div_mul_cancel hb) (div_mul_cancel hd))
  exact eqv_trans hL (eqv_symm (div_mul_cancel hbd))

theorem div_add_div_same (a b c : Q) : Eqv (add (div a c) (div b c)) (div (add a b) c) :=
  eqv_symm (add_mul a b (inv c))

theorem div_neg_num (a b : Q) : Eqv (div (neg a) b) (neg (div a b)) :=
  neg_mul a (inv b)

theorem div_eqv_zero_of_num_zero {a b : Q} (ha : Eqv a zero) : Eqv (div a b) zero :=
  eqv_trans (mul_congr ha (eqv_refl (inv b))) (zero_mul (inv b))

end Q
end BiruniMorse
