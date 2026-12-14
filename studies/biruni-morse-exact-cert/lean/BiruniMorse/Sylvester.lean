/-
  BiruniMorse.Sylvester
  ---------------------
  Zero-axiom (`[]`) pure-`Init` formalization of exact rational quadratic-form
  certification for `optifab` stiffness matrices:
    1. Finite sums, matrices, vectors, and quadratic-form congruence `x^T (P^T H P) x = (Px)^T H (Px)`.
    2. Constructive Gaussian elimination kernel theorem (`exists_nonzero_kernel`):
       for any `r < c` and `M : Fin r → Fin c → Q`, there exists nonzero `v` with `M v = 0`.
    3. Full arbitrary-dimension Sylvester's Law of Inertia (`sylvester_inertia_eq`,
       `sylvester_inertia_of_congruent_diags`): any two congruent diagonalizations of a
       symmetric rational matrix have identical `(n_pos, n_zero, n_neg)` inertia triples.
    4. Definiteness and buckling-mode witnesses (`posDef_of_all_pos_diag`,
       `negDef_of_all_neg_diag`, `saddle_witness_of_neg_diag`).
    5. Exact 2×2 zero-diagonal Lagrange hyperbolic lift (`hyperbolic_2x2_lagrange_lift`).
    6. Arbitrary-dimension mixed-sign Gershgorin disc separation inertia theorem
       (`gershgorin_mixed_sign_inertia`), formally certifying interval-box stiffness stability
       and buckling across positive-definite, negative-definite, and indefinite boxes.
-/

import BiruniMorse.Arith
import BiruniMorse.Biruni

namespace BiruniMorse
namespace Sylvester

/-! ### 1. Zero-axiom `Nat`/`Fin` combinators and finite sums over `Q` -/

theorem nat_not_lt_zero (a : Nat) : ¬ (a < 0) := fun h => nomatch h

inductive NatEqRes (a b : Nat) : Type
  | eq : a = b → NatEqRes a b
  | ne : a ≠ b → NatEqRes a b

def natDecEq : (a b : Nat) → NatEqRes a b
  | 0, 0 => NatEqRes.eq rfl
  | 0, Nat.succ _ => NatEqRes.ne (fun h => Nat.noConfusion h)
  | Nat.succ _, 0 => NatEqRes.ne (fun h => Nat.noConfusion h)
  | Nat.succ a, Nat.succ b =>
    match natDecEq a b with
    | NatEqRes.eq h => NatEqRes.eq (congrArg Nat.succ h)
    | NatEqRes.ne h => NatEqRes.ne (fun hs => h (Nat.noConfusion hs id))

def fin0 (n : Nat) : Fin (n + 1) := ⟨0, nat_succ_le_succ (nat_zero_le n)⟩
def finSucc {n : Nat} (i : Fin n) : Fin (n + 1) := ⟨Nat.succ i.val, nat_succ_le_succ i.isLt⟩

def finCases {n : Nat} {P : Fin (n + 1) → Sort u}
    (h0 : P (fin0 n)) (hs : ∀ i : Fin n, P (finSucc i)) : ∀ i : Fin (n + 1), P i
  | ⟨0, _⟩ => h0
  | ⟨Nat.succ k, hk⟩ => hs ⟨k, nat_le_of_succ_le_succ hk⟩

def finElim0 {α : Sort u} (i : Fin 0) : α :=
  False.elim (nat_not_lt_zero i.val i.isLt)

def Vec (n : Nat) : Type := Fin n → Q
def Mat (n : Nat) : Type := Fin n → Fin n → Q

def Vec.Eqv {n : Nat} (u v : Vec n) : Prop := ∀ i : Fin n, Q.Eqv (u i) (v i)
def Mat.Eqv {n : Nat} (A B : Mat n) : Prop := ∀ i j : Fin n, Q.Eqv (A i j) (B i j)
def VecNonzero {n : Nat} (v : Vec n) : Prop := ∃ i : Fin n, ¬ Q.Eqv (v i) Q.zero

def qDelta {n : Nat} (i j : Fin n) : Q :=
  match natDecEq i.val j.val with
  | NatEqRes.eq _ => Q.one
  | NatEqRes.ne _ => Q.zero

theorem qDelta_self {n : Nat} (i : Fin n) : Q.Eqv (qDelta i i) Q.one := by
  unfold qDelta
  cases natDecEq i.val i.val with
  | eq _ => exact Q.eqv_refl Q.one
  | ne hne => exact False.elim (hne rfl)

theorem qDelta_ne {n : Nat} {i j : Fin n} (h : i.val ≠ j.val) : Q.Eqv (qDelta i j) Q.zero := by
  unfold qDelta
  cases natDecEq i.val j.val with
  | eq heq => exact False.elim (h heq)
  | ne _ => exact Q.eqv_refl Q.zero

theorem qDelta_symm {n : Nat} (i j : Fin n) : Q.Eqv (qDelta i j) (qDelta j i) := by
  unfold qDelta
  cases natDecEq i.val j.val with
  | eq h =>
    cases natDecEq j.val i.val with
    | eq _ => exact Q.eqv_refl Q.one
    | ne hne => exact False.elim (hne h.symm)
  | ne h =>
    cases natDecEq j.val i.val with
    | eq heq => exact False.elim (h heq.symm)
    | ne _ => exact Q.eqv_refl Q.zero

theorem qDelta_finSucc {n : Nat} (i j : Fin n) :
    qDelta (finSucc i) (finSucc j) = qDelta i j := by
  unfold qDelta finSucc
  cases natDecEq (Nat.succ i.val) (Nat.succ j.val) with
  | eq h =>
    have hij : i.val = j.val := Nat.noConfusion h id
    cases natDecEq i.val j.val with
    | eq _ => rfl
    | ne hne => exact False.elim (hne hij)
  | ne h =>
    cases natDecEq i.val j.val with
    | eq heq => exact False.elim (h (congrArg Nat.succ heq))
    | ne _ => rfl

def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => Q.zero
  | Nat.succ n, f => Q.add (f (fin0 n)) (sumFin (fun i : Fin n => f (finSucc i)))

theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, Q.Eqv (f i) (g i)) :
    Q.Eqv (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ n ih => exact Q.add_congr (h (fin0 n)) (ih (fun i => h (finSucc i)))

theorem sumFin_zero (n : Nat) : Q.Eqv (sumFin (fun _ : Fin n => Q.zero)) Q.zero := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ n ih => exact Q.eqv_trans (Q.add_congr (Q.eqv_refl Q.zero) ih) (Q.add_zero Q.zero)

theorem sumFin_add {n : Nat} (f g : Fin n → Q) :
    Q.Eqv (sumFin (fun i => Q.add (f i) (g i))) (Q.add (sumFin f) (sumFin g)) := by
  induction n with
  | zero => exact Q.eqv_symm (Q.add_zero Q.zero)
  | succ n ih =>
    have hstep := Q.add_congr (Q.eqv_refl (Q.add (f (fin0 n)) (g (fin0 n)))) (ih (fun i => f (finSucc i)) (fun i => g (finSucc i)))
    have hrearr : Q.Eqv
        (Q.add (Q.add (f (fin0 n)) (g (fin0 n))) (Q.add (sumFin (fun i => f (finSucc i))) (sumFin (fun i => g (finSucc i)))))
        (Q.add (Q.add (f (fin0 n)) (sumFin (fun i => f (finSucc i)))) (Q.add (g (fin0 n)) (sumFin (fun i => g (finSucc i))))) :=
      Q.qexpr_eqv (fun i => match i with
        | 0 => f (fin0 n) | 1 => g (fin0 n)
        | 2 => sumFin (fun j => f (finSucc j)) | _ => sumFin (fun j => g (finSucc j)))
        (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) rfl
    exact Q.eqv_trans hstep hrearr

theorem sumFin_neg {n : Nat} (f : Fin n → Q) :
    Q.Eqv (sumFin (fun i => Q.neg (f i))) (Q.neg (sumFin f)) := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ n ih =>
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (ih (fun i => f (finSucc i))))
      (Q.eqv_symm (Q.neg_add _ _))

theorem sumFin_sub {n : Nat} (f g : Fin n → Q) :
    Q.Eqv (sumFin (fun i => Q.sub (f i) (g i))) (Q.sub (sumFin f) (sumFin g)) :=
  Q.eqv_trans (sumFin_add f (fun i => Q.neg (g i)))
    (Q.add_congr (Q.eqv_refl _) (sumFin_neg g))

theorem sumFin_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    Q.Eqv (sumFin (fun i => Q.mul c (f i))) (Q.mul c (sumFin f)) := by
  induction n with
  | zero => exact Q.eqv_symm (Q.mul_zero c)
  | succ n ih =>
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (ih (fun i => f (finSucc i))))
      (Q.eqv_symm (Q.mul_add c _ _))

theorem sumFin_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    Q.Eqv (sumFin (fun i => Q.mul (f i) c)) (Q.mul (sumFin f) c) := by
  induction n with
  | zero => exact Q.eqv_symm (Q.zero_mul c)
  | succ n ih =>
    exact Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (ih (fun i => f (finSucc i))))
      (Q.eqv_symm (Q.add_mul _ _ c))

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Q) :
    Q.Eqv (sumFin (fun i => sumFin (fun j => f i j)))
          (sumFin (fun j => sumFin (fun i => f i j))) := by
  induction m with
  | zero => exact Q.eqv_symm (sumFin_zero n)
  | succ m ih =>
    have h1 := Q.add_congr (Q.eqv_refl (sumFin (fun j => f (fin0 m) j)))
      (ih (fun i j => f (finSucc i) j))
    exact Q.eqv_trans h1 (Q.eqv_symm (sumFin_add (fun j => f (fin0 m) j) (fun j => sumFin (fun i => f (finSucc i) j))))

theorem sumFin_le {n : Nat} {f g : Fin n → Q} (h : ∀ i, Q.Le (f i) (g i)) :
    Q.Le (sumFin f) (sumFin g) := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ n ih => exact Q.add_le_add (h (fin0 n)) (ih (fun i => h (finSucc i)))

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, Q.Le Q.zero (f i)) :
    Q.Le Q.zero (sumFin f) :=
  Q.le_congr (sumFin_zero n) (Q.eqv_refl _) (sumFin_le h)

theorem sumFin_nonpos {n : Nat} {f : Fin n → Q} (h : ∀ i, Q.Le (f i) Q.zero) :
    Q.Le (sumFin f) Q.zero :=
  Q.le_congr (Q.eqv_refl _) (sumFin_zero n) (sumFin_le h)

theorem sumFin_pos_of_exists_pos {n : Nat} {f : Fin n → Q}
    (hge : ∀ i, Q.Le Q.zero (f i)) (hex : ∃ i, Q.Lt Q.zero (f i)) :
    Q.Lt Q.zero (sumFin f) := by
  induction n with
  | zero =>
    match hex with
    | ⟨i, _⟩ => exact finElim0 i
  | succ n ih =>
    match hex with
    | ⟨⟨0, _⟩, hpos⟩ =>
      exact Q.add_pos_of_pos_of_nonneg hpos (sumFin_nonneg (fun j => hge (finSucc j)))
    | ⟨⟨Nat.succ k, hk⟩, hpos⟩ =>
      exact Q.add_pos_of_nonneg_of_pos (hge (fin0 n))
        (ih (fun j => hge (finSucc j)) ⟨⟨k, nat_le_of_succ_le_succ hk⟩, hpos⟩)

theorem sumFin_neg_of_exists_neg {n : Nat} {f : Fin n → Q}
    (hle : ∀ i, Q.Le (f i) Q.zero) (hex : ∃ i, Q.Lt (f i) Q.zero) :
    Q.Lt (sumFin f) Q.zero := by
  induction n with
  | zero =>
    match hex with
    | ⟨i, _⟩ => exact finElim0 i
  | succ n ih =>
    match hex with
    | ⟨⟨0, _⟩, hneg⟩ =>
      exact Q.add_neg_of_neg_of_nonpos hneg (sumFin_nonpos (fun j => hle (finSucc j)))
    | ⟨⟨Nat.succ k, hk⟩, hneg⟩ =>
      exact Q.add_neg_of_nonpos_of_neg (hle (fin0 n))
        (ih (fun j => hle (finSucc j)) ⟨⟨k, nat_le_of_succ_le_succ hk⟩, hneg⟩)

theorem sumFin_delta_left {n : Nat} (f : Fin n → Q) (k : Fin n) :
    Q.Eqv (sumFin (fun i => Q.mul (qDelta k i) (f i))) (f k) := by
  induction n with
  | zero => exact finElim0 k
  | succ n ih =>
    match k with
    | ⟨0, _⟩ =>
      have hhead : Q.Eqv (Q.mul (qDelta (fin0 n) (fin0 n)) (f (fin0 n))) (f (fin0 n)) :=
        Q.eqv_trans (Q.mul_congr (qDelta_self (fin0 n)) (Q.eqv_refl _)) (Q.one_mul _)
      have htail : Q.Eqv (sumFin (fun j : Fin n => Q.mul (qDelta (fin0 n) (finSucc j)) (f (finSucc j)))) Q.zero := by
        have h0 : ∀ j : Fin n, Q.Eqv (Q.mul (qDelta (fin0 n) (finSucc j)) (f (finSucc j))) Q.zero := by
          intro j
          have hd : Q.Eqv (qDelta (fin0 n) (finSucc j)) Q.zero :=
            qDelta_ne (fun h => Nat.noConfusion h)
          exact Q.eqv_trans (Q.mul_congr hd (Q.eqv_refl _)) (Q.zero_mul _)
        exact Q.eqv_trans (sumFin_congr h0) (sumFin_zero n)
      exact Q.eqv_trans (Q.add_congr hhead htail) (Q.add_zero _)
    | ⟨Nat.succ k', hk⟩ =>
      have hhead : Q.Eqv (Q.mul (qDelta (finSucc ⟨k', nat_le_of_succ_le_succ hk⟩) (fin0 n)) (f (fin0 n))) Q.zero :=
        Q.eqv_trans (Q.mul_congr (qDelta_ne (fun h => Nat.noConfusion h)) (Q.eqv_refl _)) (Q.zero_mul _)
      have htail : Q.Eqv
          (sumFin (fun j : Fin n => Q.mul (qDelta (finSucc ⟨k', nat_le_of_succ_le_succ hk⟩) (finSucc j)) (f (finSucc j))))
          (f (finSucc ⟨k', nat_le_of_succ_le_succ hk⟩)) := by
        have hcongr : ∀ j : Fin n,
            Q.Eqv (Q.mul (qDelta (finSucc ⟨k', nat_le_of_succ_le_succ hk⟩) (finSucc j)) (f (finSucc j)))
                  (Q.mul (qDelta ⟨k', nat_le_of_succ_le_succ hk⟩ j) (f (finSucc j))) := by
          intro j
          rw [qDelta_finSucc]
          exact Q.eqv_refl _
        exact Q.eqv_trans (sumFin_congr hcongr) (ih (fun j => f (finSucc j)) ⟨k', nat_le_of_succ_le_succ hk⟩)
      exact Q.eqv_trans (Q.add_congr hhead htail) (Q.zero_add _)

theorem sumFin_delta_right {n : Nat} (f : Fin n → Q) (k : Fin n) :
    Q.Eqv (sumFin (fun i => Q.mul (f i) (qDelta i k))) (f k) := by
  have hc : ∀ i : Fin n, Q.Eqv (Q.mul (f i) (qDelta i k)) (Q.mul (qDelta k i) (f i)) := fun i =>
    Q.eqv_trans (Q.mul_comm (f i) (qDelta i k)) (Q.mul_congr (qDelta_symm i k) (Q.eqv_refl (f i)))
  exact Q.eqv_trans (sumFin_congr hc) (sumFin_delta_left f k)

/-! ### 2. Matrices, Vectors, Quadratic Forms & Congruence -/

def dot {n : Nat} (u v : Vec n) : Q := sumFin (fun i => Q.mul (u i) (v i))

def matVec {m n : Nat} (A : Fin m → Fin n → Q) (x : Vec n) : Vec m :=
  fun i => sumFin (fun j => Q.mul (A i j) (x j))

def matMul {l m n : Nat} (A : Fin l → Fin m → Q) (B : Fin m → Fin n → Q) : Fin l → Fin n → Q :=
  fun i k => sumFin (fun j => Q.mul (A i j) (B j k))

def matTrans {m n : Nat} (A : Fin m → Fin n → Q) : Fin n → Fin m → Q :=
  fun j i => A i j

def matCong {n : Nat} (P H : Mat n) : Mat n := matMul (matTrans P) (matMul H P)

def quadForm {n : Nat} (H : Mat n) (x : Vec n) : Q := dot x (matVec H x)

def diagMat {n : Nat} (d : Vec n) : Mat n := fun i j => Q.mul (d i) (qDelta i j)

def IsSymmetric {n : Nat} (H : Mat n) : Prop := ∀ i j : Fin n, Q.Eqv (H i j) (H j i)

def IsId {n : Nat} (A : Mat n) : Prop := ∀ i j : Fin n, Q.Eqv (A i j) (qDelta i j)

def basisVec {n : Nat} (k : Fin n) : Vec n := fun i => qDelta i k

theorem dot_congr {n : Nat} {u1 u2 v1 v2 : Vec n} (hu : Vec.Eqv u1 u2) (hv : Vec.Eqv v1 v2) :
    Q.Eqv (dot u1 v1) (dot u2 v2) :=
  sumFin_congr (fun i => Q.mul_congr (hu i) (hv i))

theorem matVec_congr {m n : Nat} {A B : Fin m → Fin n → Q} {x y : Vec n}
    (hA : ∀ i j, Q.Eqv (A i j) (B i j)) (hx : Vec.Eqv x y) :
    Vec.Eqv (matVec A x) (matVec B y) :=
  fun i => sumFin_congr (fun j => Q.mul_congr (hA i j) (hx j))

theorem quadForm_congr {n : Nat} {H1 H2 : Mat n} {x y : Vec n}
    (hH : Mat.Eqv H1 H2) (hx : Vec.Eqv x y) :
    Q.Eqv (quadForm H1 x) (quadForm H2 y) :=
  dot_congr hx (matVec_congr hH hx)

theorem matVec_mul {l m n : Nat} (A : Fin l → Fin m → Q) (B : Fin m → Fin n → Q) (x : Vec n) :
    Vec.Eqv (matVec (matMul A B) x) (matVec A (matVec B x)) := by
  intro i
  unfold matVec matMul
  have h1 : Q.Eqv
      (sumFin (fun k => Q.mul (sumFin (fun j => Q.mul (A i j) (B j k))) (x k)))
      (sumFin (fun k => sumFin (fun j => Q.mul (Q.mul (A i j) (B j k)) (x k)))) :=
    sumFin_congr (fun k => Q.eqv_symm (sumFin_mul_right (fun j => Q.mul (A i j) (B j k)) (x k)))
  have h2 := sumFin_comm (fun k j => Q.mul (Q.mul (A i j) (B j k)) (x k))
  have h3 : Q.Eqv
      (sumFin (fun j => sumFin (fun k => Q.mul (Q.mul (A i j) (B j k)) (x k))))
      (sumFin (fun j => Q.mul (A i j) (sumFin (fun k => Q.mul (B j k) (x k))))) :=
    sumFin_congr (fun j =>
      Q.eqv_trans (sumFin_congr (fun k => Q.mul_assoc (A i j) (B j k) (x k)))
        (sumFin_mul_left (A i j) (fun k => Q.mul (B j k) (x k))))
  exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

theorem matMul_assoc {a b c d : Nat}
    (A : Fin a → Fin b → Q) (B : Fin b → Fin c → Q) (C : Fin c → Fin d → Q) :
    ∀ i l, Q.Eqv (matMul (matMul A B) C i l) (matMul A (matMul B C) i l) := by
  intro i l
  exact matVec_mul A B (fun k => C k l) i

theorem matMul_congr {a b c : Nat} {A1 A2 : Fin a → Fin b → Q} {B1 B2 : Fin b → Fin c → Q}
    (hA : ∀ i j, Q.Eqv (A1 i j) (A2 i j)) (hB : ∀ j k, Q.Eqv (B1 j k) (B2 j k)) :
    ∀ i k, Q.Eqv (matMul A1 B1 i k) (matMul A2 B2 i k) :=
  fun i k => sumFin_congr (fun j => Q.mul_congr (hA i j) (hB j k))

theorem matTrans_mul {a b c : Nat} (A : Fin a → Fin b → Q) (B : Fin b → Fin c → Q) :
    ∀ i k, Q.Eqv (matTrans (matMul A B) i k) (matMul (matTrans B) (matTrans A) i k) := by
  intro i k
  unfold matTrans matMul
  exact sumFin_congr (fun j => Q.mul_comm (A k j) (B j i))

theorem matMul_id_left {n : Nat} {I A : Mat n} (hI : IsId I) : Mat.Eqv (matMul I A) A := by
  intro i k
  unfold matMul
  have hc : ∀ j, Q.Eqv (Q.mul (I i j) (A j k)) (Q.mul (qDelta i j) (A j k)) :=
    fun j => Q.mul_congr (hI i j) (Q.eqv_refl _)
  exact Q.eqv_trans (sumFin_congr hc) (sumFin_delta_left (fun j => A j k) i)

theorem matMul_id_right {n : Nat} {A I : Mat n} (hI : IsId I) : Mat.Eqv (matMul A I) A := by
  intro i k
  unfold matMul
  have hc : ∀ j, Q.Eqv (Q.mul (A i j) (I j k)) (Q.mul (A i j) (qDelta j k)) :=
    fun j => Q.mul_congr (Q.eqv_refl _) (hI j k)
  exact Q.eqv_trans (sumFin_congr hc) (sumFin_delta_right (fun j => A i j) k)

theorem matTrans_id {n : Nat} {I : Mat n} (hI : IsId I) : IsId (matTrans I) :=
  fun i j => Q.eqv_trans (hI j i) (qDelta_symm j i)

theorem matCong_comp {n : Nat} (P R H : Mat n) :
    Mat.Eqv (matCong R (matCong P H)) (matCong (matMul P R) H) := by
  intro i j
  unfold matCong
  -- R^T (P^T (H P) R) ≈ (R^T P^T) (H (P R)) ≈ (P R)^T (H (P R))
  have s1 : Mat.Eqv (matMul (matMul (matTrans P) (matMul H P)) R)
                    (matMul (matTrans P) (matMul (matMul H P) R)) :=
    matMul_assoc (matTrans P) (matMul H P) R
  have s2 : Mat.Eqv (matMul (matTrans R) (matMul (matMul (matTrans P) (matMul H P)) R))
                    (matMul (matTrans R) (matMul (matTrans P) (matMul (matMul H P) R))) :=
    matMul_congr (fun a b => Q.eqv_refl _) s1
  have s3 : Mat.Eqv (matMul (matTrans R) (matMul (matTrans P) (matMul (matMul H P) R)))
                    (matMul (matMul (matTrans R) (matTrans P)) (matMul (matMul H P) R)) :=
    fun a b => Q.eqv_symm (matMul_assoc (matTrans R) (matTrans P) (matMul (matMul H P) R) a b)
  have s4 : Mat.Eqv (matMul (matMul (matTrans R) (matTrans P)) (matMul (matMul H P) R))
                    (matMul (matTrans (matMul P R)) (matMul H (matMul P R))) :=
    matMul_congr (fun a b => Q.eqv_symm (matTrans_mul P R a b)) (matMul_assoc H P R)
  exact Q.eqv_trans (s2 i j) (Q.eqv_trans (s3 i j) (s4 i j))

theorem matCong_id {n : Nat} {I H : Mat n} (hI : IsId I) : Mat.Eqv (matCong I H) H := by
  intro i j
  unfold matCong
  have h1 : Mat.Eqv (matMul H I) H := matMul_id_right hI
  have h2 : Mat.Eqv (matMul (matTrans I) (matMul H I)) (matMul (matTrans I) H) :=
    matMul_congr (fun _ _ => Q.eqv_refl _) h1
  have h3 : Mat.Eqv (matMul (matTrans I) H) H := matMul_id_left (matTrans_id hI)
  exact Q.eqv_trans (h2 i j) (h3 i j)

theorem matCong_congr {n : Nat} {P1 P2 H1 H2 : Mat n} (hP : Mat.Eqv P1 P2) (hH : Mat.Eqv H1 H2) :
    Mat.Eqv (matCong P1 H1) (matCong P2 H2) :=
  matMul_congr (fun i j => hP j i) (matMul_congr hH hP)

theorem dot_matVec_trans {m n : Nat} (P : Fin m → Fin n → Q) (x : Vec n) (y : Vec m) :
    Q.Eqv (dot x (matVec (matTrans P) y)) (dot (matVec P x) y) := by
  unfold dot matVec matTrans
  have h1 : Q.Eqv
      (sumFin (fun j => Q.mul (x j) (sumFin (fun i => Q.mul (P i j) (y i)))))
      (sumFin (fun j => sumFin (fun i => Q.mul (x j) (Q.mul (P i j) (y i))))) :=
    sumFin_congr (fun j => Q.eqv_symm (sumFin_mul_left (x j) (fun i => Q.mul (P i j) (y i))))
  have h2 := sumFin_comm (fun j i => Q.mul (x j) (Q.mul (P i j) (y i)))
  have h3 : Q.Eqv
      (sumFin (fun i => sumFin (fun j => Q.mul (x j) (Q.mul (P i j) (y i)))))
      (sumFin (fun i => Q.mul (sumFin (fun j => Q.mul (P i j) (x j))) (y i))) :=
    sumFin_congr (fun i =>
      Q.eqv_trans
        (sumFin_congr (fun j =>
          Q.qexpr_eqv (fun idx => match idx with | 0 => x j | 1 => P i j | _ => y i)
            (.mul (.var 0) (.mul (.var 1) (.var 2)))
            (.mul (.mul (.var 1) (.var 0)) (.var 2)) rfl))
        (sumFin_mul_right (fun j => Q.mul (P i j) (x j)) (y i)))
  exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

/-- Fundamental Congruence Identity: `x^T (P^T H P) x = (P x)^T H (P x)`. -/
theorem quadForm_congruence {n : Nat} (P H : Mat n) (x : Vec n) :
    Q.Eqv (quadForm (matCong P H) x) (quadForm H (matVec P x)) := by
  unfold quadForm matCong
  have h1 : Q.Eqv (dot x (matVec (matMul (matTrans P) (matMul H P)) x))
                  (dot x (matVec (matTrans P) (matVec (matMul H P) x))) :=
    dot_congr (fun _ => Q.eqv_refl _) (matVec_mul (matTrans P) (matMul H P) x)
  have h2 : Q.Eqv (dot x (matVec (matTrans P) (matVec (matMul H P) x)))
                  (dot (matVec P x) (matVec (matMul H P) x)) :=
    dot_matVec_trans P x (matVec (matMul H P) x)
  have h3 : Q.Eqv (dot (matVec P x) (matVec (matMul H P) x))
                  (dot (matVec P x) (matVec H (matVec P x))) :=
    dot_congr (fun _ => Q.eqv_refl _) (matVec_mul H P x)
  exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

/-- Diagonal quadratic form evaluates to `∑_i d_i x_i^2`. -/
theorem quadForm_diag {n : Nat} (d x : Vec n) :
    Q.Eqv (quadForm (diagMat d) x) (sumFin (fun i => Q.mul (d i) (Q.mul (x i) (x i)))) := by
  unfold quadForm dot matVec diagMat
  apply sumFin_congr
  intro i
  have hrow : Q.Eqv (sumFin (fun j => Q.mul (Q.mul (d i) (qDelta i j)) (x j))) (Q.mul (d i) (x i)) := by
    have s1 : Q.Eqv (sumFin (fun j => Q.mul (Q.mul (d i) (qDelta i j)) (x j)))
                    (sumFin (fun j => Q.mul (d i) (Q.mul (qDelta i j) (x j)))) :=
      sumFin_congr (fun j => Q.mul_assoc (d i) (qDelta i j) (x j))
    have s2 := sumFin_mul_left (d i) (fun j => Q.mul (qDelta i j) (x j))
    have s3 := Q.mul_congr (Q.eqv_refl (d i)) (sumFin_delta_left x i)
    exact Q.eqv_trans s1 (Q.eqv_trans s2 s3)
  have hmul := Q.mul_congr (Q.eqv_refl (x i)) hrow
  have hrearr : Q.Eqv (Q.mul (x i) (Q.mul (d i) (x i))) (Q.mul (d i) (Q.mul (x i) (x i))) :=
    Q.qexpr_eqv (fun idx => match idx with | 0 => d i | _ => x i)
      (.mul (.var 1) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.mul (.var 1) (.var 1))) rfl
  exact Q.eqv_trans hmul hrearr

theorem matVec_id {n : Nat} {I : Mat n} (hI : IsId I) (x : Vec n) :
    Vec.Eqv (matVec I x) x := by
  intro i
  unfold matVec
  have hc : ∀ j, Q.Eqv (Q.mul (I i j) (x j)) (Q.mul (qDelta i j) (x j)) :=
    fun j => Q.mul_congr (hI i j) (Q.eqv_refl (x j))
  exact Q.eqv_trans (sumFin_congr hc) (sumFin_delta_left x i)

theorem matVec_nonzero_of_left_inv {n : Nat} {P Pinv : Mat n} (hinv : IsId (matMul Pinv P))
    {x : Vec n} (hx : VecNonzero x) : VecNonzero (matVec P x) := by
  match hx with
  | ⟨i, hi⟩ =>
    -- If P x were identically zero, then Pinv (P x) = x would be zero at i.
    -- Prove constructively by scanning Fin n via decidable zero check.
    have hscan : ∀ {m : Nat} (v : Vec m), VecNonzero v ∨ (∀ j, Q.Eqv (v j) Q.zero) := by
      intro m v
      induction m with
      | zero => exact Or.inr (fun j => finElim0 j)
      | succ m ih =>
        match Q.qTri (v (fin0 m)) Q.zero with
        | .lt hlt => exact Or.inl ⟨fin0 m, Q.ne_zero_of_neg hlt⟩
        | .gt hgt => exact Or.inl ⟨fin0 m, Q.ne_zero_of_pos hgt⟩
        | .eq heq =>
          match ih (fun j => v (finSucc j)) with
          | Or.inl ⟨j, hj⟩ => exact Or.inl ⟨finSucc j, hj⟩
          | Or.inr hall =>
            exact Or.inr (finCases (P := fun i => Q.Eqv (v i) Q.zero) heq hall)
    match hscan (matVec P x) with
    | Or.inl hnz => exact hnz
    | Or.inr hall =>
      have h0 : Q.Eqv (matVec Pinv (matVec P x) i) Q.zero := by
        unfold matVec
        have hc : ∀ j, Q.Eqv (Q.mul (Pinv i j) (matVec P x j)) Q.zero := fun j =>
          Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (hall j)) (Q.mul_zero _)
        exact Q.eqv_trans (sumFin_congr hc) (sumFin_zero n)
      have h1 : Q.Eqv (matVec (matMul Pinv P) x i) (x i) := matVec_id hinv x i
      have h2 : Q.Eqv (matVec (matMul Pinv P) x i) (matVec Pinv (matVec P x) i) :=
        matVec_mul Pinv P x i
      exact False.elim (hi (Q.eqv_trans (Q.eqv_symm h1) (Q.eqv_trans h2 h0)))

/-! ### 3. Constructive Zero-Axiom Gaussian Elimination Kernel Theorem -/

def skipFin : {n : Nat} → Fin (n + 1) → Fin n → Fin (n + 1)
  | 0, _, j => finElim0 j
  | Nat.succ _, ⟨0, _⟩, j => finSucc j
  | Nat.succ _, ⟨Nat.succ _, _⟩, ⟨0, _⟩ => fin0 _
  | Nat.succ _, ⟨Nat.succ p, hp⟩, ⟨Nat.succ j, hj⟩ =>
      finSucc (skipFin ⟨p, nat_le_of_succ_le_succ hp⟩ ⟨j, nat_le_of_succ_le_succ hj⟩)

def insertFin : {n : Nat} → Fin (n + 1) → Q → Vec n → Vec (n + 1)
  | 0, _, vp, _, _ => vp
  | Nat.succ _, ⟨0, _⟩, vp, _, ⟨0, _⟩ => vp
  | Nat.succ _, ⟨0, _⟩, _, w, ⟨Nat.succ j, hj⟩ => w ⟨j, nat_le_of_succ_le_succ hj⟩
  | Nat.succ n, ⟨Nat.succ _, _⟩, _, w, ⟨0, _⟩ => w (fin0 n)
  | Nat.succ _, ⟨Nat.succ p, hp⟩, vp, w, ⟨Nat.succ j, hj⟩ =>
      insertFin ⟨p, nat_le_of_succ_le_succ hp⟩ vp (fun k => w (finSucc k)) ⟨j, nat_le_of_succ_le_succ hj⟩

theorem insertFin_at_p : {n : Nat} → (p : Fin (n + 1)) → (vp : Q) → (w : Vec n) →
    insertFin p vp w p = vp
  | 0, ⟨0, _⟩, _, _ => rfl
  | 0, ⟨Nat.succ _, h⟩, _, _ => False.elim (nat_not_lt_zero _ (nat_le_of_succ_le_succ h))
  | Nat.succ _, ⟨0, _⟩, _, _ => rfl
  | Nat.succ n, ⟨Nat.succ p, hp⟩, vp, w =>
      insertFin_at_p (n := n) ⟨p, nat_le_of_succ_le_succ hp⟩ vp (fun k => w (finSucc k))

theorem insertFin_skip : {n : Nat} → (p : Fin (n + 1)) → (vp : Q) → (w : Vec n) → (j : Fin n) →
    insertFin p vp w (skipFin p j) = w j
  | 0, _, _, _, j => finElim0 j
  | Nat.succ _, ⟨0, _⟩, _, _, ⟨_, _⟩ => rfl
  | Nat.succ _, ⟨Nat.succ _, _⟩, _, _, ⟨0, _⟩ => rfl
  | Nat.succ n, ⟨Nat.succ p, hp⟩, vp, w, ⟨Nat.succ j, hj⟩ =>
      insertFin_skip (n := n) ⟨p, nat_le_of_succ_le_succ hp⟩ vp (fun k => w (finSucc k)) ⟨j, nat_le_of_succ_le_succ hj⟩

theorem sumFin_split_at : {n : Nat} → (p : Fin (n + 1)) → (f : Fin (n + 1) → Q) →
    Q.Eqv (sumFin f) (Q.add (f p) (sumFin (fun j : Fin n => f (skipFin p j))))
  | 0, ⟨0, _⟩, f => Q.eqv_refl (Q.add (f (fin0 0)) Q.zero)
  | 0, ⟨Nat.succ _, h⟩, _ => False.elim (nat_not_lt_zero _ (nat_le_of_succ_le_succ h))
  | Nat.succ _, ⟨0, _⟩, f => Q.eqv_refl _
  | Nat.succ n, ⟨Nat.succ p, hp⟩, f => by
    let p' : Fin (n + 1) := ⟨p, nat_le_of_succ_le_succ hp⟩
    have ih := sumFin_split_at (n := n) p' (fun k => f (finSucc k))
    have h1 : Q.Eqv (sumFin f)
                    (Q.add (f (fin0 (n + 1))) (Q.add (f (finSucc p')) (sumFin (fun j : Fin n => f (finSucc (skipFin p' j)))))) :=
      Q.add_congr (Q.eqv_refl (f (fin0 (n + 1)))) ih
    have h2 : Q.Eqv
        (Q.add (f (fin0 (n + 1))) (Q.add (f (finSucc p')) (sumFin (fun j : Fin n => f (finSucc (skipFin p' j))))))
        (Q.add (f (finSucc p')) (Q.add (f (fin0 (n + 1))) (sumFin (fun j : Fin n => f (finSucc (skipFin p' j)))))) :=
      Q.qexpr_eqv (fun idx => match idx with
        | 0 => f (fin0 (n + 1)) | 1 => f (finSucc p') | _ => sumFin (fun j : Fin n => f (finSucc (skipFin p' j))))
        (.add (.var 0) (.add (.var 1) (.var 2)))
        (.add (.var 1) (.add (.var 0) (.var 2))) rfl
    exact Q.eqv_trans h1 h2

inductive FindNzRes {n : Nat} (v : Vec n) : Type
  | found (i : Fin n) : ¬ Q.Eqv (v i) Q.zero → FindNzRes v
  | allZero : (∀ i : Fin n, Q.Eqv (v i) Q.zero) → FindNzRes v

def findNonzero : {n : Nat} → (v : Vec n) → FindNzRes v
  | 0, _ => FindNzRes.allZero (fun i => finElim0 i)
  | Nat.succ n, v =>
    match Q.qTri (v (fin0 n)) Q.zero with
    | .lt hlt => FindNzRes.found (fin0 n) (Q.ne_zero_of_neg hlt)
    | .gt hgt => FindNzRes.found (fin0 n) (Q.ne_zero_of_pos hgt)
    | .eq heq =>
      match findNonzero (fun j : Fin n => v (finSucc j)) with
      | FindNzRes.found j hj => FindNzRes.found (finSucc j) hj
      | FindNzRes.allZero hall => FindNzRes.allZero (finCases (P := fun i => Q.Eqv (v i) Q.zero) heq hall)

/-- Constructive Underdetermined Kernel Theorem (`exists_nonzero_kernel`):
    Every homogeneous rational linear system `M v = 0` with strictly fewer rows than
    columns (`r < c`) admits a nonzero rational solution `v`. -/
theorem exists_nonzero_kernel :
    ∀ {r c : Nat}, r < c → (M : Fin r → Fin c → Q) →
      ∃ v : Vec c, VecNonzero v ∧ ∀ i : Fin r, Q.Eqv (matVec M v i) Q.zero
  | 0, 0, hlt, _ => False.elim (nat_not_lt_zero 0 hlt)
  | 0, Nat.succ c', _, _ =>
    ⟨basisVec (fin0 c'),
     ⟨fin0 c', fun h =>
        Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 (Q.eqv_trans (Q.eqv_symm (qDelta_self (fin0 c'))) h))⟩,
     fun i => finElim0 i⟩
  | Nat.succ r', 0, hlt, _ => False.elim (nat_not_lt_zero _ hlt)
  | Nat.succ r', Nat.succ c', hlt, M => by
    let row0 : Vec (c' + 1) := fun j => M (fin0 r') j
    match findNonzero row0 with
    | FindNzRes.allZero hall0 =>
      -- Row 0 is identically zero; apply IH to the remaining `r'` rows (since `r' < c' + 1`).
      have hrlt : r' < c' + 1 := nat_lt_trans (nat_le_refl (Nat.succ r')) hlt
      match exists_nonzero_kernel hrlt (fun i j => M (finSucc i) j) with
      | ⟨v, hnz, hker⟩ =>
        refine ⟨v, hnz, ?_⟩
        exact finCases (P := fun i => Q.Eqv (matVec M v i) Q.zero)
          (by
            unfold matVec
            have hc : ∀ j, Q.Eqv (Q.mul (M (fin0 r') j) (v j)) Q.zero := fun j =>
              Q.eqv_trans (Q.mul_congr (hall0 j) (Q.eqv_refl (v j))) (Q.zero_mul (v j))
            exact Q.eqv_trans (sumFin_congr hc) (sumFin_zero (c' + 1)))
          hker
    | FindNzRes.found p hp =>
      -- Pivot `a = M 0 p ≠ 0`: eliminate column `p` from rows `1..r'`.
      let a : Q := M (fin0 r') p
      let M' : Fin r' → Fin c' → Q := fun i j =>
        Q.sub (M (finSucc i) (skipFin p j))
              (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j)))
      have hrlt : r' < c' := nat_le_of_succ_le_succ hlt
      match exists_nonzero_kernel hrlt M' with
      | ⟨w, ⟨j0, hj0⟩, hker'⟩ =>
        let s0 : Q := sumFin (fun j : Fin c' => Q.mul (M (fin0 r') (skipFin p j)) (w j))
        let vp : Q := Q.neg (Q.div s0 a)
        let v : Vec (c' + 1) := insertFin p vp w
        have hv_nz : VecNonzero v := by
          refine ⟨skipFin p j0, ?_⟩
          dsimp [v]
          rw [insertFin_skip]
          exact hj0
        have hrow0 : Q.Eqv (matVec M v (fin0 r')) Q.zero := by
          unfold matVec
          have hsp := sumFin_split_at p (fun j => Q.mul (M (fin0 r') j) (v j))
          have h1 : Q.Eqv (Q.mul a (v p)) (Q.neg s0) := by
            dsimp [v]
            rw [insertFin_at_p]
            have t1 : Q.Eqv (Q.mul a (Q.neg (Q.div s0 a))) (Q.neg (Q.mul (Q.div s0 a) a)) :=
              Q.eqv_trans (Q.mul_neg a (Q.div s0 a)) (Q.neg_congr (Q.mul_comm a (Q.div s0 a)))
            exact Q.eqv_trans t1 (Q.neg_congr (Q.div_mul_cancel hp))
          have h2 : Q.Eqv (sumFin (fun j : Fin c' => Q.mul (M (fin0 r') (skipFin p j)) (v (skipFin p j)))) s0 := by
            apply sumFin_congr
            intro j
            dsimp [v]
            rw [insertFin_skip]
            exact Q.eqv_refl _
          have h3 : Q.Eqv (Q.add (Q.neg s0) s0) Q.zero :=
            Q.eqv_trans (Q.add_comm (Q.neg s0) s0) (Q.add_neg s0)
          exact Q.eqv_trans hsp (Q.eqv_trans (Q.add_congr h1 h2) h3)
        have hrows : ∀ i : Fin r', Q.Eqv (matVec M v (finSucc i)) Q.zero := by
          intro i
          unfold matVec
          have hsp := sumFin_split_at p (fun j => Q.mul (M (finSucc i) j) (v j))
          have h1 : Q.Eqv (Q.mul (M (finSucc i) p) (v p))
                          (Q.neg (Q.mul (Q.div (M (finSucc i) p) a) s0)) := by
            dsimp [v, vp]
            rw [insertFin_at_p]
            have t1 := Q.mul_neg (M (finSucc i) p) (Q.div s0 a)
            have t2 : Q.Eqv (Q.mul (M (finSucc i) p) (Q.div s0 a))
                            (Q.mul (Q.div (M (finSucc i) p) a) s0) := by
              unfold Q.div
              exact Q.qexpr_eqv (fun idx => match idx with
                | 0 => M (finSucc i) p | 1 => s0 | _ => Q.inv a)
                (.mul (.var 0) (.mul (.var 1) (.var 2)))
                (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
            exact Q.eqv_trans t1 (Q.neg_congr t2)
          have h2 : Q.Eqv (Q.neg (Q.mul (Q.div (M (finSucc i) p) a) s0))
                          (Q.neg (sumFin (fun j : Fin c' =>
                            Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j)))) := by
            apply Q.neg_congr
            have m1 := Q.eqv_symm (sumFin_mul_left (Q.div (M (finSucc i) p) a)
              (fun j : Fin c' => Q.mul (M (fin0 r') (skipFin p j)) (w j)))
            have m2 : Q.Eqv
                (sumFin (fun j : Fin c' => Q.mul (Q.div (M (finSucc i) p) a) (Q.mul (M (fin0 r') (skipFin p j)) (w j))))
                (sumFin (fun j : Fin c' => Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j))) :=
              sumFin_congr (fun j => Q.eqv_symm (Q.mul_assoc _ _ _))
            exact Q.eqv_trans m1 m2
          have h3 : Q.Eqv (sumFin (fun j : Fin c' => Q.mul (M (finSucc i) (skipFin p j)) (v (skipFin p j))))
                          (sumFin (fun j : Fin c' => Q.mul (M (finSucc i) (skipFin p j)) (w j))) := by
            apply sumFin_congr
            intro j
            dsimp [v]
            rw [insertFin_skip]
            exact Q.eqv_refl _
          have h4 : Q.Eqv (Q.add (Q.neg (sumFin (fun j : Fin c' =>
                              Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j))))
                            (sumFin (fun j : Fin c' => Q.mul (M (finSucc i) (skipFin p j)) (w j))))
                          (matVec M' w i) := by
            have c1 := Q.add_comm
              (Q.neg (sumFin (fun j : Fin c' => Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j))))
              (sumFin (fun j : Fin c' => Q.mul (M (finSucc i) (skipFin p j)) (w j)))
            have c2 := Q.eqv_symm (sumFin_sub
              (fun j : Fin c' => Q.mul (M (finSucc i) (skipFin p j)) (w j))
              (fun j : Fin c' => Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j)))
            have c3 : Q.Eqv
                (sumFin (fun j : Fin c' =>
                  Q.sub (Q.mul (M (finSucc i) (skipFin p j)) (w j))
                        (Q.mul (Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))) (w j))))
                (matVec M' w i) :=
              sumFin_congr (fun j => by
                dsimp [M']
                exact Q.qexpr_eqv (fun idx => match idx with
                  | 0 => M (finSucc i) (skipFin p j)
                  | 1 => Q.mul (Q.div (M (finSucc i) p) a) (M (fin0 r') (skipFin p j))
                  | _ => w j)
                  (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
                  (.mul (.sub (.var 0) (.var 1)) (.var 2)) rfl)
            exact Q.eqv_trans c1 (Q.eqv_trans c2 c3)
          exact Q.eqv_trans hsp (Q.eqv_trans (Q.add_congr (Q.eqv_trans h1 h2) h3) (Q.eqv_trans h4 (hker' i)))
        exact ⟨v, hv_nz, finCases (P := fun i => Q.Eqv (matVec M v i) Q.zero) hrow0 hrows⟩

/-! ### 4. Constructive Inertia Counting, Subspace Projections & Sylvester's Law of Inertia -/

def isPosBool (q : Q) : Bool :=
  match natTri q.num.neg q.num.pos with
  | .lt _ => true
  | .eq _ => false
  | .gt _ => false

def isNegBool (q : Q) : Bool :=
  match natTri q.num.pos q.num.neg with
  | .lt _ => true
  | .eq _ => false
  | .gt _ => false

def isZeroBool (q : Q) : Bool :=
  match natTri q.num.pos q.num.neg with
  | .lt _ => false
  | .eq _ => true
  | .gt _ => false

theorem isPosBool_true_iff (q : Q) : isPosBool q = true ↔ Q.Lt Q.zero q := by
  unfold isPosBool
  cases ht : natTri q.num.neg q.num.pos with
  | lt hlt => exact ⟨fun _ => (Q.zero_lt_iff q).2 hlt, fun _ => rfl⟩
  | eq heq =>
    refine ⟨fun h => Bool.noConfusion h, fun hlt => ?_⟩
    have h1 : q.num.neg < q.num.pos := (Q.zero_lt_iff q).1 hlt
    rw [heq] at h1
    exact False.elim (nat_not_lt_self q.num.pos h1)
  | gt hgt => exact ⟨fun h => Bool.noConfusion h, fun hlt => False.elim (nat_not_lt_self _ (nat_lt_trans hgt ((Q.zero_lt_iff q).1 hlt)))⟩

theorem isNegBool_true_iff (q : Q) : isNegBool q = true ↔ Q.Lt q Q.zero := by
  unfold isNegBool
  cases ht : natTri q.num.pos q.num.neg with
  | lt hlt => exact ⟨fun _ => (Q.lt_zero_iff q).2 hlt, fun _ => rfl⟩
  | eq heq =>
    refine ⟨fun h => Bool.noConfusion h, fun hlt => ?_⟩
    have h1 : q.num.pos < q.num.neg := (Q.lt_zero_iff q).1 hlt
    rw [heq] at h1
    exact False.elim (nat_not_lt_self q.num.neg h1)
  | gt hgt => exact ⟨fun h => Bool.noConfusion h, fun hlt => False.elim (nat_not_lt_self _ (nat_lt_trans hgt ((Q.lt_zero_iff q).1 hlt)))⟩

theorem isNegBool_false_iff (q : Q) : isNegBool q = false ↔ Q.Le Q.zero q := by
  unfold isNegBool
  cases ht : natTri q.num.pos q.num.neg with
  | lt hlt => exact ⟨fun h => Bool.noConfusion h, fun hle => False.elim (Q.not_lt_of_le hle ((Q.lt_zero_iff q).2 hlt))⟩
  | eq heq => exact ⟨fun _ => (Q.zero_le_iff q).2 (by rw [heq]; exact nat_le_refl _), fun _ => rfl⟩
  | gt hgt => exact ⟨fun _ => (Q.zero_le_iff q).2 (nat_le_of_lt hgt), fun _ => rfl⟩

theorem isPosBool_false_iff (q : Q) : isPosBool q = false ↔ Q.Le q Q.zero := by
  unfold isPosBool
  cases ht : natTri q.num.neg q.num.pos with
  | lt hlt => exact ⟨fun h => Bool.noConfusion h, fun hle => False.elim (Q.not_lt_of_le hle ((Q.zero_lt_iff q).2 hlt))⟩
  | eq heq =>
    have h0 : Q.Eqv q Q.zero := (Q.eqv_zero_iff q).2 heq.symm
    exact ⟨fun _ => Q.le_congr (Q.eqv_symm h0) (Q.eqv_refl Q.zero) (Q.le_refl Q.zero), fun _ => rfl⟩
  | gt hgt =>
    exact ⟨fun _ => Q.le_of_lt ((Q.lt_zero_iff q).2 hgt), fun _ => rfl⟩

theorem isNegBool_neg (q : Q) : isNegBool (Q.neg q) = isPosBool q := by
  unfold isNegBool isPosBool Q.neg Z.neg'
  cases natTri q.num.neg q.num.pos with
  | lt _ => rfl
  | eq _ => rfl
  | gt _ => rfl

def boolNot : Bool → Bool
  | true => false
  | false => true

def boolCount (b : Bool) (k : Nat) : Nat :=
  match b with
  | true => Nat.succ k
  | false => k

def countPred : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | Nat.succ n, P => boolCount (P (fin0 n)) (countPred (fun i => P (finSucc i)))

def countPos {n : Nat} (d : Vec n) : Nat := countPred (fun i => isPosBool (d i))
def countNeg {n : Nat} (d : Vec n) : Nat := countPred (fun i => isNegBool (d i))
def countZero {n : Nat} (d : Vec n) : Nat := countPred (fun i => isZeroBool (d i))

theorem countPred_congr {n : Nat} {P R : Fin n → Bool} (h : ∀ i, P i = R i) :
    countPred P = countPred R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold countPred
    rw [h (fin0 n), ih (fun i => h (finSucc i))]

theorem boolCount_add_compl (b : Bool) (a c : Nat) :
    boolCount b a + boolCount (boolNot b) c = Nat.succ (a + c) := by
  cases b with
  | true => exact nat_succ_add a c
  | false => rfl

theorem countPred_add_compl {n : Nat} (P : Fin n → Bool) :
    countPred P + countPred (fun i => boolNot (P i)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold countPred
    rw [boolCount_add_compl (P (fin0 n)), ih (fun i => P (finSucc i))]

theorem count_pos_zero_neg_step (q : Q) (a b c : Nat) :
    boolCount (isPosBool q) a + boolCount (isZeroBool q) b + boolCount (isNegBool q) c =
    Nat.succ (a + b + c) := by
  unfold isPosBool isZeroBool isNegBool
  cases ht1 : natTri q.num.pos q.num.neg with
  | lt hlt =>
    cases ht2 : natTri q.num.neg q.num.pos with
    | lt h2 => exact False.elim (nat_not_lt_self _ (nat_lt_trans hlt h2))
    | eq h2 => rw [h2] at hlt; exact False.elim (nat_not_lt_self _ hlt)
    | gt _ => rfl
  | eq heq =>
    cases ht2 : natTri q.num.neg q.num.pos with
    | lt h2 => rw [heq] at h2; exact False.elim (nat_not_lt_self _ h2)
    | eq _ => exact nat_succ_add (a + b) c
    | gt h2 => rw [heq] at h2; exact False.elim (nat_not_lt_self _ h2)
  | gt hgt =>
    cases ht2 : natTri q.num.neg q.num.pos with
    | lt _ =>
      show Nat.succ a + b + c = Nat.succ (a + b + c)
      rw [nat_succ_add, nat_succ_add]
    | eq h2 => rw [h2] at hgt; exact False.elim (nat_not_lt_self _ hgt)
    | gt h2 => exact False.elim (nat_not_lt_self _ (nat_lt_trans hgt h2))

theorem count_pos_zero_neg_sum {n : Nat} (d : Vec n) :
    countPos d + countZero d + countNeg d = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold countPos countZero countNeg countPred
    have hih := ih (fun i => d (finSucc i))
    unfold countPos countZero countNeg at hih
    rw [count_pos_zero_neg_step (d (fin0 n)), hih]

/-- Coordinate expansion from the `countPred P`-dimensional subspace into `Q^n`
    (zero on `P i = false`, copying `w` onto `P i = true`). -/
def expandStep {n k : Nat} (b : Bool) (tail : Vec k → Vec n) : Vec (boolCount b k) → Vec (n + 1) :=
  match b with
  | true => fun w => finCases (w (fin0 k)) (fun i => tail (fun j => w (finSucc j)) i)
  | false => fun w => finCases Q.zero (fun i => tail w i)

def expandPred : {n : Nat} → (P : Fin n → Bool) → Vec (countPred P) → Vec n
  | 0, _, _ => fun i => finElim0 i
  | Nat.succ n, P, w => expandStep (P (fin0 n)) (expandPred (fun i => P (finSucc i))) w

/-- Coordinate projection from `Q^n` onto the `countPred P`-dimensional subspace. -/
def projStep {n k : Nat} (b : Bool) (tail : Vec n → Vec k) (v : Vec (n + 1)) : Vec (boolCount b k) :=
  match b with
  | true => finCases (v (fin0 n)) (fun j => tail (fun i => v (finSucc i)) j)
  | false => tail (fun i => v (finSucc i))

def projPred : {n : Nat} → (P : Fin n → Bool) → Vec n → Vec (countPred P)
  | 0, _, _ => fun j => finElim0 j
  | Nat.succ n, P, v => projStep (P (fin0 n)) (projPred (fun i => P (finSucc i))) v

theorem expandStep_at0_of_false {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (w : Vec (boolCount b k)) (hb : b = false) :
    expandStep b tail w (fin0 n) = Q.zero := by
  cases b with
  | true => exact Bool.noConfusion hb
  | false => rfl

theorem expandStep_atSucc_zero {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (w : Vec (boolCount b k)) (i : Fin n) (h : ∀ u : Vec k, tail u i = Q.zero) :
    expandStep b tail w (finSucc i) = Q.zero := by
  cases b with
  | true => exact h (fun j => w (finSucc j))
  | false => exact h w

theorem expandPred_zero_of_false :
    {n : Nat} → (P : Fin n → Bool) → (w : Vec (countPred P)) →
    (i : Fin n) → P i = false → expandPred P w i = Q.zero
  | 0, _, _, i, _ => finElim0 i
  | Nat.succ n, P, w, ⟨0, _⟩, hfalse =>
      expandStep_at0_of_false (P (fin0 n)) (expandPred (fun j => P (finSucc j))) w hfalse
  | Nat.succ n, P, w, ⟨Nat.succ k, hk⟩, hfalse =>
      expandStep_atSucc_zero (P (fin0 n)) (expandPred (fun j => P (finSucc j))) w ⟨k, nat_le_of_succ_le_succ hk⟩
        (fun u => expandPred_zero_of_false (fun j => P (finSucc j)) u ⟨k, nat_le_of_succ_le_succ hk⟩ hfalse)

theorem expandStep_nonzero {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (htail : ∀ u : Vec k, VecNonzero u → VecNonzero (tail u))
    (w : Vec (boolCount b k)) (hw : VecNonzero w) :
    VecNonzero (expandStep b tail w) := by
  cases b with
  | true =>
    match hw with
    | ⟨⟨0, _⟩, h0⟩ => exact ⟨fin0 n, h0⟩
    | ⟨⟨Nat.succ j, hj⟩, hjnz⟩ =>
      match htail (fun t => w (finSucc t)) ⟨⟨j, nat_le_of_succ_le_succ hj⟩, hjnz⟩ with
      | ⟨idx, hidx⟩ => exact ⟨finSucc idx, hidx⟩
  | false =>
    match htail w hw with
    | ⟨idx, hidx⟩ => exact ⟨finSucc idx, hidx⟩

theorem expandPred_nonzero :
    {n : Nat} → (P : Fin n → Bool) → (w : Vec (countPred P)) →
    VecNonzero w → VecNonzero (expandPred P w)
  | 0, _, _, ⟨j, _⟩ => finElim0 j
  | Nat.succ n, P, w, hw =>
      expandStep_nonzero (P (fin0 n)) (expandPred (fun j => P (finSucc j)))
        (fun u hu => expandPred_nonzero (fun j => P (finSucc j)) u hu) w hw

theorem expandStep_congr {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (htail : ∀ {u1 u2 : Vec k}, Vec.Eqv u1 u2 → Vec.Eqv (tail u1) (tail u2))
    {w1 w2 : Vec (boolCount b k)} (hw : Vec.Eqv w1 w2) :
    Vec.Eqv (expandStep b tail w1) (expandStep b tail w2) := by
  cases b with
  | true =>
    exact finCases (P := fun i => Q.Eqv (expandStep true tail w1 i) (expandStep true tail w2 i))
      (hw (fin0 k)) (fun i => htail (fun j => hw (finSucc j)) i)
  | false =>
    exact finCases (P := fun i => Q.Eqv (expandStep false tail w1 i) (expandStep false tail w2 i))
      (Q.eqv_refl Q.zero) (fun i => htail hw i)

theorem expandPred_congr :
    {n : Nat} → (P : Fin n → Bool) → {w1 w2 : Vec (countPred P)} →
    Vec.Eqv w1 w2 → Vec.Eqv (expandPred P w1) (expandPred P w2)
  | 0, _, _, _, _ => fun i => finElim0 i
  | Nat.succ n, P, _, _, hw =>
      expandStep_congr (P (fin0 n)) (expandPred (fun j => P (finSucc j)))
        (fun h => expandPred_congr (fun j => P (finSucc j)) h) hw

theorem expandStep_zero_vec {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (htail : ∀ u : Vec k, (∀ j, Q.Eqv (u j) Q.zero) → ∀ i, Q.Eqv (tail u i) Q.zero)
    (w : Vec (boolCount b k)) (hw : ∀ j, Q.Eqv (w j) Q.zero) :
    ∀ i, Q.Eqv (expandStep b tail w i) Q.zero := by
  cases b with
  | true =>
    exact finCases (P := fun i => Q.Eqv (expandStep true tail w i) Q.zero)
      (hw (fin0 k)) (fun i => htail (fun j => w (finSucc j)) (fun j => hw (finSucc j)) i)
  | false =>
    exact finCases (P := fun i => Q.Eqv (expandStep false tail w i) Q.zero)
      (Q.eqv_refl Q.zero) (fun i => htail w hw i)

theorem expandPred_zero_vec :
    {n : Nat} → (P : Fin n → Bool) → (w : Vec (countPred P)) →
    (∀ j, Q.Eqv (w j) Q.zero) → ∀ i, Q.Eqv (expandPred P w i) Q.zero
  | 0, _, _, _ => fun i => finElim0 i
  | Nat.succ n, P, w, hw =>
      expandStep_zero_vec (P (fin0 n)) (expandPred (fun j => P (finSucc j)))
        (fun u hu => expandPred_zero_vec (fun j => P (finSucc j)) u hu) w hw

theorem expandStep_eq_matVec {n k : Nat} (b : Bool) (tail : Vec k → Vec n)
    (htail_lin : ∀ (u : Vec k) (i : Fin n), Q.Eqv (tail u i) (matVec (fun a c => tail (basisVec c) a) u i))
    (htail_congr : ∀ {u1 u2 : Vec k}, Vec.Eqv u1 u2 → Vec.Eqv (tail u1) (tail u2))
    (htail_zero : ∀ u : Vec k, (∀ j, Q.Eqv (u j) Q.zero) → ∀ i, Q.Eqv (tail u i) Q.zero)
    (w : Vec (boolCount b k)) (i : Fin (n + 1)) :
    Q.Eqv (expandStep b tail w i)
          (matVec (fun a c => expandStep b tail (basisVec c) a) w i) := by
  cases b with
  | true =>
    match i with
    | ⟨0, _⟩ =>
      exact Q.eqv_symm (sumFin_delta_left w (fin0 k))
    | ⟨Nat.succ idx, hidx⟩ =>
      let idx' : Fin n := ⟨idx, nat_le_of_succ_le_succ hidx⟩
      have ih := htail_lin (fun j => w (finSucc j)) idx'
      have hhead : Q.Eqv (Q.mul (tail (fun j => basisVec (fin0 k) (finSucc j)) idx') (w (fin0 k))) Q.zero :=
        Q.eqv_trans (Q.mul_congr (htail_zero _ (fun j => qDelta_ne (fun h => Nat.noConfusion h)) idx') (Q.eqv_refl _)) (Q.zero_mul _)
      have htail_sum : Q.Eqv
          (sumFin (fun j : Fin k => Q.mul (tail (basisVec j) idx') (w (finSucc j))))
          (sumFin (fun j : Fin k => Q.mul (tail (fun t => basisVec (finSucc j) (finSucc t)) idx') (w (finSucc j)))) :=
        sumFin_congr (fun j => Q.mul_congr (htail_congr (fun t => by unfold basisVec; rw [qDelta_finSucc]; exact Q.eqv_refl _) idx') (Q.eqv_refl _))
      exact Q.eqv_trans ih (Q.eqv_trans (Q.eqv_symm (Q.zero_add _)) (Q.add_congr (Q.eqv_symm hhead) htail_sum))
  | false =>
    match i with
    | ⟨0, _⟩ =>
      exact Q.eqv_symm (Q.eqv_trans (sumFin_congr (fun c => Q.zero_mul (w c))) (sumFin_zero k))
    | ⟨Nat.succ idx, hidx⟩ =>
      exact htail_lin w ⟨idx, nat_le_of_succ_le_succ hidx⟩

/-- Linearity of `expandPred` on basis vectors. -/
theorem expandPred_eq_matVec :
    {n : Nat} → (P : Fin n → Bool) → (w : Vec (countPred P)) → (i : Fin n) →
    Q.Eqv (expandPred P w i) (matVec (fun a c => expandPred P (basisVec c) a) w i)
  | 0, _, _, i => finElim0 i
  | Nat.succ n, P, w, i =>
      expandStep_eq_matVec (P (fin0 n)) (expandPred (fun j => P (finSucc j)))
        (fun u idx => expandPred_eq_matVec (fun j => P (finSucc j)) u idx)
        (fun h => expandPred_congr (fun j => P (finSucc j)) h)
        (fun u hu => expandPred_zero_vec (fun j => P (finSucc j)) u hu)
        w i

theorem projStep_zero_at0 {n k : Nat} (b : Bool) (tail : Vec n → Vec k) (v : Vec (n + 1))
    (hall : ∀ j : Fin (boolCount b k), Q.Eqv (projStep b tail v j) Q.zero)
    (hb : b = true) : Q.Eqv (v (fin0 n)) Q.zero := by
  cases b with
  | true => exact hall (fin0 k)
  | false => exact Bool.noConfusion hb

theorem projStep_zero_tail {n k : Nat} (b : Bool) (tail : Vec n → Vec k) (v : Vec (n + 1))
    (hall : ∀ j : Fin (boolCount b k), Q.Eqv (projStep b tail v j) Q.zero) :
    ∀ j : Fin k, Q.Eqv (tail (fun i => v (finSucc i)) j) Q.zero := by
  cases b with
  | true => intro j; exact hall (finSucc j)
  | false => exact hall

theorem projPred_zero_of_all_zero :
    {n : Nat} → (P : Fin n → Bool) → (v : Vec n) →
    (∀ j : Fin (countPred P), Q.Eqv (projPred P v j) Q.zero) →
    ∀ i : Fin n, P i = true → Q.Eqv (v i) Q.zero
  | 0, _, _, _, i, _ => finElim0 i
  | Nat.succ n, P, v, hall, ⟨0, _⟩, htrue =>
      projStep_zero_at0 (P (fin0 n)) (projPred (fun i => P (finSucc i))) v hall htrue
  | Nat.succ n, P, v, hall, ⟨Nat.succ k, hk⟩, htrue =>
      projPred_zero_of_all_zero (fun i => P (finSucc i)) (fun i => v (finSucc i))
        (projStep_zero_tail (P (fin0 n)) (projPred (fun i => P (finSucc i))) v hall)
        ⟨k, nat_le_of_succ_le_succ hk⟩ htrue

theorem projStep_congr {n k : Nat} (b : Bool) (tail : Vec n → Vec k)
    (htail : ∀ {u1 u2 : Vec n}, Vec.Eqv u1 u2 → Vec.Eqv (tail u1) (tail u2))
    {v1 v2 : Vec (n + 1)} (hv : Vec.Eqv v1 v2) :
    Vec.Eqv (projStep b tail v1) (projStep b tail v2) := by
  cases b with
  | true =>
    exact finCases (P := fun j => Q.Eqv (projStep true tail v1 j) (projStep true tail v2 j))
      (hv (fin0 n)) (fun j => htail (fun i => hv (finSucc i)) j)
  | false =>
    exact htail (fun i => hv (finSucc i))

theorem projPred_congr :
    {n : Nat} → (P : Fin n → Bool) → {v1 v2 : Vec n} →
    Vec.Eqv v1 v2 → Vec.Eqv (projPred P v1) (projPred P v2)
  | 0, _, _, _, _ => fun j => finElim0 j
  | Nat.succ n, P, _, _, hv =>
      projStep_congr (P (fin0 n)) (projPred (fun i => P (finSucc i)))
        (fun h => projPred_congr (fun i => P (finSucc i)) h) hv

theorem projStep_matVec {n k c : Nat} (b : Bool) (tail : Vec n → Vec k)
    (htail : ∀ (A' : Fin n → Fin c → Q) (w : Vec c) (j : Fin k),
      Q.Eqv (tail (matVec A' w) j) (matVec (fun a t => tail (fun i => A' i t) a) w j))
    (A : Fin (n + 1) → Fin c → Q) (w : Vec c) (j : Fin (boolCount b k)) :
    Q.Eqv (projStep b tail (matVec A w) j)
          (matVec (fun a t => projStep b tail (fun i => A i t) a) w j) := by
  cases b with
  | true =>
    match j with
    | ⟨0, _⟩ => exact Q.eqv_refl _
    | ⟨Nat.succ r, hr⟩ =>
      exact htail (fun i t => A (finSucc i) t) w ⟨r, nat_le_of_succ_le_succ hr⟩
  | false =>
    exact htail (fun i t => A (finSucc i) t) w j

/-- Linearity of `projPred` on matrix-vector products. -/
theorem projPred_matVec :
    {n c : Nat} → (P : Fin n → Bool) → (A : Fin n → Fin c → Q) → (w : Vec c) → (j : Fin (countPred P)) →
    Q.Eqv (projPred P (matVec A w) j)
          (matVec (fun a t => projPred P (fun i => A i t) a) w j)
  | 0, _, _, _, _, j => finElim0 j
  | Nat.succ n, _, P, A, w, j =>
      projStep_matVec (P (fin0 n)) (projPred (fun i => P (finSucc i)))
        (fun A' w' r => projPred_matVec (fun i => P (finSucc i)) A' w' r)
        A w j

/-- Generic Master Subspace Bound (`subspace_dim_le_of_neg_vs_nonneg`):
    If a quadratic form `quadForm H` is strictly negative on every nonzero vector in the
    `P`-subspace (`P i = false → x i = 0`) and nonnegative on every vector in the
    `R`-annihilator (`∀ i, R i = true → (U x) i = 0`), then `countPred P ≤ countPred R`. -/
theorem subspace_dim_le_of_neg_vs_nonneg {n : Nat} (P R : Fin n → Bool) (U H : Mat n)
    (hneg : ∀ x : Vec n, VecNonzero x → (∀ i, P i = false → Q.Eqv (x i) Q.zero) → Q.Lt (quadForm H x) Q.zero)
    (hnonneg : ∀ x : Vec n, (∀ i, R i = true → Q.Eqv (matVec U x i) Q.zero) → Q.Le Q.zero (quadForm H x)) :
    countPred P ≤ countPred R := by
  match natTri (countPred R) (countPred P) with
  | .gt hgt => exact nat_le_of_lt hgt
  | .eq heq => rw [heq]; exact nat_le_refl _
  | .lt hlt =>
    let E : Fin n → Fin (countPred P) → Q := fun a b => expandPred P (basisVec b) a
    let UE : Fin n → Fin (countPred P) → Q := matMul U E
    let K : Fin (countPred R) → Fin (countPred P) → Q :=
      fun r c => projPred R (fun i => UE i c) r
    match exists_nonzero_kernel hlt K with
    | ⟨w, hw_nz, hw_ker⟩ =>
      let x : Vec n := expandPred P w
      have hx_nz : VecNonzero x := expandPred_nonzero P w hw_nz
      have hx_supp : ∀ i, P i = false → Q.Eqv (x i) Q.zero := fun i hf => by
        dsimp [x]
        rw [expandPred_zero_of_false P w i hf]
        exact Q.eqv_refl Q.zero
      have hx_neg : Q.Lt (quadForm H x) Q.zero := hneg x hx_nz hx_supp
      have hx_eq : Vec.Eqv x (matVec E w) := fun i => expandPred_eq_matVec P w i
      have hUx_eq : Vec.Eqv (matVec U x) (matVec UE w) :=
        fun i => Q.eqv_trans (matVec_congr (fun _ _ => Q.eqv_refl _) hx_eq i)
          (Q.eqv_symm (matVec_mul U E w i))
      have hproj_zero : ∀ r : Fin (countPred R), Q.Eqv (projPred R (matVec U x) r) Q.zero := fun r =>
        Q.eqv_trans (projPred_congr R hUx_eq r) (Q.eqv_trans (projPred_matVec R UE w r) (hw_ker r))
      have hUx_zero : ∀ i, R i = true → Q.Eqv (matVec U x i) Q.zero :=
        projPred_zero_of_all_zero R (matVec U x) hproj_zero
      have hx_nonneg : Q.Le Q.zero (quadForm H x) := hnonneg x hUx_zero
      exact False.elim (Q.not_lt_of_le hx_nonneg hx_neg)

/-- One-sided Sylvester bound: if `U^T diag(d) U = diag(e)`, then `countNeg e ≤ countNeg d`. -/
theorem sylvester_neg_le {n : Nat} (d e : Vec n) (U : Mat n)
    (hcong : Mat.Eqv (matCong U (diagMat d)) (diagMat e)) :
    countNeg e ≤ countNeg d := by
  apply subspace_dim_le_of_neg_vs_nonneg (fun i => isNegBool (e i)) (fun i => isNegBool (d i)) U (diagMat e)
  · intro x hx_nz hx_supp
    have hq := quadForm_diag e x
    apply Q.lt_congr (Q.eqv_symm hq) (Q.eqv_refl Q.zero)
    apply sumFin_neg_of_exists_neg
    · intro i
      cases hb : isNegBool (e i) with
      | true =>
        have hlt : Q.Lt (e i) Q.zero := (isNegBool_true_iff (e i)).1 hb
        exact Q.mul_nonpos_of_nonpos_of_nonneg (Q.le_of_lt hlt) (Q.sq_nonneg (x i))
      | false =>
        have hz : Q.Eqv (x i) Q.zero := hx_supp i hb
        have hterm : Q.Eqv (Q.mul (e i) (Q.mul (x i) (x i))) Q.zero :=
          Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _)
        exact Q.le_congr (Q.eqv_symm hterm) (Q.eqv_refl Q.zero) (Q.le_refl Q.zero)
    · match hx_nz with
      | ⟨i0, hi0⟩ =>
        cases hb : isNegBool (e i0) with
        | false => exact False.elim (hi0 (hx_supp i0 hb))
        | true =>
          exact ⟨i0, Q.mul_neg_of_neg_of_pos ((isNegBool_true_iff (e i0)).1 hb) (Q.sq_pos_of_ne_zero hi0)⟩
  · intro x hUx_zero
    have hq1 : Q.Eqv (quadForm (diagMat e) x) (quadForm (matCong U (diagMat d)) x) :=
      quadForm_congr (fun i j => Q.eqv_symm (hcong i j)) (fun _ => Q.eqv_refl _)
    have hq2 := quadForm_congruence U (diagMat d) x
    have hq3 := quadForm_diag d (matVec U x)
    have htot := Q.eqv_trans hq1 (Q.eqv_trans hq2 hq3)
    apply Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm htot)
    apply sumFin_nonneg
    intro i
    cases hb : isNegBool (d i) with
    | true =>
      have hz : Q.Eqv (matVec U x i) Q.zero := hUx_zero i hb
      have hterm : Q.Eqv (Q.mul (d i) (Q.mul (matVec U x i) (matVec U x i))) Q.zero :=
        Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _)
      exact Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm hterm) (Q.le_refl Q.zero)
    | false =>
      have hge : Q.Le Q.zero (d i) := (isNegBool_false_iff (d i)).1 hb
      exact Q.mul_nonneg_of_nonneg_of_nonneg hge (Q.sq_nonneg _)

/-- Full Arbitrary-Dimension Sylvester's Law of Inertia (`sylvester_inertia_eq`):
    If `diag(e) = U^T diag(d) U` for an invertible rational matrix `U` (`Uinv U = I`, `U Uinv = I`),
    then `(countPos d, countZero d, countNeg d) = (countPos e, countZero e, countNeg e)`. -/
theorem sylvester_inertia_eq {n : Nat} (d e : Vec n) (U Uinv : Mat n)
    (_hinvL : IsId (matMul Uinv U)) (hinvR : IsId (matMul U Uinv))
    (hcong : Mat.Eqv (matCong U (diagMat d)) (diagMat e)) :
    countPos d = countPos e ∧ countZero d = countZero e ∧ countNeg d = countNeg e := by
  have hcong_inv : Mat.Eqv (matCong Uinv (diagMat e)) (diagMat d) := by
    intro i j
    have s1 := matCong_congr (fun a b => Q.eqv_refl (Uinv a b)) (fun a b => Q.eqv_symm (hcong a b)) i j
    have s2 := matCong_comp U Uinv (diagMat d) i j
    have s4 : Q.Eqv (matCong (matMul U Uinv) (diagMat d) i j) (diagMat d i j) := matCong_id hinvR i j
    exact Q.eqv_trans s1 (Q.eqv_trans s2 s4)
  have hneg_eq : countNeg d = countNeg e :=
    nat_le_antisymm (sylvester_neg_le e d Uinv hcong_inv) (sylvester_neg_le d e U hcong)
  -- Negate diagonals to deduce `countPos d = countPos e`!
  let nd : Vec n := fun i => Q.neg (d i)
  let ne : Vec n := fun i => Q.neg (e i)
  have hneg_diag : ∀ (v : Vec n) (M : Mat n),
      Mat.Eqv (matCong M (diagMat (fun i => Q.neg (v i)))) (fun i j => Q.neg (matCong M (diagMat v) i j)) := by
    intro v M i j
    unfold matCong matMul matTrans diagMat
    have hinner : ∀ k, Q.Eqv
        (sumFin (fun l => Q.mul (Q.mul (Q.neg (v k)) (qDelta k l)) (M l j)))
        (Q.neg (sumFin (fun l => Q.mul (Q.mul (v k) (qDelta k l)) (M l j)))) := by
      intro k
      have c1 : ∀ l, Q.Eqv (Q.mul (Q.mul (Q.neg (v k)) (qDelta k l)) (M l j))
                           (Q.neg (Q.mul (Q.mul (v k) (qDelta k l)) (M l j))) := fun l =>
        Q.eqv_trans (Q.mul_congr (Q.neg_mul (v k) (qDelta k l)) (Q.eqv_refl _)) (Q.neg_mul _ _)
      exact Q.eqv_trans (sumFin_congr c1) (sumFin_neg _)
    have houter : ∀ k, Q.Eqv
        (Q.mul (M k i) (sumFin (fun l => Q.mul (Q.mul (Q.neg (v k)) (qDelta k l)) (M l j))))
        (Q.neg (Q.mul (M k i) (sumFin (fun l => Q.mul (Q.mul (v k) (qDelta k l)) (M l j))))) := fun k =>
      Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (hinner k)) (Q.mul_neg _ _)
    exact Q.eqv_trans (sumFin_congr houter) (sumFin_neg _)
  have hdiag_neg : ∀ (v : Vec n) i j, Q.Eqv (Q.neg (diagMat v i j)) (diagMat (fun k => Q.neg (v k)) i j) :=
    fun v i j => Q.eqv_symm (Q.neg_mul (v i) (qDelta i j))
  have hcong_neg : Mat.Eqv (matCong U (diagMat nd)) (diagMat ne) := fun i j =>
    Q.eqv_trans (hneg_diag d U i j) (Q.eqv_trans (Q.neg_congr (hcong i j)) (hdiag_neg e i j))
  have hcong_inv_neg : Mat.Eqv (matCong Uinv (diagMat ne)) (diagMat nd) := fun i j =>
    Q.eqv_trans (hneg_diag e Uinv i j) (Q.eqv_trans (Q.neg_congr (hcong_inv i j)) (hdiag_neg d i j))
  have hpos_eq : countPos d = countPos e := by
    have h1 : countNeg nd = countPos d := countPred_congr (fun i => isNegBool_neg (d i))
    have h2 : countNeg ne = countPos e := countPred_congr (fun i => isNegBool_neg (e i))
    have h3 : countNeg nd = countNeg ne :=
      nat_le_antisymm (sylvester_neg_le ne nd Uinv hcong_inv_neg) (sylvester_neg_le nd ne U hcong_neg)
    rw [← h1, ← h2]
    exact h3
  have hzero_eq : countZero d = countZero e := by
    have hs1 := count_pos_zero_neg_sum d
    have hs2 := count_pos_zero_neg_sum e
    have hcomb : (countPos d + countZero d) + countNeg d = (countPos d + countZero e) + countNeg d := by
      rw [hs1]
      rw [← hpos_eq, ← hneg_eq] at hs2
      exact hs2.symm
    exact nat_add_left_cancel (nat_add_right_cancel hcomb)
  exact ⟨hpos_eq, hzero_eq, hneg_eq⟩

/-- Two-witness Sylvester Invariance (`sylvester_inertia_of_congruent_diags`):
    If the same matrix `H` satisfies `P^T H P = diag(d)` and `R^T H R = diag(e)`
    for invertible `P` and `R`, then `d` and `e` have identical inertia triples. -/
theorem sylvester_inertia_of_congruent_diags {n : Nat} (H P Pinv R Rinv : Mat n) (d e : Vec n)
    (hPL : IsId (matMul Pinv P)) (hPR : IsId (matMul P Pinv))
    (hRL : IsId (matMul Rinv R)) (hRR : IsId (matMul R Rinv))
    (hPd : Mat.Eqv (matCong P H) (diagMat d)) (hRe : Mat.Eqv (matCong R H) (diagMat e)) :
    countPos d = countPos e ∧ countZero d = countZero e ∧ countNeg d = countNeg e := by
  let U := matMul Pinv R
  let Uinv := matMul Rinv P
  have hUL : IsId (matMul Uinv U) := by
    intro i j
    have s1 := matMul_assoc Rinv P (matMul Pinv R) i j
    have s2 : Q.Eqv (matMul Rinv (matMul P (matMul Pinv R)) i j)
                    (matMul Rinv (matMul (matMul P Pinv) R) i j) :=
      matMul_congr (fun _ _ => Q.eqv_refl _) (fun a b => Q.eqv_symm (matMul_assoc P Pinv R a b)) i j
    have s3 : Q.Eqv (matMul Rinv (matMul (matMul P Pinv) R) i j) (matMul Rinv R i j) :=
      matMul_congr (fun _ _ => Q.eqv_refl _) (matMul_id_left hPR) i j
    exact Q.eqv_trans s1 (Q.eqv_trans s2 (Q.eqv_trans s3 (hRL i j)))
  have hUR : IsId (matMul U Uinv) := by
    intro i j
    have s1 := matMul_assoc Pinv R (matMul Rinv P) i j
    have s2 : Q.Eqv (matMul Pinv (matMul R (matMul Rinv P)) i j)
                    (matMul Pinv (matMul (matMul R Rinv) P) i j) :=
      matMul_congr (fun _ _ => Q.eqv_refl _) (fun a b => Q.eqv_symm (matMul_assoc R Rinv P a b)) i j
    have s3 : Q.Eqv (matMul Pinv (matMul (matMul R Rinv) P) i j) (matMul Pinv P i j) :=
      matMul_congr (fun _ _ => Q.eqv_refl _) (matMul_id_left hRR) i j
    exact Q.eqv_trans s1 (Q.eqv_trans s2 (Q.eqv_trans s3 (hPL i j)))
  have hcong : Mat.Eqv (matCong U (diagMat d)) (diagMat e) := by
    intro i j
    have s1 := matCong_congr (fun a b => Q.eqv_refl (U a b)) (fun a b => Q.eqv_symm (hPd a b)) i j
    have s2 := matCong_comp P U H i j
    have hPU : Mat.Eqv (matMul P U) R := fun a b =>
      Q.eqv_trans (Q.eqv_symm (matMul_assoc P Pinv R a b)) (matMul_id_left hPR a b)
    have s3 : Q.Eqv (matCong (matMul P U) H i j) (matCong R H i j) :=
      matCong_congr hPU (fun a b => Q.eqv_refl (H a b)) i j
    exact Q.eqv_trans s1 (Q.eqv_trans s2 (Q.eqv_trans s3 (hRe i j)))
  exact sylvester_inertia_eq d e U Uinv hUL hUR hcong

/-! ### 5. Definiteness, Saddle-Mode Witnesses & 2×2 Lagrange Hyperbolic Lift -/

/-- Positive-definiteness witness: `P^T H P = diag(d)` with invertible `P` and `d_i > 0`
    implies `x^T H x > 0` for every nonzero `x`. -/
theorem posDef_of_all_pos_diag {n : Nat} (H P Pinv : Mat n) (d : Vec n)
    (hPR : IsId (matMul P Pinv))
    (hcong : Mat.Eqv (matCong P H) (diagMat d))
    (hpos : ∀ i, Q.Lt Q.zero (d i))
    (x : Vec n) (hx : VecNonzero x) : Q.Lt Q.zero (quadForm H x) := by
  let y := matVec Pinv x
  have hy_nz : VecNonzero y := matVec_nonzero_of_left_inv hPR hx
  have hPy : Vec.Eqv (matVec P y) x := fun i =>
    Q.eqv_trans (Q.eqv_symm (matVec_mul P Pinv x i)) (matVec_id hPR x i)
  have hq : Q.Eqv (quadForm H x) (sumFin (fun i => Q.mul (d i) (Q.mul (y i) (y i)))) :=
    Q.eqv_trans (quadForm_congr (fun _ _ => Q.eqv_refl _) (fun i => Q.eqv_symm (hPy i)))
      (Q.eqv_trans (Q.eqv_symm (quadForm_congruence P H y))
        (Q.eqv_trans (quadForm_congr hcong (fun _ => Q.eqv_refl _)) (quadForm_diag d y)))
  apply Q.lt_congr (Q.eqv_refl Q.zero) (Q.eqv_symm hq)
  apply sumFin_pos_of_exists_pos
  · intro i; exact Q.mul_nonneg_of_nonneg_of_nonneg (Q.le_of_lt (hpos i)) (Q.sq_nonneg (y i))
  · match hy_nz with
    | ⟨i0, hi0⟩ => exact ⟨i0, Q.mul_pos_of_pos_of_pos (hpos i0) (Q.sq_pos_of_ne_zero hi0)⟩

/-- Negative-definiteness witness: `P^T H P = diag(d)` with invertible `P` and `d_i < 0`
    implies `x^T H x < 0` for every nonzero `x`. -/
theorem negDef_of_all_neg_diag {n : Nat} (H P Pinv : Mat n) (d : Vec n)
    (hPR : IsId (matMul P Pinv))
    (hcong : Mat.Eqv (matCong P H) (diagMat d))
    (hneg : ∀ i, Q.Lt (d i) Q.zero)
    (x : Vec n) (hx : VecNonzero x) : Q.Lt (quadForm H x) Q.zero := by
  let y := matVec Pinv x
  have hy_nz : VecNonzero y := matVec_nonzero_of_left_inv hPR hx
  have hPy : Vec.Eqv (matVec P y) x := fun i =>
    Q.eqv_trans (Q.eqv_symm (matVec_mul P Pinv x i)) (matVec_id hPR x i)
  have hq : Q.Eqv (quadForm H x) (sumFin (fun i => Q.mul (d i) (Q.mul (y i) (y i)))) :=
    Q.eqv_trans (quadForm_congr (fun _ _ => Q.eqv_refl _) (fun i => Q.eqv_symm (hPy i)))
      (Q.eqv_trans (Q.eqv_symm (quadForm_congruence P H y))
        (Q.eqv_trans (quadForm_congr hcong (fun _ => Q.eqv_refl _)) (quadForm_diag d y)))
  apply Q.lt_congr (Q.eqv_symm hq) (Q.eqv_refl Q.zero)
  apply sumFin_neg_of_exists_neg
  · intro i; exact Q.mul_nonpos_of_nonpos_of_nonneg (Q.le_of_lt (hneg i)) (Q.sq_nonneg (y i))
  · match hy_nz with
    | ⟨i0, hi0⟩ => exact ⟨i0, Q.mul_neg_of_neg_of_pos (hneg i0) (Q.sq_pos_of_ne_zero hi0)⟩

/-- Buckling / Saddle-Mode Witness (`saddle_witness_of_neg_diag`):
    Any negative entry `d_k < 0` in `P^T H P = diag(d)` (with left-invertible `P`)
    produces an explicit nonzero buckling direction `v = P e_k` with `v^T H v < 0`. -/
theorem saddle_witness_of_neg_diag {n : Nat} (H P Pinv : Mat n) (d : Vec n)
    (hPL : IsId (matMul Pinv P))
    (hcong : Mat.Eqv (matCong P H) (diagMat d))
    (k : Fin n) (hk : Q.Lt (d k) Q.zero) :
    ∃ v : Vec n, VecNonzero v ∧ Q.Lt (quadForm H v) Q.zero := by
  let ek := basisVec k
  have hek_nz : VecNonzero ek :=
    ⟨k, fun h => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 (Q.eqv_trans (Q.eqv_symm (qDelta_self k)) h))⟩
  let v := matVec P ek
  refine ⟨v, matVec_nonzero_of_left_inv hPL hek_nz, ?_⟩
  have h1 : Q.Eqv (quadForm H v) (quadForm (diagMat d) ek) :=
    Q.eqv_trans (Q.eqv_symm (quadForm_congruence P H ek)) (quadForm_congr hcong (fun _ => Q.eqv_refl _))
  have h2 : Q.Eqv (quadForm (diagMat d) ek) (d k) := by
    have s1 := quadForm_diag d ek
    have s2 : Q.Eqv (sumFin (fun i => Q.mul (d i) (Q.mul (ek i) (ek i))))
                    (sumFin (fun i => Q.mul (d i) (qDelta i k))) := by
      apply sumFin_congr
      intro i
      apply Q.mul_congr (Q.eqv_refl (d i))
      unfold ek basisVec qDelta
      cases natDecEq i.val k.val with
      | eq _ => exact Q.mul_one Q.one
      | ne _ => exact Q.mul_zero Q.zero
    exact Q.eqv_trans s1 (Q.eqv_trans s2 (sumFin_delta_right d k))
  exact Q.lt_congr (Q.eqv_symm (Q.eqv_trans h1 h2)) (Q.eqv_refl Q.zero) hk

/-- Exact 2×2 Zero-Diagonal Lagrange Hyperbolic Lift (`hyperbolic_2x2_lagrange_lift`):
    For `H = [[0, b], [b, 0]]` with `b ≠ 0`, `P = [[1, 1], [1, -1]]` satisfies
    `P^T H P = diag(2b, -2b)`, certifying exact hyperbolic inertia `(1, 0, 1)`. -/
def mat2x2 (a00 a01 a10 a11 : Q) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00
    | 0, _ => a01
    | _, 0 => a10
    | _, _ => a11

def vec2 (v0 v1 : Q) : Vec 2 :=
  fun i => match i.val with | 0 => v0 | _ => v1

theorem countPred_2 (P : Fin 2 → Bool) :
    countPred P = boolCount (P ⟨0, nat_succ_le_succ (nat_zero_le 1)⟩)
                    (boolCount (P ⟨1, nat_le_refl 2⟩) 0) := rfl

theorem hyperbolic_2x2_lagrange_lift (b : Q) (hb : ¬ Q.Eqv b Q.zero) :
    let H := mat2x2 Q.zero b b Q.zero
    let P := mat2x2 Q.one Q.one Q.one (Q.neg Q.one)
    let d := vec2 (Q.mul (Q.ofNat 2) b) (Q.neg (Q.mul (Q.ofNat 2) b))
    Mat.Eqv (matCong P H) (diagMat d) ∧
    countPos d = 1 ∧ countZero d = 0 ∧ countNeg d = 1 := by
  intro H P d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold matCong matMul matTrans diagMat H P d mat2x2 vec2 sumFin
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [fin0, finSucc, qDelta]
      exact Q.qexpr_eqv (fun _ => b)
        (.add (.mul (.const 1) (.add (.mul (.const 0) (.const 1)) (.add (.mul (.var 0) (.const 1)) (.const 0))))
              (.add (.mul (.const 1) (.add (.mul (.var 0) (.const 1)) (.add (.mul (.const 0) (.const 1)) (.const 0)))) (.const 0)))
        (.mul (.mul (.const 2) (.var 0)) (.const 1)) rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [fin0, finSucc, qDelta]
      exact Q.qexpr_eqv (fun _ => b)
        (.add (.mul (.const 1) (.add (.mul (.const 0) (.const 1)) (.add (.mul (.var 0) (.neg (.const 1))) (.const 0))))
              (.add (.mul (.const 1) (.add (.mul (.var 0) (.const 1)) (.add (.mul (.const 0) (.neg (.const 1))) (.const 0)))) (.const 0)))
        (.mul (.mul (.const 2) (.var 0)) (.const 0)) rfl
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [fin0, finSucc, qDelta]
      exact Q.qexpr_eqv (fun _ => b)
        (.add (.mul (.const 1) (.add (.mul (.const 0) (.const 1)) (.add (.mul (.var 0) (.const 1)) (.const 0))))
              (.add (.mul (.neg (.const 1)) (.add (.mul (.var 0) (.const 1)) (.add (.mul (.const 0) (.const 1)) (.const 0)))) (.const 0)))
        (.mul (.neg (.mul (.const 2) (.var 0))) (.const 0)) rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [fin0, finSucc, qDelta]
      exact Q.qexpr_eqv (fun _ => b)
        (.add (.mul (.const 1) (.add (.mul (.const 0) (.const 1)) (.add (.mul (.var 0) (.neg (.const 1))) (.const 0))))
              (.add (.mul (.neg (.const 1)) (.add (.mul (.var 0) (.const 1)) (.add (.mul (.const 0) (.neg (.const 1))) (.const 0)))) (.const 0)))
        (.mul (.neg (.mul (.const 2) (.var 0))) (.const 1)) rfl
    | ⟨Nat.succ (Nat.succ _), h⟩, _ => exact False.elim (nat_not_lt_zero _ (nat_le_of_succ_le_succ (nat_le_of_succ_le_succ h)))
    | _, ⟨Nat.succ (Nat.succ _), h⟩ => exact False.elim (nat_not_lt_zero _ (nat_le_of_succ_le_succ (nat_le_of_succ_le_succ h)))
  · -- countPos d = 1
    have h2pos : Q.Lt Q.zero (Q.ofNat 2) := (Q.zero_lt_iff (Q.ofNat 2)).2 (nat_succ_le_succ (nat_zero_le 1))
    change boolCount (isPosBool (Q.mul (Q.ofNat 2) b)) (boolCount (isPosBool (Q.neg (Q.mul (Q.ofNat 2) b))) 0) = 1
    match Q.qTri b Q.zero with
    | .eq heq => exact False.elim (hb heq)
    | .gt hpos =>
      have hp : Q.Lt Q.zero (Q.mul (Q.ofNat 2) b) := Q.mul_pos_of_pos_of_pos h2pos hpos
      have hn : Q.Lt (Q.neg (Q.mul (Q.ofNat 2) b)) Q.zero := Q.neg_neg_of_pos hp
      rw [(isPosBool_true_iff _).2 hp, (isPosBool_false_iff _).2 (Q.le_of_lt hn)]
      rfl
    | .lt hneg =>
      have hn : Q.Lt (Q.mul (Q.ofNat 2) b) Q.zero := Q.lt_congr (Q.mul_comm b (Q.ofNat 2)) (Q.eqv_refl Q.zero) (Q.mul_neg_of_neg_of_pos hneg h2pos)
      have hp : Q.Lt Q.zero (Q.neg (Q.mul (Q.ofNat 2) b)) := Q.neg_pos_of_neg hn
      rw [(isPosBool_false_iff _).2 (Q.le_of_lt hn), (isPosBool_true_iff _).2 hp]
      rfl
  · -- countZero d = 0
    have h2ne : ¬ Q.Eqv (Q.ofNat 2) Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff (Q.ofNat 2)).1 h0)
    have h2b : ¬ Q.Eqv (Q.mul (Q.ofNat 2) b) Q.zero := Biruni.q_mul_ne_zero h2ne hb
    have hn2b : ¬ Q.Eqv (Q.neg (Q.mul (Q.ofNat 2) b)) Q.zero := fun h0 =>
      h2b (Q.eqv_trans (Q.eqv_symm (Q.neg_neg _)) (Q.neg_congr h0))
    have hzf : ∀ q : Q, ¬ Q.Eqv q Q.zero → isZeroBool q = false := by
      intro q hq
      unfold isZeroBool
      cases natTri q.num.pos q.num.neg with
      | lt _ => rfl
      | eq heq => exact False.elim (hq ((Q.eqv_zero_iff q).2 heq))
      | gt _ => rfl
    change boolCount (isZeroBool (Q.mul (Q.ofNat 2) b)) (boolCount (isZeroBool (Q.neg (Q.mul (Q.ofNat 2) b))) 0) = 0
    rw [hzf _ h2b, hzf _ hn2b]
    rfl
  · -- countNeg d = 1
    have h2pos : Q.Lt Q.zero (Q.ofNat 2) := (Q.zero_lt_iff (Q.ofNat 2)).2 (nat_succ_le_succ (nat_zero_le 1))
    change boolCount (isNegBool (Q.mul (Q.ofNat 2) b)) (boolCount (isNegBool (Q.neg (Q.mul (Q.ofNat 2) b))) 0) = 1
    match Q.qTri b Q.zero with
    | .eq heq => exact False.elim (hb heq)
    | .gt hpos =>
      have hp : Q.Lt Q.zero (Q.mul (Q.ofNat 2) b) := Q.mul_pos_of_pos_of_pos h2pos hpos
      have hn : Q.Lt (Q.neg (Q.mul (Q.ofNat 2) b)) Q.zero := Q.neg_neg_of_pos hp
      rw [(isNegBool_false_iff _).2 (Q.le_of_lt hp), (isNegBool_true_iff _).2 hn]
      rfl
    | .lt hneg =>
      have hn : Q.Lt (Q.mul (Q.ofNat 2) b) Q.zero := Q.lt_congr (Q.mul_comm b (Q.ofNat 2)) (Q.eqv_refl Q.zero) (Q.mul_neg_of_neg_of_pos hneg h2pos)
      have hp : Q.Lt Q.zero (Q.neg (Q.mul (Q.ofNat 2) b)) := Q.neg_pos_of_neg hn
      rw [(isNegBool_true_iff _).2 hn, (isNegBool_false_iff _).2 (Q.le_of_lt hp)]
      rfl

/-! ### 6. Mixed-Sign Gershgorin Disc Separation Inertia Theorem (Interval-Box Soundness) -/

def offDiagEntry {n : Nat} (B : Mat n) (i j : Fin n) : Q :=
  match natDecEq i.val j.val with
  | NatEqRes.eq _ => Q.zero
  | NatEqRes.ne _ => B i j

def gershgorinRadius {n : Nat} (B : Mat n) (i : Fin n) : Q :=
  sumFin (fun j => Q.abs (offDiagEntry B i j))

theorem offDiagEntry_symm {n : Nat} {B : Mat n} (hsym : IsSymmetric B) (i j : Fin n) :
    Q.Eqv (offDiagEntry B i j) (offDiagEntry B j i) := by
  unfold offDiagEntry
  cases natDecEq i.val j.val with
  | eq h =>
    cases natDecEq j.val i.val with
    | eq _ => exact Q.eqv_refl Q.zero
    | ne hne => exact False.elim (hne h.symm)
  | ne h =>
    cases natDecEq j.val i.val with
    | eq heq => exact False.elim (h heq.symm)
    | ne _ => exact hsym i j

theorem quadForm_split_diag_offDiag {n : Nat} (B : Mat n) (x : Vec n) :
    Q.Eqv (quadForm B x)
          (Q.add (sumFin (fun i => Q.mul (B i i) (Q.mul (x i) (x i))))
                 (sumFin (fun i => sumFin (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))) := by
  unfold quadForm dot matVec
  have hrow : ∀ i : Fin n,
      Q.Eqv (Q.mul (x i) (sumFin (fun j => Q.mul (B i j) (x j))))
            (Q.add (Q.mul (B i i) (Q.mul (x i) (x i)))
                   (sumFin (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j))))) := by
    intro i
    have h1 : Q.Eqv (Q.mul (x i) (sumFin (fun j => Q.mul (B i j) (x j))))
                    (sumFin (fun j => Q.mul (B i j) (Q.mul (x i) (x j)))) :=
      Q.eqv_trans (Q.eqv_symm (sumFin_mul_left (x i) (fun j => Q.mul (B i j) (x j))))
        (sumFin_congr (fun j =>
          Q.qexpr_eqv (fun idx => match idx with | 0 => B i j | 1 => x i | _ => x j)
            (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl))
    have h2 : Q.Eqv (sumFin (fun j => Q.mul (B i j) (Q.mul (x i) (x j))))
                    (sumFin (fun j => Q.add (Q.mul (qDelta i j) (Q.mul (B i j) (Q.mul (x i) (x j))))
                                            (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j))))) := by
      apply sumFin_congr
      intro j
      unfold qDelta offDiagEntry
      cases natDecEq i.val j.val with
      | eq _ =>
        exact Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.one_mul _) (Q.zero_mul _)) (Q.add_zero _))
      | ne _ =>
        exact Q.eqv_symm (Q.eqv_trans (Q.add_congr (Q.zero_mul _) (Q.eqv_refl _)) (Q.zero_add _))
    have h3 := sumFin_add
      (fun j => Q.mul (qDelta i j) (Q.mul (B i j) (Q.mul (x i) (x j))))
      (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))
    have hdiag := sumFin_delta_left (fun j => Q.mul (B i j) (Q.mul (x i) (x j))) i
    exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 (Q.add_congr hdiag (Q.eqv_refl _))))
  exact Q.eqv_trans (sumFin_congr hrow) (sumFin_add _ _)

/-- Exact symmetric quadratic-form Gershgorin lower bound:
    `∑_i 2 (B_{ii} - R_i) x_i^2 ≤ 2 x^T B x`. -/
theorem quadForm_gershgorin_lower {n : Nat} {B : Mat n} (hsym : IsSymmetric B) (x : Vec n) :
    Q.Le (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.sub (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i)))))
         (Q.mul (Q.ofNat 2) (quadForm B x)) := by
  have h2q : Q.Eqv (Q.mul (Q.ofNat 2) (quadForm B x))
                   (Q.add (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (B i i) (Q.mul (x i) (x i)))))
                          (sumFin (fun i => sumFin (fun j =>
                            Q.add (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))
                                  (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j))))))) := by
    have s1 := Q.mul_congr (Q.eqv_refl (Q.ofNat 2)) (quadForm_split_diag_offDiag B x)
    have s2 := Q.mul_add (Q.ofNat 2)
      (sumFin (fun i => Q.mul (B i i) (Q.mul (x i) (x i))))
      (sumFin (fun i => sumFin (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))
    have s3a := Q.eqv_symm (sumFin_mul_left (Q.ofNat 2) (fun i => Q.mul (B i i) (Q.mul (x i) (x i))))
    have s3b : Q.Eqv (Q.mul (Q.ofNat 2) (sumFin (fun i => sumFin (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j))))))
                     (sumFin (fun i => sumFin (fun j =>
                       Q.add (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))
                             (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))) := by
      have t1 := Q.eqv_symm (sumFin_mul_left (Q.ofNat 2) (fun i => sumFin (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))
      have t2 := sumFin_congr (fun i => Q.eqv_symm (sumFin_mul_left (Q.ofNat 2) (fun j => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))
      have t3 := sumFin_congr (fun i => sumFin_congr (fun j =>
        Q.qexpr_eqv (fun _ => Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))
          (.mul (.const 2) (.var 0)) (.add (.var 0) (.var 0)) rfl))
      exact Q.eqv_trans t1 (Q.eqv_trans t2 t3)
    exact Q.eqv_trans s1 (Q.eqv_trans s2 (Q.add_congr s3a s3b))
  have hoff_le : Q.Le
      (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.add (Q.mul (x i) (x i)) (Q.mul (x j) (x j))))))
      (sumFin (fun i => sumFin (fun j =>
        Q.add (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))
              (Q.mul (offDiagEntry B i j) (Q.mul (x i) (x j)))))) :=
    sumFin_le (fun i => sumFin_le (fun j => Q.neg_abs_mul_sq_add_le (offDiagEntry B i j) (x i) (x j)))
  have hoff_eq : Q.Eqv
      (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.add (Q.mul (x i) (x i)) (Q.mul (x j) (x j))))))
      (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i))))) := by
    have s1 : Q.Eqv
        (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.add (Q.mul (x i) (x i)) (Q.mul (x j) (x j))))))
        (Q.add (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x i) (x i)))))
               (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x j) (x j)))))) :=
      Q.eqv_trans (sumFin_congr (fun i => Q.eqv_trans (sumFin_congr (fun j => Q.mul_add _ _ _)) (sumFin_add _ _))) (sumFin_add _ _)
    have s2a : Q.Eqv
        (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x i) (x i)))))
        (sumFin (fun i => Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i)))) :=
      sumFin_congr (fun i => Q.eqv_trans (sumFin_mul_right _ _) (Q.mul_congr (sumFin_neg _) (Q.eqv_refl _)))
    have s2b : Q.Eqv
        (sumFin (fun i => sumFin (fun j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x j) (x j)))))
        (sumFin (fun j => Q.mul (Q.neg (gershgorinRadius B j)) (Q.mul (x j) (x j)))) := by
      have c1 := sumFin_comm (fun i j => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x j) (x j)))
      have c2 : Q.Eqv
          (sumFin (fun j => sumFin (fun i => Q.mul (Q.neg (Q.abs (offDiagEntry B i j))) (Q.mul (x j) (x j)))))
          (sumFin (fun j => sumFin (fun i => Q.mul (Q.neg (Q.abs (offDiagEntry B j i))) (Q.mul (x j) (x j))))) :=
        sumFin_congr (fun j => sumFin_congr (fun i =>
          Q.mul_congr (Q.neg_congr (Q.abs_congr (offDiagEntry_symm hsym i j))) (Q.eqv_refl _)))
      have c3 : Q.Eqv
          (sumFin (fun j => sumFin (fun i => Q.mul (Q.neg (Q.abs (offDiagEntry B j i))) (Q.mul (x j) (x j)))))
          (sumFin (fun j => Q.mul (Q.neg (gershgorinRadius B j)) (Q.mul (x j) (x j)))) :=
        sumFin_congr (fun j => Q.eqv_trans (sumFin_mul_right _ _) (Q.mul_congr (sumFin_neg _) (Q.eqv_refl _)))
      exact Q.eqv_trans c1 (Q.eqv_trans c2 c3)
    have s3 : Q.Eqv
        (Q.add (sumFin (fun i => Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i))))
               (sumFin (fun i => Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i)))))
        (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i))))) :=
      Q.eqv_trans (Q.eqv_symm (sumFin_add _ _))
        (sumFin_congr (fun i => Q.qexpr_eqv (fun _ => Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i)))
          (.add (.var 0) (.var 0)) (.mul (.const 2) (.var 0)) rfl))
    exact Q.eqv_trans s1 (Q.eqv_trans (Q.add_congr s2a s2b) s3)
  have hcomb := Q.add_le_add (Q.le_refl (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (B i i) (Q.mul (x i) (x i))))))
    (Q.le_congr hoff_eq (Q.eqv_refl _) hoff_le)
  have hL : Q.Eqv
      (Q.add (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (B i i) (Q.mul (x i) (x i)))))
             (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.neg (gershgorinRadius B i)) (Q.mul (x i) (x i))))))
      (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.sub (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) :=
    Q.eqv_trans (Q.eqv_symm (sumFin_add _ _))
      (sumFin_congr (fun i => Q.qexpr_eqv (fun idx => match idx with
        | 0 => B i i | 1 => gershgorinRadius B i | _ => Q.mul (x i) (x i))
        (.add (.mul (.const 2) (.mul (.var 0) (.var 2))) (.mul (.const 2) (.mul (.neg (.var 1)) (.var 2))))
        (.mul (.const 2) (.mul (.sub (.var 0) (.var 1)) (.var 2))) rfl))
  exact Q.le_congr hL (Q.eqv_symm h2q) hcomb

theorem q_abs_neg (a : Q) : Q.Eqv (Q.abs (Q.neg a)) (Q.abs a) := by
  unfold Q.abs
  have hp : (Q.neg a).num.pos = a.num.neg := rfl
  have hn : (Q.neg a).num.neg = a.num.pos := rfl
  cases hta : natTri a.num.pos a.num.neg with
  | lt hlt =>
    cases htn : natTri (Q.neg a).num.pos (Q.neg a).num.neg with
    | lt h' => rw [hp, hn] at h'; exact False.elim (nat_not_lt_self a.num.pos (nat_lt_trans hlt h'))
    | eq h' => rw [hp, hn] at h'; rw [h'] at hlt; exact False.elim (nat_not_lt_self a.num.pos hlt)
    | gt _ => exact Q.eqv_refl (Q.neg a)
  | eq heq =>
    cases htn : natTri (Q.neg a).num.pos (Q.neg a).num.neg with
    | lt h' => rw [hp, hn, heq] at h'; exact False.elim (nat_not_lt_self a.num.neg h')
    | eq _ =>
      have h0 : Q.Eqv a Q.zero := (Q.eqv_zero_iff a).2 heq
      exact Q.eqv_trans (Q.neg_congr h0) (Q.eqv_symm h0)
    | gt h' => rw [hp, hn, heq] at h'; exact False.elim (nat_not_lt_self a.num.neg h')
  | gt hgt =>
    cases htn : natTri (Q.neg a).num.pos (Q.neg a).num.neg with
    | lt _ => exact Q.neg_neg a
    | eq h' => rw [hp, hn] at h'; rw [h'] at hgt; exact False.elim (nat_not_lt_self a.num.pos hgt)
    | gt h' => rw [hp, hn] at h'; exact False.elim (nat_not_lt_self a.num.neg (nat_lt_trans hgt h'))

/-- Exact symmetric quadratic-form Gershgorin upper bound:
    `2 x^T B x ≤ ∑_i 2 (B_{ii} + R_i) x_i^2`. -/
theorem quadForm_gershgorin_upper {n : Nat} {B : Mat n} (hsym : IsSymmetric B) (x : Vec n) :
    Q.Le (Q.mul (Q.ofNat 2) (quadForm B x))
         (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) := by
  -- Apply `quadForm_gershgorin_lower` to `-B`!
  let nB : Mat n := fun i j => Q.neg (B i j)
  have hsym_nB : IsSymmetric nB := fun i j => Q.neg_congr (hsym i j)
  have hlow := quadForm_gershgorin_lower hsym_nB x
  have hneg_le := Q.neg_le_neg hlow
  have hq_neg : Q.Eqv (Q.neg (Q.mul (Q.ofNat 2) (quadForm nB x))) (Q.mul (Q.ofNat 2) (quadForm B x)) := by
    have hqn : Q.Eqv (quadForm nB x) (Q.neg (quadForm B x)) := by
      unfold quadForm dot matVec nB
      have s1 : ∀ i, Q.Eqv (Q.mul (x i) (sumFin (fun j => Q.mul (Q.neg (B i j)) (x j))))
                           (Q.neg (Q.mul (x i) (sumFin (fun j => Q.mul (B i j) (x j))))) := fun i =>
        Q.eqv_trans (Q.mul_congr (Q.eqv_refl _)
          (Q.eqv_trans (sumFin_congr (fun j => Q.neg_mul (B i j) (x j))) (sumFin_neg _))) (Q.mul_neg _ _)
      exact Q.eqv_trans (sumFin_congr s1) (sumFin_neg _)
    exact Q.eqv_trans (Q.neg_congr (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hqn) (Q.mul_neg _ _))) (Q.neg_neg _)
  have hrad_eq : ∀ i, Q.Eqv (gershgorinRadius nB i) (gershgorinRadius B i) := by
    intro i
    apply sumFin_congr
    intro j
    unfold offDiagEntry nB
    cases natDecEq i.val j.val with
    | eq _ => exact Q.eqv_refl _
    | ne _ => exact q_abs_neg (B i j)
  have hR_eq : Q.Eqv
      (Q.neg (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.sub (nB i i) (gershgorinRadius nB i)) (Q.mul (x i) (x i))))))
      (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) := by
    have s1 := Q.eqv_symm (sumFin_neg (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.sub (nB i i) (gershgorinRadius nB i)) (Q.mul (x i) (x i)))))
    have s2 : Q.Eqv
        (sumFin (fun i => Q.neg (Q.mul (Q.ofNat 2) (Q.mul (Q.sub (nB i i) (gershgorinRadius nB i)) (Q.mul (x i) (x i))))))
        (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) :=
      sumFin_congr (fun i => by
        have hr := Q.neg_congr (Q.mul_congr (Q.eqv_refl (Q.ofNat 2))
          (Q.mul_congr (Q.sub_congr (Q.eqv_refl (nB i i)) (hrad_eq i)) (Q.eqv_refl (Q.mul (x i) (x i)))))
        have ha : Q.Eqv (Q.neg (Q.mul (Q.ofNat 2) (Q.mul (Q.sub (Q.neg (B i i)) (gershgorinRadius B i)) (Q.mul (x i) (x i)))))
                        (Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i)))) :=
          Q.qexpr_eqv (fun idx => match idx with | 0 => B i i | 1 => gershgorinRadius B i | _ => Q.mul (x i) (x i))
            (.neg (.mul (.const 2) (.mul (.sub (.neg (.var 0)) (.var 1)) (.var 2))))
            (.mul (.const 2) (.mul (.add (.var 0) (.var 1)) (.var 2))) rfl
        exact Q.eqv_trans hr ha)
    exact Q.eqv_trans s1 s2
  exact Q.le_congr hq_neg hR_eq hneg_le

/-- Mixed-Sign Gershgorin Disc Separation Inertia Theorem (`gershgorin_mixed_sign_inertia`):
    If a symmetric matrix `B` is congruent to `diag(e)` via an invertible matrix `U`, and
    every coordinate `i` with `s i = true` satisfies `R_i(B) < B_{ii}` while every
    coordinate `i` with `s i = false` satisfies `B_{ii} + R_i(B) < 0`, then `B` is nonsingular
    and its exact inertia equals `(|{i | s i = true}|, 0, |{i | s i = false}|)`. -/
theorem gershgorin_mixed_sign_inertia {n : Nat} (B : Mat n) (hsym : IsSymmetric B)
    (e : Vec n) (U : Mat n) (hcong : Mat.Eqv (matCong U (diagMat e)) B)
    (s : Fin n → Bool)
    (hpos_disc : ∀ i, s i = true → Q.Lt (gershgorinRadius B i) (B i i))
    (hneg_disc : ∀ i, s i = false → Q.Lt (Q.add (B i i) (gershgorinRadius B i)) Q.zero) :
    countPos e = countPred s ∧ countZero e = 0 ∧ countNeg e = countPred (fun i => boolNot (s i)) := by
  have h2pos : Q.Lt Q.zero (Q.ofNat 2) := (Q.zero_lt_iff (Q.ofNat 2)).2 (nat_succ_le_succ (nat_zero_le 1))
  -- Step 1: `countPred (boolNot ∘ s) ≤ countNeg e`
  have hneg_le : countPred (fun i => boolNot (s i)) ≤ countNeg e := by
    apply subspace_dim_le_of_neg_vs_nonneg (fun i => boolNot (s i)) (fun i => isNegBool (e i)) U B
    · intro x hx_nz hx_supp
      -- Show `2 * x^T B x < 0`, hence `x^T B x < 0`.
      have hup := quadForm_gershgorin_upper hsym x
      have hsum_neg : Q.Lt (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) Q.zero := by
        apply sumFin_neg_of_exists_neg
        · intro i
          cases hs : s i with
          | true =>
            have hz : Q.Eqv (x i) Q.zero := hx_supp i (by rw [hs]; rfl)
            have ht : Q.Eqv (Q.mul (Q.ofNat 2) (Q.mul (Q.add (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i)))) Q.zero :=
              Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _)
                (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _))) (Q.mul_zero _)
            exact Q.le_congr (Q.eqv_symm ht) (Q.eqv_refl Q.zero) (Q.le_refl Q.zero)
          | false =>
            have hd := hneg_disc i hs
            have hprod := Q.mul_nonpos_of_nonpos_of_nonneg (Q.le_of_lt hd) (Q.sq_nonneg (x i))
            exact Q.le_congr (Q.mul_comm _ (Q.ofNat 2)) (Q.eqv_refl Q.zero)
              (Q.mul_nonpos_of_nonpos_of_nonneg hprod (Q.le_of_lt h2pos))
        · match hx_nz with
          | ⟨i0, hi0⟩ =>
            cases hs : s i0 with
            | true => exact False.elim (hi0 (hx_supp i0 (by rw [hs]; rfl)))
            | false =>
              have h1 : Q.Lt (Q.mul (Q.add (B i0 i0) (gershgorinRadius B i0)) (Q.mul (x i0) (x i0))) Q.zero :=
                Q.mul_neg_of_neg_of_pos (hneg_disc i0 hs) (Q.sq_pos_of_ne_zero hi0)
              exact ⟨i0, Q.lt_congr (Q.mul_comm _ (Q.ofNat 2)) (Q.eqv_refl Q.zero)
                (Q.mul_neg_of_neg_of_pos h1 h2pos)⟩
      have h2lt : Q.Lt (Q.mul (Q.ofNat 2) (quadForm B x)) Q.zero := Q.lt_of_le_of_lt hup hsum_neg
      exact Biruni.q_lt_of_mul_pos_lt_mul_pos h2pos
        (Q.lt_congr (Q.mul_comm (Q.ofNat 2) _) (Q.eqv_symm (Q.zero_mul (Q.ofNat 2))) h2lt)
    · intro x hUx_zero
      have hq1 : Q.Eqv (quadForm B x) (quadForm (matCong U (diagMat e)) x) :=
        quadForm_congr (fun i j => Q.eqv_symm (hcong i j)) (fun _ => Q.eqv_refl _)
      have htot := Q.eqv_trans hq1 (Q.eqv_trans (quadForm_congruence U (diagMat e) x) (quadForm_diag e (matVec U x)))
      apply Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm htot)
      apply sumFin_nonneg
      intro i
      cases hb : isNegBool (e i) with
      | true =>
        have hz := hUx_zero i hb
        have ht : Q.Eqv (Q.mul (e i) (Q.mul (matVec U x i) (matVec U x i))) Q.zero :=
          Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _)
        exact Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm ht) (Q.le_refl Q.zero)
      | false => exact Q.mul_nonneg_of_nonneg_of_nonneg ((isNegBool_false_iff (e i)).1 hb) (Q.sq_nonneg _)
  -- Step 2: `countPred s ≤ countPos e` (apply the same argument to `-B`)
  let nB : Mat n := fun i j => Q.neg (B i j)
  have hpos_le : countPred s ≤ countPos e := by
    apply subspace_dim_le_of_neg_vs_nonneg s (fun i => isPosBool (e i)) U nB
    · intro x hx_nz hx_supp
      -- Show `quadForm B x > 0`, hence `quadForm nB x = -quadForm B x < 0`.
      have hlow := quadForm_gershgorin_lower hsym x
      have hsum_pos : Q.Lt Q.zero (sumFin (fun i => Q.mul (Q.ofNat 2) (Q.mul (Q.sub (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i))))) := by
        apply sumFin_pos_of_exists_pos
        · intro i
          cases hs : s i with
          | false =>
            have hz : Q.Eqv (x i) Q.zero := hx_supp i hs
            have ht : Q.Eqv (Q.mul (Q.ofNat 2) (Q.mul (Q.sub (B i i) (gershgorinRadius B i)) (Q.mul (x i) (x i)))) Q.zero :=
              Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _)
                (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _))) (Q.mul_zero _)
            exact Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm ht) (Q.le_refl Q.zero)
          | true =>
            have hd := Biruni.q_sub_pos_of_lt (hpos_disc i hs)
            exact Q.mul_nonneg_of_nonneg_of_nonneg (Q.le_of_lt h2pos)
              (Q.mul_nonneg_of_nonneg_of_nonneg (Q.le_of_lt hd) (Q.sq_nonneg (x i)))
        · match hx_nz with
          | ⟨i0, hi0⟩ =>
            cases hs : s i0 with
            | false => exact False.elim (hi0 (hx_supp i0 hs))
            | true =>
              have hd := Biruni.q_sub_pos_of_lt (hpos_disc i0 hs)
              exact ⟨i0, Q.mul_pos_of_pos_of_pos h2pos (Q.mul_pos_of_pos_of_pos hd (Q.sq_pos_of_ne_zero hi0))⟩
      have h2gt : Q.Lt Q.zero (Q.mul (Q.ofNat 2) (quadForm B x)) := Q.lt_of_lt_of_le hsum_pos hlow
      have hBpos : Q.Lt Q.zero (quadForm B x) :=
        Biruni.q_lt_of_mul_pos_lt_mul_pos h2pos
          (Q.lt_congr (Q.eqv_symm (Q.zero_mul (Q.ofNat 2))) (Q.mul_comm (Q.ofNat 2) _) h2gt)
      have hqn : Q.Eqv (quadForm nB x) (Q.neg (quadForm B x)) := by
        unfold quadForm dot matVec nB
        have s1 : ∀ i, Q.Eqv (Q.mul (x i) (sumFin (fun j => Q.mul (Q.neg (B i j)) (x j))))
                             (Q.neg (Q.mul (x i) (sumFin (fun j => Q.mul (B i j) (x j))))) := fun i =>
          Q.eqv_trans (Q.mul_congr (Q.eqv_refl _)
            (Q.eqv_trans (sumFin_congr (fun j => Q.neg_mul (B i j) (x j))) (sumFin_neg _))) (Q.mul_neg _ _)
        exact Q.eqv_trans (sumFin_congr s1) (sumFin_neg _)
      exact Q.lt_congr (Q.eqv_symm hqn) (Q.eqv_refl Q.zero) (Q.neg_neg_of_pos hBpos)
    · intro x hUx_zero
      -- `quadForm nB x = - quadForm B x = - ∑ e_i (Ux)_i^2 ≥ 0` since `e_i > 0 → (Ux)_i = 0`.
      have hqn : Q.Eqv (quadForm nB x) (Q.neg (quadForm B x)) := by
        unfold quadForm dot matVec nB
        have s1 : ∀ i, Q.Eqv (Q.mul (x i) (sumFin (fun j => Q.mul (Q.neg (B i j)) (x j))))
                             (Q.neg (Q.mul (x i) (sumFin (fun j => Q.mul (B i j) (x j))))) := fun i =>
          Q.eqv_trans (Q.mul_congr (Q.eqv_refl _)
            (Q.eqv_trans (sumFin_congr (fun j => Q.neg_mul (B i j) (x j))) (sumFin_neg _))) (Q.mul_neg _ _)
        exact Q.eqv_trans (sumFin_congr s1) (sumFin_neg _)
      have hB_le0 : Q.Le (quadForm B x) Q.zero := by
        have hq1 : Q.Eqv (quadForm B x) (quadForm (matCong U (diagMat e)) x) :=
          quadForm_congr (fun i j => Q.eqv_symm (hcong i j)) (fun _ => Q.eqv_refl _)
        have htot := Q.eqv_trans hq1 (Q.eqv_trans (quadForm_congruence U (diagMat e) x) (quadForm_diag e (matVec U x)))
        apply Q.le_congr (Q.eqv_symm htot) (Q.eqv_refl Q.zero)
        apply sumFin_nonpos
        intro i
        cases hb : isPosBool (e i) with
        | true =>
          have hz := hUx_zero i hb
          have ht : Q.Eqv (Q.mul (e i) (Q.mul (matVec U x i) (matVec U x i))) Q.zero :=
            Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (Q.eqv_trans (Q.mul_congr hz hz) (Q.zero_mul Q.zero))) (Q.mul_zero _)
          exact Q.le_congr (Q.eqv_symm ht) (Q.eqv_refl Q.zero) (Q.le_refl Q.zero)
        | false => exact Q.mul_nonpos_of_nonpos_of_nonneg ((isPosBool_false_iff (e i)).1 hb) (Q.sq_nonneg _)
      exact Q.le_congr (Q.eqv_refl Q.zero) (Q.eqv_symm hqn) (Q.neg_nonneg_of_nonpos hB_le0)
  -- Step 3: Pigeonhole arithmetic: `countPos e + countZero e + countNeg e = n = countPred s + countPred (not ∘ s)`!
  have hsum_e := count_pos_zero_neg_sum e
  have hsum_s := countPred_add_compl s
  have hpn_eq : countPos e + countNeg e = n := by
    apply nat_le_antisymm
    · have h1 : countPos e + countNeg e ≤ (countPos e + countZero e) + countNeg e :=
        nat_add_le_add_right (nat_add_le_add_left (nat_zero_le (countZero e)) (countPos e)) (countNeg e)
      rw [hsum_e] at h1
      exact h1
    · have h2 : countPred s + countPred (fun i => boolNot (s i)) ≤ countPos e + countNeg e :=
        nat_add_le_add hpos_le hneg_le
      rw [hsum_s] at h2
      exact h2
  have hpos_eq : countPos e = countPred s := by
    apply nat_le_antisymm _ hpos_le
    match natTri (countPred s) (countPos e) with
    | .lt hgt =>
      have s1 : countPred s + countPred (fun i => boolNot (s i)) < countPos e + countPred (fun i => boolNot (s i)) :=
        nat_add_lt_add_right hgt _
      have s2 : countPos e + countPred (fun i => boolNot (s i)) ≤ countPos e + countNeg e :=
        nat_add_le_add_left hneg_le (countPos e)
      have hbad : countPred s + countPred (fun i => boolNot (s i)) < countPos e + countNeg e :=
        nat_lt_of_lt_of_le s1 s2
      rw [hsum_s, hpn_eq] at hbad
      exact False.elim (nat_not_lt_self n hbad)
    | .eq heq => rw [heq]; exact nat_le_refl _
    | .gt hlt => exact nat_le_of_lt hlt
  have hneg_eq : countNeg e = countPred (fun i => boolNot (s i)) := by
    have h1 : countPos e + countNeg e = countPred s + countPred (fun i => boolNot (s i)) :=
      Eq.trans hpn_eq hsum_s.symm
    rw [hpos_eq] at h1
    exact nat_add_left_cancel h1
  have hzero_eq : countZero e = 0 := by
    have h1 : (countPos e + countZero e) + countNeg e = (countPos e + 0) + countNeg e :=
      Eq.trans hsum_e hpn_eq.symm
    exact nat_add_left_cancel (nat_add_right_cancel h1)
  exact ⟨hpos_eq, hzero_eq, hneg_eq⟩

end Sylvester
end BiruniMorse
