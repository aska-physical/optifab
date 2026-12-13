/-
Axiom-free integer ring and order core derived directly from `Int.ofNat`,
`Int.negSucc`, and `Int.NonNeg`, with zero dependency on `propext`,
`Quot.sound`, or `Classical.choice`.
-/

namespace Athermal
open Int (ofNat negSucc subNatNat)

-- Basic integer arithmetic via subNatNat

theorem diffStep (a b : Nat) : subNatNat (a + 1) (b + 1) = subNatNat a b := by
  unfold subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diffShift (a b n : Nat) : subNatNat (a + n) (b + n) = subNatNat a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (diffStep (a + n) (b + n)).trans ih

theorem diffZero (a : Nat) : subNatNat a 0 = (a : Int) := by
  unfold subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
  rfl

theorem zeroDiff (a : Nat) : subNatNat 0 a = -(a : Int) := by
  cases a <;> rfl

theorem addComm (x y : Int) : x + y = y + x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg ofNat (Nat.add_comm a b)
  case negSucc.negSucc a b => exact congrArg (fun n => negSucc n.succ) (Nat.add_comm a b)
  all_goals rfl

theorem addZero (x : Int) : x + 0 = x := by cases x <;> rfl
theorem zeroAdd (x : Int) : 0 + x = x := (addComm _ _).trans (addZero x)

theorem negNeg (x : Int) : - -x = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

theorem addDiff (a b c : Nat) : (a : Int) + subNatNat b c = subNatNat (a + b) c := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [diffZero, diffZero]; rfl
    | succ => rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, diffZero]; exact congrArg ofNat (Nat.add_succ a b).symm
    | succ c => rw [diffStep, Nat.add_succ, diffStep, ih]

theorem negAddDiff (a b c : Nat) : negSucc a + subNatNat b c = subNatNat b (c + (a + 1)) := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [Nat.zero_add]; rfl
    | succ c => rw [Nat.succ_add, Nat.add_succ c a, Nat.add_comm c a]; rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, Nat.zero_add]; rfl
    | succ c => rw [diffStep, Nat.succ_add, diffStep, ih]

def posPart : Int → Nat
  | ofNat n => n
  | negSucc _ => 0

def negPart : Int → Nat
  | ofNat _ => 0
  | negSucc n => n + 1

theorem parts (x : Int) : subNatNat (posPart x) (negPart x) = x := by
  cases x with
  | ofNat n => exact diffZero n
  | negSucc => rfl

theorem moveDiff (x : Int) (a b : Nat) :
    x + subNatNat a b = subNatNat (posPart x + a) (negPart x + b) := by
  cases x with
  | ofNat n => unfold negPart posPart; rw [Nat.zero_add, ← addDiff]; rfl
  | negSucc n => unfold negPart posPart; rw [Nat.zero_add, Nat.add_comm (n + 1), negAddDiff]

theorem addAssoc (x y z : Int) : x + y + z = x + (y + z) := by
  have swap (a b : Nat) (s t : Int) : s + (t + subNatNat a b) = t + (s + subNatNat a b) := by
    rw [moveDiff, moveDiff, moveDiff, moveDiff, ← Nat.add_assoc, ← Nat.add_assoc,
      Nat.add_comm (posPart s), Nat.add_comm (negPart s), Nat.add_assoc, Nat.add_assoc]
  rw [addComm (x + y), addComm y z, ← parts y, swap _ _ z x]

theorem addLeftComm (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← addAssoc, addComm x y, addAssoc]

theorem addRightComm (x y z : Int) : x + y + z = x + z + y := by
  rw [addAssoc, addComm y z, ← addAssoc]

theorem negAddCancel (x : Int) : -x + x = 0 := by
  have h (n : Nat) : subNatNat n n = 0 := by
    have e := diffShift 0 0 n
    rw [Nat.zero_add] at e
    exact e
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact h (n + 1)
  | negSucc n => exact h (n + 1)

theorem addNegCancel (x : Int) : x + -x = 0 := (addComm x (-x)).trans (negAddCancel x)

theorem eqNegOfAddEqZero {x y : Int} (h : x + y = 0) : x = -y := by
  rw [← zeroAdd (-y), ← h, addAssoc, addNegCancel, addZero]

theorem negAdd (x y : Int) : -(x + y) = -x + -y := by
  symm
  apply eqNegOfAddEqZero
  rw [addAssoc, addLeftComm (-y), ← addAssoc, negAddCancel, zeroAdd, negAddCancel]

theorem subDef (x y : Int) : x - y = x + -y := rfl

theorem addSubCancel (x y : Int) : x + y - y = x := by
  rw [subDef, addAssoc, addNegCancel, addZero]

theorem subAddCancel (x y : Int) : x - y + y = x := by
  rw [subDef, addAssoc, negAddCancel, addZero]

theorem subSelf (x : Int) : x - x = 0 := addNegCancel x
theorem subZero (x : Int) : x - 0 = x := addZero x
theorem zeroSub (x : Int) : 0 - x = -x := zeroAdd (-x)
theorem negSub (x y : Int) : -(x - y) = y - x := by
  rw [subDef, negAdd, negNeg, addComm, ← subDef]

theorem addLeftCancel {x y z : Int} (h : x + y = x + z) : y = z := by
  have h2 : -x + (x + y) = -x + (x + z) := congrArg (-x + ·) h
  rw [← addAssoc, ← addAssoc, negAddCancel, zeroAdd, zeroAdd] at h2
  exact h2

theorem addRightCancel {x y z : Int} (h : y + x = z + x) : y = z := by
  rw [addComm y x, addComm z x] at h
  exact addLeftCancel h

-- Multiplication ring laws

theorem mulComm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg ofNat (Nat.mul_comm a b)
  case ofNat.negSucc a b => exact congrArg Int.negOfNat (Nat.mul_comm a (b + 1))
  case negSucc.ofNat a b => exact congrArg Int.negOfNat (Nat.mul_comm (a + 1) b)
  case negSucc.negSucc a b => exact congrArg ofNat (Nat.mul_comm (a + 1) (b + 1))

theorem mulZero (x : Int) : x * 0 = 0 := by cases x <;> rfl
theorem zeroMul (x : Int) : 0 * x = 0 := (mulComm _ _).trans (mulZero x)

theorem mulOne (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n => exact congrArg ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n + 1))

theorem oneMul (x : Int) : 1 * x = x := (mulComm _ _).trans (mulOne x)

theorem scaleDiff (n a b : Nat) : (n : Int) * subNatNat a b = subNatNat (n * a) (n * b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (zeroDiff (n * (b + 1))).symm
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.mul_zero, diffZero]; rfl
    | succ b => rw [diffStep, Nat.mul_succ, Nat.mul_succ, diffShift, ih]

theorem negScale (n : Nat) (x : Int) : -(n : Int) * x = -((n : Int) * x) := by
  cases n with
  | zero => change 0 * x = -(0 * x); rw [zeroMul]; rfl
  | succ n =>
    cases x with
    | ofNat => rfl
    | negSucc k => exact (negNeg (ofNat ((n + 1) * (k + 1)))).symm

theorem diffAdd (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a + c) (b + d) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [Nat.zero_add]; exact zeroAdd _
    | succ b => rw [Nat.add_comm (b + 1)]; exact negAddDiff b c d
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.zero_add, addDiff]
    | succ b => rw [diffStep, Nat.succ_add, Nat.succ_add, diffStep, ih]

theorem scaleAdd (n : Nat) (x y : Int) : (n : Int) * (x + y) = (n : Int) * x + (n : Int) * y := by
  rw [← parts x, ← parts y, diffAdd, scaleDiff, scaleDiff, scaleDiff,
    diffAdd, Nat.mul_add, Nat.mul_add]

theorem mulAdd (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat n => exact scaleAdd n y z
  | negSucc n =>
    change -(↑(n + 1) : Int) * (y + z) = -(↑(n + 1) : Int) * y + -(↑(n + 1) : Int) * z
    rw [negScale, negScale, negScale, scaleAdd, negAdd]

theorem addMul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mulComm, mulAdd, mulComm z x, mulComm z y]

theorem negMul (x y : Int) : (-x) * y = -(x * y) := by
  apply eqNegOfAddEqZero
  rw [← addMul, negAddCancel, zeroMul]

theorem mulNeg (x y : Int) : x * (-y) = -(x * y) := by
  rw [mulComm, negMul, mulComm]

theorem mulSub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [subDef, mulAdd, mulNeg, ← subDef]

theorem subMul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [subDef, addMul, negMul, ← subDef]

theorem natCastSucc (n : Nat) : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl

theorem natMulAssoc (n : Nat) (y z : Int) : ((n : Int) * y) * z = (n : Int) * (y * z) := by
  induction n with
  | zero =>
    change (0 * y) * z = 0 * (y * z)
    rw [zeroMul, zeroMul, zeroMul]
  | succ n ih =>
    rw [natCastSucc, addMul, oneMul, addMul, ih, addMul, oneMul]

theorem mulAssoc (x y z : Int) : x * y * z = x * (y * z) := by
  cases x with
  | ofNat n => exact natMulAssoc n y z
  | negSucc n =>
    change (-(↑(n + 1) : Int) * y) * z = -(↑(n + 1) : Int) * (y * z)
    rw [negMul, negMul, negMul, natMulAssoc]

theorem mulLeftComm (x y z : Int) : x * (y * z) = y * (x * z) := by
  rw [← mulAssoc, mulComm x y, mulAssoc]

private def isZeroInt : Int → Prop
  | ofNat Nat.zero => True
  | ofNat (Nat.succ _) => False
  | negSucc _ => False

private theorem ofNatSuccNeZero (k : Nat) (h : ofNat (Nat.succ k) = 0) : False :=
  Eq.mp (congrArg isZeroInt h).symm trivial

theorem mulEqZero {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => exact Or.inl rfl
    | succ a =>
      cases y with
      | ofNat b =>
        cases b with
        | zero => exact Or.inr rfl
        | succ b =>
          exact False.elim (ofNatSuccNeZero ((a + 1) * b + a) h)
      | negSucc b =>
        have h' : -(ofNat ((a + 1) * (b + 1))) = 0 := h
        have h'' : ofNat ((a + 1) * (b + 1)) = 0 := by
          have := congrArg (- ·) h'
          rw [negNeg] at this
          exact this
        exact False.elim (ofNatSuccNeZero ((a + 1) * b + a) h'')
  | negSucc a =>
    cases y with
    | ofNat b =>
      cases b with
      | zero => exact Or.inr rfl
      | succ b =>
        have h' : -(ofNat ((a + 1) * (b + 1))) = 0 := h
        have h'' : ofNat ((a + 1) * (b + 1)) = 0 := by
          have := congrArg (- ·) h'
          rw [negNeg] at this
          exact this
        exact False.elim (ofNatSuccNeZero ((a + 1) * b + a) h'')
    | negSucc b =>
      exact False.elim (ofNatSuccNeZero ((a + 1) * b + a) h)

-- Axiom-free order laws via Int.NonNeg (a <= b is Int.NonNeg (b - a))

theorem nonnegOfOfNat (n : Nat) : Int.NonNeg (ofNat n) := Int.NonNeg.mk n

theorem nonnegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk a =>
    cases hy with
    | mk b => exact Int.NonNeg.mk (a + b)

theorem nonnegMul {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x * y) := by
  cases hx with
  | mk a =>
    cases hy with
    | mk b => exact Int.NonNeg.mk (a * b)

theorem nonnegEqOfNat {x : Int} (hx : Int.NonNeg x) : ∃ n : Nat, x = ofNat n := by
  cases hx with
  | mk n => exact ⟨n, rfl⟩

theorem nonnegNegSuccFalse (n : Nat) : ¬ Int.NonNeg (negSucc n) := by
  intro h
  cases h

theorem leOfSubNonneg {a b : Int} (h : Int.NonNeg (b - a)) : a ≤ b := h
theorem subNonnegOfLe {a b : Int} (h : a ≤ b) : Int.NonNeg (b - a) := h

theorem leRefl (a : Int) : a ≤ a := by
  apply leOfSubNonneg
  rw [subSelf]
  exact Int.NonNeg.mk 0

theorem leTrans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have h := nonnegAdd (subNonnegOfLe h1) (subNonnegOfLe h2)
  have e : (b - a) + (c - b) = c - a := by
    rw [subDef, subDef, subDef, addComm b (-a), addAssoc, ← addAssoc b, addComm b c,
      addAssoc c b (-b), addNegCancel, addZero, addComm]
  rw [e] at h
  exact h

theorem leAntisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases nonnegEqOfNat (subNonnegOfLe h1) with ⟨n, hba⟩
  rcases nonnegEqOfNat (subNonnegOfLe h2) with ⟨m, hab⟩
  have e : (b - a) + (a - b) = 0 := by
    rw [subDef, subDef, addAssoc, ← addAssoc (-a), negAddCancel, zeroAdd, addNegCancel]
  have e2 : ofNat (n + m) = ofNat 0 := by
    change ofNat n + ofNat m = 0
    rw [← hba, ← hab]
    exact e
  have hnm : n + m = 0 := Int.ofNat.inj e2
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.succ_add] at hnm
      exact False.elim (Nat.succ_ne_zero _ hnm)
  have hba0 : b - a = 0 := by
    rw [hba, hn]
    rfl
  have hba1 := congrArg (· + a) hba0
  rw [subAddCancel, zeroAdd] at hba1
  exact hba1.symm

theorem leAddLeft {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := by
  apply leOfSubNonneg
  have e : (c + b) - (c + a) = b - a := by
    rw [subDef, negAdd, addAssoc, addLeftComm b (-c), ← addAssoc, addNegCancel, zeroAdd,
      ← subDef]
  rw [e]
  exact subNonnegOfLe h

theorem leAddRight {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  rw [addComm a c, addComm b c]
  exact leAddLeft h c

theorem leAdd {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  leTrans (leAddRight h1 c) (leAddLeft h2 b)

theorem leOfAddLeAddLeft {a b c : Int} (h : c + a ≤ c + b) : a ≤ b := by
  have h2 := leAddLeft h (-c)
  rw [← addAssoc, ← addAssoc, negAddCancel, zeroAdd, zeroAdd] at h2
  exact h2

theorem leOfAddLeAddRight {a b c : Int} (h : a + c ≤ b + c) : a ≤ b := by
  rw [addComm a c, addComm b c] at h
  exact leOfAddLeAddLeft h

theorem negLeNeg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  apply leOfSubNonneg
  have e : -a - -b = b - a := by
    rw [subDef, negNeg, addComm, ← subDef]
  rw [e]
  exact subNonnegOfLe h

theorem leSubLeft {a b c : Int} (h : a ≤ b) : a - c ≤ b - c :=
  leAddRight h (-c)

theorem leSub {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c :=
  leAdd h1 (negLeNeg h2)

theorem ltDef {a b : Int} : (a < b) = (a + 1 ≤ b) := rfl

theorem leOfLt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    apply leOfSubNonneg
    have e : (a + 1) - a = ofNat 1 := by
      rw [subDef, addComm a 1, addAssoc, addNegCancel, addZero]
      rfl
    rw [e]
    exact Int.NonNeg.mk 1
  exact leTrans h1 h

theorem ltTrans {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c :=
  leTrans h1 (leOfLt h2)

theorem ltOfLeOfLt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  leTrans (leAddRight h1 1) h2

theorem ltOfLtOfLe {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  leTrans h1 h2

theorem notLeOfLt {a b : Int} (h : a < b) : ¬ b ≤ a := by
  intro hba
  have h1 : a + 1 ≤ a := leTrans h hba
  have hn := subNonnegOfLe h1
  have e : a - (a + 1) = negSucc 0 := by
    rw [subDef, negAdd, ← addAssoc, addNegCancel, zeroAdd]
    rfl
  rw [e] at hn
  exact nonnegNegSuccFalse 0 hn

theorem notLtOfLe {a b : Int} (h : a ≤ b) : ¬ b < a := by
  intro hlt
  exact notLeOfLt hlt h

theorem ltAddLeft {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  show (c + a) + 1 ≤ c + b
  rw [addAssoc]
  exact leAddLeft h c

theorem ltAddRight {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rw [addComm a c, addComm b c]
  exact ltAddLeft h c

theorem ltAdd {a b c d : Int} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  ltTrans (ltAddRight h1 c) (ltAddLeft h2 b)

theorem ltOfAddLtAddLeft {a b c : Int} (h : c + a < c + b) : a < b := by
  have h2 : c + (a + 1) ≤ c + b := by
    rw [← addAssoc]
    exact h
  exact leOfAddLeAddLeft h2

theorem ofNatSuccSubOne (n : Nat) : ofNat (n + 1) - 1 = ofNat n := by
  change subNatNat (n + 1) 1 = ofNat n
  rw [diffStep n 0, diffZero]
  rfl

theorem negLtNeg {a b : Int} (h : a < b) : -b < -a := by
  show -b + 1 ≤ -a
  apply leOfSubNonneg
  have e : -a - (-b + 1) = b - (a + 1) := by
    rw [subDef, subDef, negAdd, negNeg, negAdd, addComm (-a) (b + -1), addAssoc,
      addComm (-1) (-a)]
  rw [e]
  exact subNonnegOfLe h

theorem zeroLeOfOfNat (n : Nat) : (0 : Int) ≤ ofNat n := by
  apply leOfSubNonneg
  rw [subZero]
  exact Int.NonNeg.mk n

theorem negSuccLtZero (n : Nat) : negSucc n < (0 : Int) := by
  show negSucc n + 1 ≤ 0
  apply leOfSubNonneg
  rw [zeroSub, negAdd]
  have e : -negSucc n = ofNat (n + 1) := rfl
  rw [e]
  change Int.NonNeg (ofNat (n + 1) - 1)
  rw [ofNatSuccSubOne]
  exact Int.NonNeg.mk n

theorem zeroLtOfNatSucc (n : Nat) : (0 : Int) < ofNat (n + 1) := by
  show (0 : Int) + 1 ≤ ofNat (n + 1)
  apply leOfSubNonneg
  rw [zeroAdd, ofNatSuccSubOne]
  exact Int.NonNeg.mk n

theorem leOrLt (a b : Int) : a ≤ b ∨ b < a := by
  cases h : b - a with
  | ofNat n =>
    left
    apply leOfSubNonneg
    rw [h]
    exact Int.NonNeg.mk n
  | negSucc n =>
    right
    show b + 1 ≤ a
    apply leOfSubNonneg
    have e : a - (b + 1) = -(b - a) - 1 := by
      rw [subDef, negSub, subDef, subDef, negAdd, addAssoc]
    rw [e, h]
    change Int.NonNeg (ofNat (n + 1) - 1)
    rw [ofNatSuccSubOne]
    exact Int.NonNeg.mk n

theorem ltOrEqOfLe {a b : Int} (h : a ≤ b) : a < b ∨ a = b := by
  cases he : b - a with
  | ofNat n =>
    cases n with
    | zero =>
      right
      have h1 := congrArg (· + a) he
      change b - a + a = 0 + a at h1
      rw [subAddCancel, zeroAdd] at h1
      exact h1.symm
    | succ n =>
      left
      show a + 1 ≤ b
      apply leOfSubNonneg
      have e : b - (a + 1) = (b - a) - 1 := by
        rw [subDef, subDef, subDef, negAdd, addAssoc]
      rw [e, he, ofNatSuccSubOne]
      exact Int.NonNeg.mk n
  | negSucc n =>
    have hn := subNonnegOfLe h
    rw [he] at hn
    exact False.elim (nonnegNegSuccFalse n hn)

theorem mulNonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  apply leOfSubNonneg
  rw [subZero]
  have ha' : Int.NonNeg a := by rw [← subZero a]; exact subNonnegOfLe ha
  have hb' : Int.NonNeg b := by rw [← subZero b]; exact subNonnegOfLe hb
  exact nonnegMul ha' hb'

theorem mulNonnegOfNonposOfNonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have ha' : 0 ≤ -a := negLeNeg ha
  have hb' : 0 ≤ -b := negLeNeg hb
  have hm := mulNonneg ha' hb'
  rw [negMul, mulNeg, negNeg] at hm
  exact hm

theorem mulNonposOfNonnegOfNonpos {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have hb' : 0 ≤ -b := negLeNeg hb
  have hm := mulNonneg ha hb'
  rw [mulNeg] at hm
  have h2 := negLeNeg hm
  rw [negNeg] at h2
  exact h2

theorem mulPos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases ea : a - 1 with
  | ofNat m =>
    cases eb : b - 1 with
    | ofNat n =>
      have hae : a = ofNat (m + 1) := by
        have := congrArg (· + 1) ea
        rw [subAddCancel] at this
        exact this
      have hbe : b = ofNat (n + 1) := by
        have := congrArg (· + 1) eb
        rw [subAddCancel] at this
        exact this
      rw [hae, hbe]
      change (0 : Int) < ofNat ((m + 1) * (n + 1))
      rw [Nat.mul_succ, Nat.add_succ]
      exact zeroLtOfNatSucc _
    | negSucc n =>
      have hn : Int.NonNeg (b - 1) := by
        have := subNonnegOfLe hb
        rw [zeroAdd] at this
        exact this
      rw [eb] at hn
      exact False.elim (nonnegNegSuccFalse n hn)
  | negSucc m =>
    have hn : Int.NonNeg (a - 1) := by
      have := subNonnegOfLe ha
      rw [zeroAdd] at this
      exact this
    rw [ea] at hn
    exact False.elim (nonnegNegSuccFalse m hn)

theorem mulNegOfPosOfNeg {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hb' : 0 < -b := negLtNeg hb
  have hm := mulPos ha hb'
  rw [mulNeg] at hm
  have h2 := negLtNeg hm
  rw [negNeg] at h2
  exact h2

theorem mulLeMulOfNonnegLeft {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply leOfSubNonneg
  rw [← mulSub]
  have hba : 0 ≤ b - a := by
    apply leOfSubNonneg
    rw [subZero]
    exact subNonnegOfLe h
  have hm := mulNonneg hc hba
  rw [← subZero (c * (b - a))]
  exact subNonnegOfLe hm

theorem mulLeMulOfNonnegRight {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mulComm a c, mulComm b c]
  exact mulLeMulOfNonnegLeft h hc

theorem mulLeMulOfNonposLeft {a b c : Int} (h : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have hc' : 0 ≤ -c := negLeNeg hc
  have hm := mulLeMulOfNonnegLeft h hc'
  rw [negMul, negMul] at hm
  have h2 := negLeNeg hm
  rw [negNeg, negNeg] at h2
  exact h2

theorem mulLeMulOfNonposRight {a b c : Int} (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  rw [mulComm b c, mulComm a c]
  exact mulLeMulOfNonposLeft h hc

theorem mulLtMulOfPosLeft {a b c : Int} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hba : 0 < b - a := by
    have h2 := ltAddRight h (-a)
    rw [addNegCancel] at h2
    exact h2
  have hm := mulPos hc hba
  rw [mulSub] at hm
  have h3 := ltAddRight hm (c * a)
  rw [zeroAdd, subAddCancel] at h3
  exact h3

theorem mulLtMulOfPosRight {a b c : Int} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mulComm a c, mulComm b c]
  exact mulLtMulOfPosLeft h hc

theorem mulLtMulOfNegLeft {a b c : Int} (h : a < b) (hc : c < 0) : c * b < c * a := by
  have hc' : 0 < -c := negLtNeg hc
  have hm := mulLtMulOfPosLeft h hc'
  rw [negMul, negMul] at hm
  have h2 := negLtNeg hm
  rw [negNeg, negNeg] at h2
  exact h2

theorem leOfMulLeMulRight {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rcases leOrLt a b with hab | hba
  · exact hab
  · exact False.elim (notLeOfLt (mulLtMulOfPosRight hba hc) h)

end Athermal
