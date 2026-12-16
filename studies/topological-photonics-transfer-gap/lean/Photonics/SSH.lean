import Photonics.Trace
namespace OptiFab

abbrev State := Nat → Z × Z
def gamma (u : State) : State := fun n => ((u n).1, neg (u n).2)
def prevB (u : State) : Nat → Z
  | 0 => pos 0
  | n+1 => (u n).2

def H (a b : Z) (u : State) : State := fun n =>
  (a ＊ (u n).2 ＋ b ＊ prevB u n, a ＊ (u n).1 ＋ b ＊ (u (n+1)).1)

theorem involution (u : State) (n : Nat) : gamma (gamma u) n = u n := rfl

theorem chiral (a b : Z) (u : State) (n : Nat) :
    (gamma (H a b u) n).1 ＋ (H a b (gamma u) n).1 ≃ pos 0 ∧
    (gamma (H a b u) n).2 ＋ (H a b (gamma u) n).2 ≃ pos 0 := by
  have g : prevB (gamma u) n = neg (prevB u n) := by cases n <;> rfl
  unfold H
  rw [g]
  unfold gamma
  constructor <;> poly

def edge (f : Nat → Z) : State := fun n => (f n,pos 0)
theorem zero_mode (a b : Z) (f : Nat → Z) (n : Nat) :
    (H a b (edge f) n).1 ≃ pos 0 ∧
    ((H a b (edge f) n).2 ≃ pos 0 ↔ b ＊ f (n+1) ≃ neg a ＊ f n) := by
  have g : prevB (edge f) n = pos 0 := by cases n <;> rfl
  unfold H
  rw [g]
  unfold edge
  constructor
  · poly
  · rw [show neg a ＊ f n = neg (a ＊ f n) by apply pairEq <;> poly]
    generalize a ＊ f n = x
    generalize b ＊ f (n+1) = y
    change x ＋ y ≃ pos 0 ↔ y ≃ neg x
    unfold balance Same add neg pos
    rw [Nat.add_zero, Nat.add_zero, Nat.add_comm x.p, Nat.add_comm x.m]

def zp (x : Z) : Nat → Z
  | 0 => pos 1
  | n+1 => x ＊ zp x n

-- Clearing b^n gives the unique geometric progression for nonzero b.
theorem edge_ratio (a b : Z) (f : Nat → Z)
    (h : ∀ i, (H a b (edge f) i).2 ≃ pos 0) (n : Nat) :
    zp b n ＊ f n ≃ zp (neg a) n ＊ f 0 := by
  induction n with
  | zero => unfold zp; poly
  | succ n ih =>
    have e := (zero_mode a b f n).2.mp (h n)
    rw [zp, zp, ma, ml]
    rw [mc (zp b n)]
    apply chain (times e _)
    rw [ma, mc (f n), mc (neg a), ma (neg a), mc (neg a)]
    exact times ih _
#print axioms involution
#print axioms chiral
#print axioms zero_mode
#print axioms edge_ratio
