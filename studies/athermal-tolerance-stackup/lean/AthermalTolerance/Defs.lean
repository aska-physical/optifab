/-
Athermalized tolerance stackup: definitions and basic structural lemmas,
axiom-free over `IntCore`.

Fixed-point units (all quantities are exact integers):
  * `len`      : component nominal length in cm
  * `alpha`    : CTE in 0.1 ppm/K (1e-7 /K), so `len * alpha` is nm/K exactly
  * `halfTol`  : manufacturing half-tolerance in nm
  * `c0`       : nominal clearance in nm
  * `dT`       : temperature excursion in K
  * `deltas`   : signed manufacturing deviations in nm, |delta_i| <= halfTol_i
-/
import AthermalTolerance.IntCore

namespace Athermal
open Int (ofNat negSucc)

structure Component where
  sign : Int
  len : Int
  alpha : Int
  halfTol : Int

def Valid : List Component → Prop
  | [] => True
  | c :: cs => ((c.sign = 1 ∨ c.sign = -1) ∧ 0 ≤ c.halfTol) ∧ Valid cs

def WithinTol : List Component → List Int → Prop
  | [], ds =>
    match ds with
    | [] => True
    | _ :: _ => False
  | c :: cs, ds =>
    match ds with
    | [] => False
    | d :: ds' => -c.halfTol ≤ d ∧ d ≤ c.halfTol ∧ WithinTol cs ds'

def thermal (c : Component) : Int := c.sign * c.len * c.alpha

def Sth : List Component → Int
  | [] => 0
  | c :: cs => thermal c + Sth cs

def tolHalfWidth : List Component → Int
  | [] => 0
  | c :: cs => c.halfTol + tolHalfWidth cs

def posThermalTerm (c : Component) : Int :=
  match c.sign with
  | ofNat n =>
    match n with
    | Nat.zero => 0
    | Nat.succ Nat.zero => c.len * c.alpha
    | Nat.succ (Nat.succ _) => 0
  | negSucc _ => 0

def negThermalTerm (c : Component) : Int :=
  match c.sign with
  | ofNat _ => 0
  | negSucc n =>
    match n with
    | Nat.zero => c.len * c.alpha
    | Nat.succ _ => 0

def posThermalSum : List Component → Int
  | [] => 0
  | c :: cs => posThermalTerm c + posThermalSum cs

def negThermalSum : List Component → Int
  | [] => 0
  | c :: cs => negThermalTerm c + negThermalSum cs

def devSum : List Component → List Int → Int
  | [], _ => 0
  | c :: cs, ds =>
    match ds with
    | [] => 0
    | d :: ds' => c.sign * d + devSum cs ds'

def clearance (c0 : Int) (cs : List Component) (dT : Int) (deltas : List Int) : Int :=
  c0 + Sth cs * dT + devSum cs deltas

def minThermal (cs : List Component) (dTmin dTmax : Int) : Int :=
  match Sth cs with
  | ofNat _ => Sth cs * dTmin
  | negSucc _ => Sth cs * dTmax

def maxThermal (cs : List Component) (dTmin dTmax : Int) : Int :=
  match Sth cs with
  | ofNat _ => Sth cs * dTmax
  | negSucc _ => Sth cs * dTmin

def worstCaseMin (c0 : Int) (cs : List Component) (dTmin dTmax : Int) : Int :=
  c0 + minThermal cs dTmin dTmax - tolHalfWidth cs

def worstCaseMax (c0 : Int) (cs : List Component) (dTmin dTmax : Int) : Int :=
  c0 + maxThermal cs dTmin dTmax + tolHalfWidth cs

def minCornerTemp (cs : List Component) (dTmin dTmax : Int) : Int :=
  match Sth cs with
  | ofNat _ => dTmin
  | negSucc _ => dTmax

def maxCornerTemp (cs : List Component) (dTmin dTmax : Int) : Int :=
  match Sth cs with
  | ofNat _ => dTmax
  | negSucc _ => dTmin

def minCornerDeltas : List Component → List Int
  | [] => []
  | c :: cs => (-c.sign * c.halfTol) :: minCornerDeltas cs

def maxCornerDeltas : List Component → List Int
  | [] => []
  | c :: cs => (c.sign * c.halfTol) :: maxCornerDeltas cs

def zeroDeltas : List Component → List Int
  | [] => []
  | _ :: cs => 0 :: zeroDeltas cs

theorem sign_sq {s : Int} (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with h1 | h1
  · rw [h1]; rfl
  · rw [h1]; rfl

theorem valid_append {cs1 cs2 : List Component} :
    Valid (cs1 ++ cs2) ↔ Valid cs1 ∧ Valid cs2 := by
  induction cs1 with
  | nil =>
    constructor
    · intro h; exact ⟨trivial, h⟩
    · intro h; exact h.2
  | cons c cs ih =>
    constructor
    · intro h
      have ⟨h1, h2⟩ := ih.mp h.2
      exact ⟨⟨h.1, h1⟩, h2⟩
    · intro h
      exact ⟨h.1.1, ih.mpr ⟨h.1.2, h.2⟩⟩

theorem withinTol_length {cs : List Component} {ds : List Int} (hw : WithinTol cs ds) :
    ds.length = cs.length := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons _ _ => exact False.elim hw
  | cons c cs ih =>
    cases ds with
    | nil => exact False.elim hw
    | cons d ds => exact congrArg Nat.succ (ih hw.2.2)

theorem devSum_zero (cs : List Component) : devSum cs (zeroDeltas cs) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.sign * 0 + devSum cs (zeroDeltas cs) = 0
    rw [mulZero, zeroAdd, ih]

theorem devSum_minCorner {cs : List Component} (hv : Valid cs) :
    devSum cs (minCornerDeltas cs) = -tolHalfWidth cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.sign * (-c.sign * c.halfTol) + devSum cs (minCornerDeltas cs) =
      -(c.halfTol + tolHalfWidth cs)
    rw [ih hv.2, negAdd, negMul, mulNeg, ← mulAssoc, sign_sq hv.1.1, oneMul]

theorem devSum_maxCorner {cs : List Component} (hv : Valid cs) :
    devSum cs (maxCornerDeltas cs) = tolHalfWidth cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.sign * (c.sign * c.halfTol) + devSum cs (maxCornerDeltas cs) =
      c.halfTol + tolHalfWidth cs
    rw [ih hv.2, ← mulAssoc, sign_sq hv.1.1, oneMul]

theorem withinTol_minCorner {cs : List Component} (hv : Valid cs) :
    WithinTol cs (minCornerDeltas cs) := by
  induction cs with
  | nil => exact trivial
  | cons c cs ih =>
    refine ⟨?_, ?_, ih hv.2⟩
    · rcases hv.1.1 with h1 | h1
      · rw [h1, negMul, oneMul]; exact leRefl _
      · rw [h1, negNeg, oneMul]; exact leTrans (negLeNeg hv.1.2) hv.1.2
    · rcases hv.1.1 with h1 | h1
      · rw [h1, negMul, oneMul]; exact leTrans (negLeNeg hv.1.2) hv.1.2
      · rw [h1, negNeg, oneMul]; exact leRefl _

theorem withinTol_maxCorner {cs : List Component} (hv : Valid cs) :
    WithinTol cs (maxCornerDeltas cs) := by
  induction cs with
  | nil => exact trivial
  | cons c cs ih =>
    refine ⟨?_, ?_, ih hv.2⟩
    · rcases hv.1.1 with h1 | h1
      · rw [h1, oneMul]; exact leTrans (negLeNeg hv.1.2) hv.1.2
      · rw [h1, negMul, oneMul]; exact leRefl _
    · rcases hv.1.1 with h1 | h1
      · rw [h1, oneMul]; exact leRefl _
      · rw [h1, negMul, oneMul]; exact leTrans (negLeNeg hv.1.2) hv.1.2

theorem minCornerTemp_valid (cs : List Component) {dTmin dTmax : Int} (hT : dTmin ≤ dTmax) :
    dTmin ≤ minCornerTemp cs dTmin dTmax ∧ minCornerTemp cs dTmin dTmax ≤ dTmax := by
  unfold minCornerTemp
  cases Sth cs with
  | ofNat _ => exact ⟨leRefl dTmin, hT⟩
  | negSucc _ => exact ⟨hT, leRefl dTmax⟩

theorem maxCornerTemp_valid (cs : List Component) {dTmin dTmax : Int} (hT : dTmin ≤ dTmax) :
    dTmin ≤ maxCornerTemp cs dTmin dTmax ∧ maxCornerTemp cs dTmin dTmax ≤ dTmax := by
  unfold maxCornerTemp
  cases Sth cs with
  | ofNat _ => exact ⟨hT, leRefl dTmax⟩
  | negSucc _ => exact ⟨leRefl dTmin, hT⟩

theorem sth_append (cs1 cs2 : List Component) : Sth (cs1 ++ cs2) = Sth cs1 + Sth cs2 := by
  induction cs1 with
  | nil => exact (zeroAdd _).symm
  | cons c cs ih =>
    change thermal c + Sth (cs ++ cs2) = (thermal c + Sth cs) + Sth cs2
    rw [ih, addAssoc]

theorem tolHalfWidth_append (cs1 cs2 : List Component) :
    tolHalfWidth (cs1 ++ cs2) = tolHalfWidth cs1 + tolHalfWidth cs2 := by
  induction cs1 with
  | nil => exact (zeroAdd _).symm
  | cons c cs ih =>
    change c.halfTol + tolHalfWidth (cs ++ cs2) = (c.halfTol + tolHalfWidth cs) + tolHalfWidth cs2
    rw [ih, addAssoc]

theorem sth_eq_pos_sub_neg {cs : List Component} (hv : Valid cs) :
    Sth cs = posThermalSum cs - negThermalSum cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c.sign * c.len * c.alpha + Sth cs =
      (posThermalTerm c + posThermalSum cs) -
      (negThermalTerm c + negThermalSum cs)
    rw [ih hv.2]
    rcases hv.1.1 with h1 | h1
    · rw [h1, oneMul]
      unfold posThermalTerm negThermalTerm
      rw [h1]
      change c.len * c.alpha + (posThermalSum cs - negThermalSum cs) =
        (c.len * c.alpha + posThermalSum cs) - (0 + negThermalSum cs)
      rw [zeroAdd, subDef, subDef, addAssoc]
    · rw [h1]
      unfold posThermalTerm negThermalTerm
      rw [h1]
      change (-1) * c.len * c.alpha + (posThermalSum cs - negThermalSum cs) =
        (0 + posThermalSum cs) - (c.len * c.alpha + negThermalSum cs)
      rw [negMul, oneMul, negMul, zeroAdd, subDef, subDef, negAdd,
        addLeftComm (-(c.len * c.alpha)) (posThermalSum cs) (-negThermalSum cs)]

theorem clearance_minCorner (c0 dT : Int) {cs : List Component} (hv : Valid cs) :
    clearance c0 cs dT (minCornerDeltas cs) = c0 + Sth cs * dT - tolHalfWidth cs := by
  unfold clearance
  rw [devSum_minCorner hv, ← subDef]

theorem clearance_maxCorner (c0 dT : Int) {cs : List Component} (hv : Valid cs) :
    clearance c0 cs dT (maxCornerDeltas cs) = c0 + Sth cs * dT + tolHalfWidth cs := by
  unfold clearance
  rw [devSum_maxCorner hv]

end Athermal
