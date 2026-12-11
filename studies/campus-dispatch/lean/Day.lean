import Dispatch

/-! The 24-hour example in day.json. Energy unit 1/4 MWh, slope unit 1/84.
The residual LP removes 3 cool and 12 warm ticks of mandatory load each hour.
Distinct hours allow competitors to split repeated demand levels differently. -/
namespace Dispatch.Day

inductive Campus where
  | cool | warm

inductive Hour where
  | h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07
  | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15
  | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23

open Campus Hour

-- (total IT ticks, cool IT ticks, price)
def hourly : Hour → Nat × Nat × Nat
  | h00 | h01 | h02 | h03 | h04 | h05 => (16, 4, 87)
  | h06 | h07 | h08 => (32, 20, 87)
  | h09 | h10 | h11 => (48, 32, 89)
  | h12 | h13 | h14 => (64, 32, 89)
  | h15 => (76, 38, 89)
  | h16 => (76, 36, 89)
  | h17 | h18 | h19 => (60, 32, 89)
  | h20 | h21 => (40, 28, 87)
  | h22 | h23 => (24, 12, 87)

def network : Network Campus Hour where
  sites := [cool, warm]
  slots := [h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11,
            h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  demand t := (hourly t).1 - 15
  budget _ := 10
  normal i _ := match i with | cool => 29 | warm => 24
  burst i _ := match i with | cool => 8 | warm => 4
  slope i _ := match i with | cool => 87 | warm => 89

def residual (i : Campus) (t : Hour) : Nat :=
  match i with
  | cool => (hourly t).2.1 - 3
  | warm => (hourly t).1 - (hourly t).2.1 - 12

def schedule : Plan Campus Hour where
  base i t := min (residual i t) (network.normal i t)
  heat i t := residual i t - network.normal i t

def rates : Rates Campus Hour where
  price t := (hourly t).2.2
  toll i := match i with | cool => 2 | warm => 0
  basePremium i t := (hourly t).2.2 - network.slope i t
  heatPremium _ _ := 0

/-- 86880 / 336 = 1810 / 7 variable electrical MWh with mandatory loads restored. -/
theorem reference :
    Feasible network 1 schedule ∧
    cost network schedule + 24 * (3 * 87 + 12 * 89) = 86880 ∧
    ∀ k y, Feasible network k y → k * 54984 ≤ cost network y := by
  have primal : Feasible network 1 schedule := by
    constructor
    · intro i t
      cases i <;> cases t <;> decide
    constructor
    · intro i
      cases i <;> decide
    · intro t
      cases t <;> rfl
  have dual : Dual network rates := by
    intro i t
    cases i <;> cases t <;> decide
  have h := optimal network rates schedule dual primal rfl
  exact ⟨h.1, rfl, h.2⟩

-- Raise hour 14 alone. Only hours 14–16 have a nonzero cut price.
def atPeakStart : Hour → Bool
  | h14 => true
  | h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11
  | h12 | h13 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 => false

def peak (mw : Nat) : Network Campus Hour :=
  { network with
    demand := fun t => if atPeakStart t then 4 * mw - 15 else network.demand t
    slope := fun _ _ => 0 }

def limitPlan : Plan Campus Hour where
  base i t := match i with
    | cool => schedule.base cool t
    | warm => if atPeakStart t then 24 else schedule.base warm t
  heat i t := match i with
    | cool => schedule.heat cool t
    | warm => if atPeakStart t then 4 else schedule.heat warm t

def cutPrice : Hour → Nat
  | h14 | h15 | h16 => 1
  | h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11
  | h12 | h13 | h17 | h18 | h19 | h20 | h21 | h22 | h23 => 0

def cut : Rates Campus Hour where
  price := cutPrice
  toll _ := 1
  basePremium _ := cutPrice
  heatPremium _ _ := 0

/-- The 18 MW hour fits. Three consecutive 19 MW hours cannot fit at any
resolution. The two stores together lack four quarter-MWh ticks. -/
theorem peakWindow :
    Feasible (peak 18) 1 limitPlan ∧
    income (peak 19) cut = debit (peak 19) cut + 4 ∧
    ∀ (k : Nat) x, ¬ Feasible (peak 19) k.succ x := by
  have dual : Dual (peak 19) cut := by
    intro i t
    cases i <;> cases t <;> decide
  have gap : debit (peak 19) cut < income (peak 19) cut :=
    by decide
  refine ⟨?_, rfl, infeasible (peak 19) cut (fun _ _ => rfl) dual gap⟩
  constructor
  · intro i t
    cases i <;> cases t <;> decide
  constructor
  · intro i
    cases i <;> decide
  · intro t
    cases t <;> rfl

#print axioms Dispatch.Day.reference
#print axioms Dispatch.Day.peakWindow
end Dispatch.Day
