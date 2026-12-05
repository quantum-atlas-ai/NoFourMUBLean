module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhaseData
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Fin

/-! A shared integer column test for phase bins on the order-576 grid.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.StageCCyclicColumn

/-- Nearest order-576 tick to a rational center coordinate. -/
def snap (p : ℚ) : ℤ := round (576*p)

/-- Look up one phase, reduced modulo one turn even for negative exponents. -/
def entry (k : ℤ) : ℤ × ℤ := TaoPhaseGrid.integerTable (k % 576).toNat

/-- Unnormalized integer real and imaginary parts of a candidate column sum. -/
def code (k : Fin 6 → ℤ) : ℤ × ℤ :=
  (∑ j, (entry (k j)).1, ∑ j, (entry (k j)).2)

/-- Outer radii for the modulus of an integer phase sum, in units of 10⁻⁸. -/
structure Band where
  low : ℤ
  high : ℤ

/-- Strict rejection, tested with integers and no square roots. -/
def Band.miss (b : Band) (z : ℤ × ℤ) : Bool :=
  let energy := z.1*z.1 + z.2*z.2
  decide (energy < b.low*b.low ∨ b.high*b.high < energy)

/-- Source midpoint ticks at the 12-way subdivision. Index zero is the fixed phase. -/
def coarseTicks (b : Fin 5 → Fin 12) : Fin 6 → ℤ :=
  Fin.cases 0 fun j => 24*(2*(b j : ℤ)+1)

/-- Rational upper bound on raw phase-sum variation inside the box. -/
def tolerance (a r : ℚ) : ℚ := (44/7) * (5*a + (49/20)*r) + 33/1000

/-- Check the two integer thresholds against the physical bin and column radii. -/
def Band.valid (b : Band) (a r : ℚ) : Bool := decide (
  0 ≤ a ∧ 0 ≤ r ∧ 0 ≤ b.low ∧
  (b.low : ℚ) / 10^8 ≤ 2449/1000 - tolerance a r ∧
  49/20 + tolerance a r ≤ (b.high : ℚ) / 10^8)

/-- First-seed coarse thresholds, rounded outwards after the center-quantization allowance. -/
def seed0Coarse : Band := ⟨94579932, 395320068⟩

end QatlibOpenQuestions.MUB6.StageCCyclicColumn
