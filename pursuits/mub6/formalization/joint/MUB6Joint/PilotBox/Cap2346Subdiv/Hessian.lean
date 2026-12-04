import MUB6Joint.PilotBox.Cap2346Subdiv.Origin
import MUB6Joint.PilotBox.PackedQuadratic2346

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.PilotBox.Cap2346Subdiv
open CapBoxRange CapBoxQuadratic Matrix
open QatlibOpenQuestions.MUB6.FourierSeedReuse (piLow piHigh)
open QatlibOpenQuestions.MUB6.SeedAtlas
open scoped BigOperators

open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Read the already verified physical Hessian in the target coordinates. -/
def orderedRat (i j k : Fin 4) : ℚ :=
  readRat (fun a b => (QuadraticPhysical2346.grid a b (MixedTensor.order 4 4 (j,k)) : ℚ) /
    (QuadraticPhysical2346.den : ℚ)) i

/-- Exact coefficients on the original parameter sphere after merging ordered cross terms. -/
def secondRat (i : Fin 4) (j : Fin 10) : ℚ :=
  let (a,b) := monomial j
  Group00.seed2346.radius^2 *
    (if a = b then orderedRat i a a / 2 else (orderedRat i a b + orderedRat i b a) / 2)

/-- All dyadic Hessian coefficient boxes contain the physical Hessian readout. -/
theorem second_fits : ∀ i j, fitsRat (capFit.quadratic i j) (secondRat i j) := by
  intro i j
  simp only [secondRat, orderedRat, PackedQuadratic2346.grid_eq]
  fin_cases i <;> fin_cases j <;> decide +kernel

end MUB6Joint.PilotBox.Cap2346Subdiv
