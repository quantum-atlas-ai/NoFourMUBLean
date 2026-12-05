import MUB6Joint.PilotBox.Cap2346Subdiv.Origin
import MUB6Joint.PilotBox.TangentControl2346
import MUB6Joint.PilotBox.MixedChannelCheck2346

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
open TangentArithmetic

/-- The exact tangent coefficients at the original source radius. -/
def linearRat (i j : Fin 4) : ℚ :=
  Group00.seed2346.radius * readRat (fun s k =>
    (corrected Group00.seed2346.frame Group00FrameData.frame2346 s k j : ℚ) /
      (correctedScale Group00.seed2346.frame : ℚ)) i

/-- Reading from the already checked packed tangent gives the same rational coefficient. -/
theorem linear_packed (i j : Fin 4) :
    linearRat i j = Group00.seed2346.radius * readRat (fun s k =>
      (MixedChannelCheck2346.packed s k j : ℚ) /
        (correctedScale Group00.seed2346.frame : ℚ)) i := by
  change Group00.seed2346.radius * readRat (fun s k =>
    (MixedChannelCheck2346.tangentGrid s k j : ℚ) / (correctedScale Group00.seed2346.frame : ℚ)) i = _
  rw [MixedChannelCheck2346.grid_eq]

/-- All dyadic tangent coefficient boxes contain the released corrected tangent. -/
theorem linear_fits : ∀ i j, fitsRat (capFit.linear i j) (linearRat i j) := by
  intro i j
  rw [linear_packed]
  fin_cases i <;> fin_cases j <;> decide +kernel

end MUB6Joint.PilotBox.Cap2346Subdiv
