import QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Part00
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target (predictor)

/-- Euclidean coordinates of the original normalized target ball. -/
abbrev Output := EuclideanSpace ℝ (Fin 4)

/-- The original affine prediction in the target's Euclidean coordinates. -/
noncomputable def affine (r : ℝ) (w : Fin 4 → ℝ) : Output :=
  let point : Fin 5 → ℝ := Fin.snoc (α := fun _ => ℝ) (fun k : Fin 4 => w k / r) 1
  WithLp.toLp 2 fun j => ∑ i, (predictor j i : ℝ) * point i

end MUB6Joint.PilotBox.Cap2346AffineResidual
