module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRowPairs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The source's complex row coordinates and the Euclidean normal space
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedPredictor
open StoredJacobian

abbrev Coefficients := P→Fin 6→ℂ
abbrev Directions := P→Fin 6→ℝ
abbrev Normal := EuclideanSpace ℝ (Fin 21)

end QatlibOpenQuestions.MUB6.SeedAtlas.ProjectedPredictor
