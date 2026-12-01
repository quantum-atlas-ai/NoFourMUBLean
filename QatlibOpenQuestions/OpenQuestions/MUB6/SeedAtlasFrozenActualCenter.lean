module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedProjection

/-!
# The direct predictor freezes exactly the certified first center's physical Gram weights
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
open QatlibOpenQuestions.MUB6.SeedSide
open GramContinuation ProjectedGram StoredJacobian

/-- The direct predictor's weight and the coefficient in the numerical derivative
certificates refer to exactly the same two physical matrix entries. -/
theorem actual_frozen_weights (q : GramContinuation.Phase) (h v : Space) (base : actualH h v = phaseMatrix6 q)
    (p : Fin 15) (k : Fin 6) :
    centerWeights (NormalBasis.horizontal q) p k =
      actualH h v (StoredJacobian.rows p).1 k * star (actualH h v (StoredJacobian.rows p).2 k) :=
  PublishedProjection.frozen_weights q (actualH h v) base (actual_first_column h v) p k

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
