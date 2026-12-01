module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedGram
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalCoordinates
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas

example (q : GramContinuation.Phase) :
    GramContinuation.gram q = (6 : ℂ) • (1 : GramContinuation.CM) ↔
      ∀ i : Fin 30, GramContinuation.residual q i = 0 :=
  GramContinuation.gram_iff_thirty q

run_cmd do
  for n in [``GramContinuation.gram_iff_thirty,``GramContinuation.physical_gram_on_closed_ball,
      ``NormalBasis.existsUnique_normal_coordinates,``NormalBasis.germ_in_normal_tube,
      ``NormalBasis.matched_germ,``ProjectedGram.physical_zero] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
