module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceEnclosure
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstHessianPhase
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
      ``NormalBasis.matched_germ,``ProjectedGram.physical_zero,
      ``MatchedChart.calibrated_physical_chart,
      ``ContinuousPhaseLift.physical_phase_germ,``JoinedSeedGerm.whole_ball_from_seed_blocks,
      ``MatchedPhaseError.phase_error,
      ``SourceChartCoordinates.seed_chart,``SourceEnclosure.calibrated_enclosure_anchored,
      ``SourceEnclosure.calibrated_enclosure,``SourceEnclosure.published_enclosure_anchored,
      ``FirstHessian.physical_proposal_bound,``FirstHessian.true_quadratic_on_ball] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
