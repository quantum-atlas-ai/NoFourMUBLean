module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentNumerics
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentStoredGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentProposalError

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003 NormalBasis NormalGram StoredJacobian ExactCenterGram
open ExactCenterGram.Seed3.TangentPhysicalBridge (physical_left physical_inverse_norm)
open ForcedCompletion.Seed3 (actualH all_entries centerBox)
open NormalGram.Seed0 (length canonicalLeft)
open SourceChartCoordinates (TangentNormal tangentColumn)
open PhysicalNormalMap (Parameters)
open MatchedPhaseError (flatten)

theorem true_tangent_error (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    magnitude (tangent (actualH h v)-sourceFrame) ≤ 1/4000 := by
  have bound := GenericTangentNumerics.triangle_error (tangent (actualH h v)) proposalFrame sourceFrame
    ((97/500000)) (1/2^28) (true_tangent_proposal_error h v hh hv) stored_gap
  exact bound.trans (by norm_num)



#print axioms true_tangent_proposal_error
#print axioms true_tangent_error
run_cmd do
  for decl in [``true_tangent_proposal_error, ``true_tangent_error] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed3
