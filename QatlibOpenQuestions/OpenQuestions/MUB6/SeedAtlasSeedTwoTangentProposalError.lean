module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentNumerics
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentResidualGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentBoxProof

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4000
set_option maxHeartbeats 250000
set_option diagnostics true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0002 NormalBasis NormalGram StoredJacobian ExactCenterGram
open ExactCenterGram.Seed2 (physical_left physical_inverse_norm)
open ForcedCompletion.Seed2 (actualH all_entries centerBox)
open NormalGram.Seed0 (length canonicalLeft)
open SourceChartCoordinates (TangentNormal tangentColumn)
open PhysicalNormalMap (Parameters)
open MatchedPhaseError (flatten)

theorem true_tangent_proposal_error (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    magnitude (tangent (actualH h v)-proposalFrame) ≤ 242/10^6 := by
  have l := physical_left h v hh hv
  have o := physical_inverse_norm h v hh hv
  have b := all_entries h v hh hv
  generalize he : actualH h v = H at l o b ⊢
  exact tangent_error_from_box H l o b

#print axioms true_tangent_proposal_error
run_cmd do
  for ax in ← Lean.collectAxioms ``true_tangent_proposal_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
