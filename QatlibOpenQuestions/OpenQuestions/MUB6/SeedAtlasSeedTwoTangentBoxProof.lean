module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentNumerics
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentResidualGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentBudget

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
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0002 NormalBasis NormalGram StoredJacobian ExactCenterGram
open ExactCenterGram.Seed2 (physical_left physical_inverse_norm)
open ForcedCompletion.Seed2 (actualH all_entries centerBox)
open NormalGram.Seed0 (length canonicalLeft)
open SourceChartCoordinates (TangentNormal tangentColumn)
open PhysicalNormalMap (Parameters)
open MatchedPhaseError (flatten)

/-- The numerical center box is the only concrete input. The actual
chart specialization is kept out of the matrix proof. -/
theorem tangent_error_from_box (H : H6)
    (left : canonicalLeft (normalJac H)*normalJac H=1)
    (op : ∀ x, length (canonicalLeft (normalJac H)*ᵥx)≤(7/4:ℝ)*length x)
    (box : ∀ i j, (centerBox (1/2^18) i j).Mem (H i j)) :
    magnitude (tangent H-proposalFrame) ≤ 242/10^6 := by
  have defn : tangent H = GenericTangent.tangent H (lift SourceData.Seed2.frame)
    (canonicalLeft (normalJac H)) := rfl
  rw [defn]
  exact GenericTangent.use_proposal_error H (lift SourceData.Seed2.frame) normalCorrection
    (canonicalLeft (normalJac H)) proposalFrame proposal_binding left op (residual_gap H box)

#print axioms tangent_error_from_box
run_cmd do
  for ax in ← Lean.collectAxioms ``tangent_error_from_box do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
