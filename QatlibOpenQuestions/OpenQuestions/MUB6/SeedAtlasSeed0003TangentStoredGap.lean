module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentBinding
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentNumerics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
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

theorem stored_gap : magnitude (proposalFrame-sourceFrame)≤1/2^28 := by
  change magnitude (lift (fun i j => u0 i j)-lift (fun i j => storedU i j)) ≤ (1/2^28:ℝ)
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
    GenericTangentNumerics.gap_of_rational (fun i j => u0 i j) (fun i j => storedU i j)
    (1/2^28) (by norm_num) source_tangent_gap


#print axioms stored_gap
run_cmd do
  for ax in ← Lean.collectAxioms ``stored_gap do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed3
