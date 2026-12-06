module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoTangentBinding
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
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0002 NormalBasis NormalGram StoredJacobian ExactCenterGram
open ExactCenterGram.Seed2 (physical_left physical_inverse_norm)
open ForcedCompletion.Seed2 (actualH all_entries centerBox)
open NormalGram.Seed0 (length canonicalLeft)
open SourceChartCoordinates (TangentNormal tangentColumn)
open PhysicalNormalMap (Parameters)
open MatchedPhaseError (flatten)

theorem residual_gap (h : H6) (hv : ∀ i j, (centerBox (1/2^18) i j).Mem (h i j)) :
    magnitude (jac h*proposalFrame)≤69/500000 := by
  have coeff (i : K) (k : Fin 6) : |weighted h i k-((ExactCenterGram.Seed2.rawBox i k).m:ℝ)|≤
      ((ExactCenterGram.Seed2.rawBox i k).r:ℝ) :=
    component_mem _ (Orientation.CBox.mul_mem (hv _ k) (Orientation.CBox.conj_mem (hv _ k)))
  have delta (i : K) (k : Fin 6) (j : Param) :
      proposalFrame ((rows (rowIndex i)).1,k) j-proposalFrame ((rows (rowIndex i)).2,k) j =
      (changeU i k j:ℝ) := by simp only [proposalFrame,changeU,Rat.cast_sub]
  have entry (i : K) (j : Param) : |(jac h*proposalFrame) i j| ≤ (residualAbs i j:ℝ) := by
    unfold residualAbs residualMid residualRad
    exact GenericTangentNumerics.residual_entry h proposalFrame ExactCenterGram.Seed2.rawBox changeU coeff delta i j
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    GenericTangentNumerics.magnitude_from_entries (jac h*proposalFrame) residualAbs
    (69/500000) (by norm_num) entry source_residual_bound


#print axioms residual_gap
run_cmd do
  for ax in ← Lean.collectAxioms ``residual_gap do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed2
