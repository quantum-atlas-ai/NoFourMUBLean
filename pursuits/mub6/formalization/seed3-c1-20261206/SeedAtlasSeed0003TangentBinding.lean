module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentGap
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentResidual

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

theorem source_tangent_binding : ∀ p j,
    u0 p j=(∑ k, vcoeff p k*SourceData.Seed3.frame k j)+(∑ k, xcoeff p k*z0 k j) := by
  intro p j
  rw [source_u_binding,source_integer_binding,Int.cast_add,add_div]
  congr 1
  · rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [source_frame_binding,vcoeff,Int.cast_mul,Int.cast_mul]
    have d : (iDen:ℚ)=36*(mDen:ℚ)*(vFactor:ℚ) := by exact_mod_cast source_vden
    rw [d]
    have h : (mDen:ℚ) ≠ 0 := by norm_num [mDen]
    have v : (vFactor:ℚ) ≠ 0 := by norm_num [vFactor]
    field_simp
  · rw [Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [xcoeff,z0,Int.cast_mul]
    have d : (iDen:ℚ)=(xscale:ℚ)*2^32 := by exact_mod_cast source_xden
    rw [d,div_mul_div_comm]

noncomputable def proposalFrame : Matrix Cell Param ℝ := fun i j => (u0 i j:ℝ)
noncomputable def sourceFrame : Matrix Cell Param ℝ := fun i j => (storedU i j:ℝ)
noncomputable def normalCorrection : Matrix NormalBasis.I Param ℝ := fun i j => (z0 i j:ℝ)

theorem proposal_binding : proposalFrame = GenericTangent.proposal (lift SourceData.Seed3.frame) normalCorrection := by
  ext p j
  have r := congrArg (fun z : ℚ => (z:ℝ)) (source_tangent_binding p j)
  change (u0 p j:ℝ) = _
  simp only [GenericTangent.proposal,Matrix.add_apply,Matrix.mul_apply,seedFrame,coordinate_int,frame_int]
  simpa [vcoeff,xcoeff,normalCorrection,lift,Matrix.map_apply] using r

noncomputable def tangent (h : H6) : Matrix Cell Param ℝ :=
  GenericTangent.tangent h (lift SourceData.Seed3.frame) (canonicalLeft (normalJac h))


#print axioms source_tangent_binding
#print axioms proposal_binding
run_cmd do
  for decl in [``source_tangent_binding, ``proposal_binding] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed3
