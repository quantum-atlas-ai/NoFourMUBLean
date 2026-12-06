module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003TangentData
import Mathlib.Tactic.FinCases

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

private theorem changeU_binding (i : K) (k : Fin 6) (j : Param) :
    changeU i k j = (tDiff i k j:ℚ)/(iDen:ℚ) := by
  simp only [changeU,source_u_binding,tDiff,Int.cast_sub,sub_div]

private theorem mid_eq (i : K) (j : Param) :
    residualMid i j = ((∑ k, tWeight i k*tDiff i k j : ℤ):ℚ)/(tScale:ℚ) := by
  rw [residualMid,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [(source_raw_binding i k).1,changeU_binding,Int.cast_mul]
  simp only [tScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_mul_div_comm]

private theorem rad_eq (i : K) (j : Param) :
    residualRad i j = ((2^13*∑ k, tRadius i k*|tDiff i k j| : ℤ):ℚ)/(tScale:ℚ) := by
  rw [residualRad,Int.cast_mul,Int.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [(source_raw_binding i k).2,changeU_binding,abs_div,
    abs_of_nonneg (show (0:ℚ)≤ iDen by norm_num [iDen]),Int.cast_mul,Int.cast_abs]
  simp only [tScale,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have den : (iDen:ℚ) ≠ 0 := by norm_num [iDen]
  field_simp

private theorem residual_eq (i : K) (j : Param) :
    residualAbs i j = (tResNum i j:ℚ)/(tScale:ℚ) := by
  rw [residualAbs,mid_eq,rad_eq,abs_div,
    abs_of_nonneg (show (0:ℚ)≤ tScale by norm_num [tScale,iDen]),←add_div,tRes_check,
    Int.cast_add,Int.cast_abs]

theorem source_residual_bound : (∑ j : Param, ∑ i : K, (residualAbs i j)^2) ≤ ((137/1000000):ℚ)^2 := by
  simp only [residual_eq,div_pow,←Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℚ)<(tScale:ℚ)^2 by norm_num [tScale,iDen])).mpr
  have h : (∑ j, ∑ i, (tResNum i j:ℚ)^2)*(1000000:ℚ)^2 ≤ 137^2*(tScale:ℚ)^2 := by exact_mod_cast tRes_square
  norm_num at h ⊢
  linarith only [h]

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent.Seed3
