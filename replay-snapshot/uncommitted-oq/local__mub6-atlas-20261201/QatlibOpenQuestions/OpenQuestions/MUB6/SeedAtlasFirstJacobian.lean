module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameNorm

/-!
# The actual rectangular Jacobian applied to the common normal frame
oq_supports: mub6
-/

@[expose] public section

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent

open NormalBasis NormalGram StoredJacobian ExactCenterGram

noncomputable def jac (h : H6) : Matrix K Cell ℝ := fun i p =>
  (if p.1=(rows (rowIndex i)).1 then weighted h i p.2 else 0) -
    (if p.1=(rows (rowIndex i)).2 then weighted h i p.2 else 0)

theorem jac_mul {n : Type*} (h : H6) (m : Matrix Cell n ℝ) (i : K) (j : n) :
    (jac h*m) i j = ∑ k, weighted h i k*(m ((rows (rowIndex i)).1,k) j-m ((rows (rowIndex i)).2,k) j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [jac,sub_mul,Finset.sum_sub_distrib,ite_mul,mul_sub]

theorem jac_frame (h : H6) : jac h*frame = normalJac h := by
  ext i j
  rw [jac_mul]
  change (∑ k, weighted h i k*(normalColumn j (rows (rowIndex i)).1 k-normalColumn j (rows (rowIndex i)).2 k))=_
  simp only [normalJac,bareJac,Matrix.of_apply,Matrix.mul_apply,frozen_row_difference,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [←Finset.sum_mul,sum_variation_general]

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
