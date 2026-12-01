module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianGeometry
import Mathlib.Tactic.NormNum

/-!
# Actual nonsingularity of the first normal Gram throughout a certified phase neighborhood
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed0

open NormalGram NormalBasis

theorem first_normal_gram (q : Matrix I6 I6 ℝ) (hq : ∀ i j, |q i j-(stored i j:ℝ)|≤1/16384) :
    let a := frozenJac q
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 := by
  let h := actual_entries stored angles reference short_ok angle_ok reference_ok q hq
  have p := (gram_inverse left_ok (actualJac q) h).1
  have bax : Function.Injective (actualJac q).mulVec := by
    intro x y xy
    apply p.mulVec_injective
    simpa only [← Matrix.mulVec_mulVec] using congrArg (actualJac q)ᵀ.mulVec xy
  have ft : IsUnit frozen := frozen.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr frozen_det_ne_zero)
  have inj : Function.Injective (frozenJac q).mulVec := by
    intro x y xy
    apply Matrix.mulVec_injective_iff_isUnit.mpr ft
    apply bax
    simpa only [frozenJac,Matrix.mulVec_mulVec] using xy
  have pos : ((frozenJac q)ᵀ*frozenJac q).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self (frozenJac q) inj
  have ud := ((frozenJac q)ᵀ * frozenJac q).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp pos.mulVec_injective)
  exact ⟨pos,isUnit_iff_ne_zero.mp ud, by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ud]⟩

theorem first_stored_normal_gram :
    let a := frozenJac (lift stored)
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  first_normal_gram _ (fun i j => by simp [lift])

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed0
