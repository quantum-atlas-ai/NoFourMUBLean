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

open Matrix NormalGram NormalBasis

theorem frozen_gram_of_entry_bound (a : Matrix K N ℝ)
    (h : ∀ i j, |lift reference i j-a i j| ≤ 1/256) :
    let v := a*frozen
    (vᵀ*v).PosDef ∧ (vᵀ*v).det ≠ 0 ∧ ((vᵀ*v)⁻¹*vᵀ)*v=1 := by
  have p := (gram_inverse left_ok a h).1
  have bax : Function.Injective a.mulVec := by
    intro x y xy
    apply p.mulVec_injective
    simpa only [← Matrix.mulVec_mulVec] using congrArg aᵀ.mulVec xy
  have ft : IsUnit frozen := frozen.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr frozen_det_ne_zero)
  have inj : Function.Injective (a*frozen).mulVec := by
    intro x y xy
    apply Matrix.mulVec_injective_iff_isUnit.mpr ft
    apply bax
    simpa only [Matrix.mulVec_mulVec] using xy
  have pos : ((a*frozen)ᵀ*(a*frozen)).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.conjTranspose_mul_self (a*frozen) inj
  have ud := ((a*frozen)ᵀ * (a*frozen)).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp pos.mulVec_injective)
  exact ⟨pos,isUnit_iff_ne_zero.mp ud, by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ud]⟩

theorem first_normal_gram (q : Matrix I6 I6 ℝ) (hq : ∀ i j, |q i j-(stored i j:ℝ)|≤1/16384) :
    let a := frozenJac q
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  frozen_gram_of_entry_bound _ (actual_entries stored angles reference short_ok angle_ok reference_ok q hq)

theorem first_stored_normal_gram :
    let a := frozenJac (lift stored)
    (aᵀ*a).PosDef ∧ (aᵀ*a).det ≠ 0 ∧ ((aᵀ*a)⁻¹*aᵀ)*a=1 :=
  first_normal_gram _ (fun i j => by simp [lift])

end QatlibOpenQuestions.MUB6.SeedAtlas.StoredJacobian.Seed0
