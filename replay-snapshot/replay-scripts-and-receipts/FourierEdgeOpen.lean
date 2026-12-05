import NoFourMUBs.SeedAtlas.Edge
import NoFourMUBs.SeedAtlas.Method.NormalTube
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! The normal graph margin controls openness of the tangent coordinates of a verified edge chart. -/
namespace MUB6Joint.FourierEdgeOpen
open Function Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Method (outNorm_jac_sub_le)

/-- The original normal gap persists on the whole graph ball, so its Jacobian
has trivial kernel on the horizontal normal complement. -/
theorem normal_kernel {P d ν : RMat6} {V : Fin 4 → RMat6} {σ R : ℝ}
    (gap : ∀ v, IsHorizontal v → (∀ k, ∑ a, ∑ b, V k a b * v a b = 0) →
      σ * frob v ≤ outNorm (Jac P v))
    (margin : 2 * Real.sqrt 3 * R < σ) (radius : frob d ≤ R)
    (horizontal : IsHorizontal ν) (normal : ∀ k, ∑ a, ∑ b, V k a b * ν a b = 0)
    (vanishes : Jac (P + d) ν = 0) : ν = 0 := by
  have slope := gap ν horizontal normal
  have near : outNorm (Jac P ν) ≤ 2 * Real.sqrt 3 * frob d * frob ν := by
    simpa only [vanishes, zero_sub, outNorm_neg] using outNorm_jac_sub_le P d ν
  have factor : 2 * Real.sqrt 3 * frob d < σ :=
    (mul_le_mul_of_nonneg_left radius (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans_lt margin
  by_contra different
  have positive : 0 < frob ν :=
    lt_of_le_of_ne (frob_nonneg _) fun eq => different (frob_eq_zero eq.symm)
  exact (not_lt_of_ge (slope.trans near)) (mul_lt_mul_of_pos_right factor positive)

/-- Composing the derivative of a horizontal Hadamard chart with its tangent
projection is injective when the physical derivative is injective and the graph gap holds. -/
theorem tangent_inj {P d : RMat6} {V : Fin 4 → RMat6} {σ R : ℝ}
    (η : RMat6 →L[ℝ] (Fin 4 → ℝ)) (A : (Fin 4 → ℝ) →L[ℝ] RMat6)
    (projects : ∀ ν, IsHorizontal ν → ∀ k, ∑ a, ∑ b, V k a b * (ν - tang V (η ν)) a b = 0)
    (gap : ∀ v, IsHorizontal v → (∀ k, ∑ a, ∑ b, V k a b * v a b = 0) →
      σ * frob v ≤ outNorm (Jac P v))
    (margin : 2 * Real.sqrt 3 * R < σ) (radius : frob d ≤ R)
    (horizontal : ∀ u, IsHorizontal (A u)) (jac : ∀ u, Jac (P + d) (A u) = 0)
    (injective : Injective A) : Injective (η.comp A) := by
  intro u w equal
  have h0 : η (A (u-w)) = 0 := by
    calc
      _ = η (A u) - η (A w) := by rw [map_sub, map_sub]
      _ = 0 := sub_eq_zero.mpr equal
  have orthogonal : ∀ k, ∑ a, ∑ b, V k a b * A (u-w) a b = 0 := by
    intro k
    simpa [h0, tang] using projects (A (u-w)) (horizontal _) k
  have z : A (u-w) = 0 := normal_kernel gap margin radius (horizontal _) orthogonal (jac _)
  exact sub_eq_zero.mp (injective (z.trans A.map_zero.symm))

/-- The original graph margin turns physical strict derivatives into the edge chart's
open-image field once the tangent directions satisfy the Hadamard linearization. -/
theorem hopen {P : RMat6} {V : Fin 4 → RMat6} {σ R r : ℝ}
    (η : RMat6 →L[ℝ] (Fin 4 → ℝ)) (δ : (Fin 4 → ℝ) → RMat6)
    (projects : ∀ ν, IsHorizontal ν → ∀ k, ∑ a, ∑ b, V k a b * (ν - tang V (η ν)) a b = 0)
    (gap : ∀ v, IsHorizontal v → (∀ k, ∑ a, ∑ b, V k a b * v a b = 0) →
      σ * frob v ≤ outNorm (Jac P v))
    (margin : 2 * Real.sqrt 3 * R < σ)
    (radius : ∀ w, wnorm w < r → frob (δ w) ≤ R)
    (differentiates : ∀ w, wnorm w < r →
      ∃ A : (Fin 4 → ℝ) →L[ℝ] RMat6, HasStrictFDerivAt δ A w ∧
        Injective A ∧ (∀ u, IsHorizontal (A u)) ∧ (∀ u, Jac (P + δ w) (A u) = 0)) :
    ∀ w, wnorm w < r → (fun x => η (δ x)) '' {x | wnorm x < r} ∈ 𝓝 (η (δ w)) := by
  apply hopen_of_strictDeriv
  intro w hw
  obtain ⟨A, hA, injective, horizontal, jac⟩ := differentiates w hw
  let D := η.comp A
  have hin : Injective D := tangent_inj η A projects gap margin (radius w hw) horizontal jac injective
  have hlin : Injective D.toLinearMap := hin
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩).toContinuousLinearEquiv
  have coe_eq : (E : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = D :=
    ContinuousLinearMap.ext fun _ => rfl
  refine ⟨E, ?_⟩
  rw [coe_eq]
  exact η.hasStrictFDerivAt.comp w hA

#print axioms normal_kernel
#print axioms hopen
run_cmd do
  for decl in #[``normal_kernel, ``hopen] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.FourierEdgeOpen
