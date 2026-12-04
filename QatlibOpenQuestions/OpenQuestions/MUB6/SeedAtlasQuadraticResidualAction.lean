module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualNorm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianTensorTransport
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The certified tensor residual on every real four-parameter line
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
open HessianTensorTransport PhysicalNormalMap
abbrev ResidualMatrix := Matrix (Fin 30) (Fin 16) ℝ

theorem source_parameter_order : ∀ j : Fin 16, (leftParam j,rightParam j)=order.symm j := by decide +kernel

noncomputable def applyDyad (v : ResidualMatrix) (p : Parameters) : EuclideanSpace ℝ (Fin 30) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 30 => ℝ)).symm (v *ᵥ (fun j => dyad p j))

/-- The same 480 component intervals control the vector residual for every four-dimensional
direction, with the square of its Euclidean norm. -/
theorem physical_line_bound (v : ResidualMatrix) (entry : ∀ i j, |v i j| ≤ (absNum i j:ℝ)/(scale:ℝ))
    (p : Parameters) : ‖applyDyad v p‖ ≤ (201/10^6:ℝ)*‖p‖^2 := by
  have mag := residual_norm v entry
  have pos : 0 ≤ ∑ i, ∑ j, (v i j)^2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have m := pow_le_pow_left₀ (Real.sqrt_nonneg _) mag 2
  rw [Real.sq_sqrt pos] at m
  let x := fun j => dyad p j
  have xn : (∑ j, (x j)^2) = (‖p‖^2)^2 := by
    rw [← dyad_norm p]
    exact (EuclideanSpace.real_norm_sq_eq (dyad p)).symm
  have x0 : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow]
  change (∑ i, (∑ j, v i j*x j)^2) ≤ _
  calc
    _ ≤ ∑ i, (∑ j, (v i j)^2)*(∑ j, (x j)^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i) x)
    _ = (∑ i, ∑ j, (v i j)^2)*(∑ j, (x j)^2) := (Finset.sum_mul ..).symm
    _ ≤ (201/10^6:ℝ)^2*(∑ j, (x j)^2) := mul_le_mul_of_nonneg_right m x0
    _ = _ := by rw [xn]

#print axioms physical_line_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``physical_line_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
