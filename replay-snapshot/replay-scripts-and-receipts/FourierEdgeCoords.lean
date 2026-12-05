import NoFourMUBs.X.Frame
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! Continuous projection to the four original Fourier tangent coordinates. -/
namespace MUB6Joint.FourierEdgeCoords
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas

/-- Read one phase entry as a continuous real linear map. -/
private def entryL (a b : I6) : RMat6 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I6 => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I6 => I6 → ℝ) a)

/-- Pair a phase matrix against a column of the published tangent frame. -/
private noncomputable def pairL (k : Fin 4) : RMat6 →L[ℝ] ℝ :=
  ∑ a, ∑ b, X.V k a b • entryL a b

/-- Entries of the inverse Gram matrix of the published tangent frame. -/
private noncomputable def inverse (j k : Fin 4) : ℝ :=
  (![![2,1,0,0], ![1,2,0,0], ![0,0,2,1], ![0,0,1,2]] j k : ℝ) / 3

/-- The four frame coordinates, as a continuous linear map on physical phase matrices. -/
noncomputable def eta : RMat6 →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun k => ∑ j, inverse k j • pairL j

private theorem eta_apply (δ : RMat6) (k : Fin 4) :
    eta δ k = ∑ j, inverse k j * (∑ a, ∑ b, X.V j a b * δ a b) := by
  simp only [eta, pairL, ContinuousLinearMap.pi_apply, sum_apply,
    smul_apply, smul_eq_mul, entryL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- The linear map reads exactly the same coordinates as the original tangent decomposition. -/
theorem eta_eq_coords (δ : RMat6) : eta δ = X.coords δ := by
  funext k
  rw [eta_apply]
  fin_cases k <;> simp [inverse, X.coords, X.sum_fin4] <;> ring

private theorem gram_inv (i k : Fin 4) :
    (∑ j, inverse j i * X.gram j k) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [X.sum_fin4, inverse, X.gram]

private theorem eta_pair (δ : RMat6) (k : Fin 4) :
    (∑ a, ∑ b, X.V k a b * tang X.V (eta δ) a b) =
      ∑ a, ∑ b, X.V k a b * δ a b := by
  rw [X.inner_V_tang]
  let g (i : Fin 4) := ∑ a, ∑ b, X.V i a b * δ a b
  change (∑ j, eta δ j * X.gram j k) = g k
  simp only [eta_apply]
  change (∑ j, (∑ i, inverse j i * g i) * X.gram j k) = g k
  calc
    _ = ∑ i, (∑ j, inverse j i * X.gram j k) * g i := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp only [gram_inv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The coordinate map satisfies the edge certificate's horizontal and orthogonality field. -/
theorem eta_normal (δ : RMat6) (horizontal : IsHorizontal δ) :
    IsHorizontal (δ - tang X.V (eta δ)) ∧
      ∀ k, ∑ a, ∑ b, X.V k a b * (δ - tang X.V (eta δ)) a b = 0 := by
  refine ⟨X.isHorizontal_sub' horizontal (X.tang_horizontal _), fun k => ?_⟩
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, eta_pair, sub_self]

#print axioms eta_eq_coords
#print axioms eta_normal
run_cmd do
  for decl in #[``eta_eq_coords, ``eta_normal] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end MUB6Joint.FourierEdgeCoords
