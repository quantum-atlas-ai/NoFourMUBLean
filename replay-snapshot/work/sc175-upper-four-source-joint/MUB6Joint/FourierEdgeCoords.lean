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

/-- The four frame coordinates, as a continuous linear map on physical phase matrices. -/
noncomputable def eta : RMat6 →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    (1/3 : ℝ) • (2 • pairL 0 + pairL 1),
    (1/3 : ℝ) • (pairL 0 + 2 • pairL 1),
    (1/3 : ℝ) • (2 • pairL 2 + pairL 3),
    (1/3 : ℝ) • (pairL 2 + 2 • pairL 3)]

private theorem pair_apply (δ : RMat6) (k : Fin 4) :
    pairL k δ = ∑ a, ∑ b, X.V k a b * δ a b := by
  simp only [pairL, sum_apply, smul_apply, smul_eq_mul, entryL,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- The linear map reads exactly the same coordinates as the original tangent decomposition. -/
theorem eta_eq_coords (δ : RMat6) : eta δ = X.coords δ := by
  funext k
  fin_cases k <;>
    simp [eta, X.coords, pair_apply, div_eq_inv_mul, two_nsmul, two_mul]

private theorem gram_reconstruct (g : Fin 4 → ℝ) (k : Fin 4) :
    (∑ j, (![ (2 * g 0 + g 1) / 3, (g 0 + 2 * g 1) / 3,
      (2 * g 2 + g 3) / 3, (g 2 + 2 * g 3) / 3] : Fin 4 → ℝ) j * X.gram j k) = g k := by
  rw [X.sum_fin4]
  fin_cases k <;> simp [X.gram] <;> ring

private theorem eta_pair (δ : RMat6) (k : Fin 4) :
    (∑ a, ∑ b, X.V k a b * tang X.V (eta δ) a b) =
      ∑ a, ∑ b, X.V k a b * δ a b := by
  rw [X.inner_V_tang, eta_eq_coords]
  exact gram_reconstruct (fun j => ∑ a, ∑ b, X.V j a b * δ a b) k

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
