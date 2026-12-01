module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceChartCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# From the released 21 by 16 coordinate matrix to a quadratic 36-entry phase displacement
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HessianTensorTransport
open MatchedChart ProjectedPredictor PhysicalNormalMap GramContinuation SourceChartCoordinates
open MatchedPhaseError (flatten quadratic)
open NormalBasis (normalCombination normalColumn frameBound)

abbrev Coeffs := Matrix (Fin 21) (Fin 16) ℝ
abbrev Flat := EuclideanSpace ℝ (Fin 16)

def order : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
theorem source_order (i j : Fin 4) : (order (i,j)).val = j.val + 4*i.val := rfl

noncomputable def dyad (p : Parameters) : Flat :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 16 => ℝ)).symm
    (fun ij => p (order.symm ij).1*p (order.symm ij).2)

private theorem dyad_order (p : Parameters) (i j : Fin 4) : dyad p (order (i,j)) = p i*p j := by
  change p (order.symm (order (i,j))).1*p (order.symm (order (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem dyad_norm (p : Parameters) : ‖dyad p‖ = ‖p‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq p]
  rw [← order.sum_comp (fun ij => (dyad p ij)^2),Fintype.sum_prod_type]
  simp only [dyad_order,mul_pow]
  change (∑ i, ∑ j, (p i)^2*(p j)^2) = _
  simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

def coefficients (a : Coeffs) : QuadraticNormal := fun k i j => a k (order (i,j))

noncomputable def combine : (Fin 21 → ℝ) →ₗ[ℝ] Phase where
  toFun := normalCombination
  map_add' := by intro a b; simp only [normalCombination,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' := by intro t a; simp only [normalCombination,Pi.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

theorem action (a : Coeffs) (p : Parameters) :
    quadratic (quadraticColumn (coefficients a)) p =
      normalCombination (a *ᵥ (fun ij => dyad p ij)) := by
  have mat : a *ᵥ (fun ij => dyad p ij) =
      ∑ i : Fin 4, ∑ j : Fin 4, (p i*p j) • (fun k => coefficients a k i j) := by
    funext k
    change (∑ ij, a k ij * dyad p ij) = _
    rw [← order.sum_comp (fun ij => a k ij * dyad p ij),Fintype.sum_prod_type]
    simp only [dyad_order,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coefficients]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  change (∑ i, ∑ j, (p i*p j) • combine (fun k => coefficients a k i j)) = combine _
  rw [mat,map_sum]
  simp only [map_sum,map_smul]

/-- Any independent spectral certificate for the 21 by 16 released matrix
can now be applied to real predictor directions, in the frozen Frobenius metric. -/
theorem norm_of_spectral (a : Coeffs) (limit : ℝ)
    (spec : ∀ x : Fin 16 → ℝ, Real.sqrt (∑ k, ((a *ᵥ x) k)^2) ≤ limit*Real.sqrt (∑ i, (x i)^2))
    (p : Parameters) :
    ‖flatten (quadratic (quadraticColumn (coefficients a)) p)‖ ≤ (frameBound:ℝ)*limit*‖p‖^2 := by
  let v := a *ᵥ (fun ij => dyad p ij)
  let z : Normal := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm v
  have nz : ‖z‖ = Real.sqrt (∑ k, (v k)^2) := by
    change ‖z‖ = Real.sqrt (∑ k,(z k)^2)
    rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  have nd : Real.sqrt (∑ ij, (dyad p ij)^2) = ‖p‖^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _),dyad_norm]
  have bound := spec (fun ij => dyad p ij)
  rw [nd] at bound
  have positive : 0 ≤ (frameBound:ℝ) := by norm_num [frameBound]
  rw [action]
  calc
    _ ≤ (frameBound:ℝ)*‖z‖ := MatchedPhaseError.normal_bound z
    _ ≤ (frameBound:ℝ)*(limit*‖p‖^2) := mul_le_mul_of_nonneg_left (nz.trans_le bound) positive
    _ = _ := (mul_assoc _ _ _).symm

#print axioms norm_of_spectral
run_cmd do
  for n in [``source_order,``dyad_norm,``action,``norm_of_spectral] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HessianTensorTransport
