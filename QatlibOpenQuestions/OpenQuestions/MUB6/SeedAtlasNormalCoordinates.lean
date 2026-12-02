module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Exact normal coordinates of a seed-preserving horizontal phase difference

The normal frame is the published 21-column matrix, including its dyadic
change of basis. The inverse is applied only to its 21 free dephased entries.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
open Matrix

noncomputable def normalCombination (z : I → ℝ) : Phase := ∑ j, z j • normalColumn j
noncomputable def freeData (A : Phase) : I → ℝ := fun i => dephase A (freeCell i).1 (freeCell i).2
noncomputable def normalCoordinates (A : Phase) : I → ℝ := frozen⁻¹ *ᵥ freeData A

/-- Horizontal projection removes an arbitrary row phase and an arbitrary column phase. -/
theorem horizontal_rephase (A : Phase) (r c : Fin 6 → ℝ) :
    horizontal (fun i j => A i j + r i + c j) = horizontal A := by
  ext i j
  simp [horizontal,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem horizontal_eq_of_dephase_eq {A B : Phase} (h : dephase A = dephase B) :
    horizontal A = horizontal B := by
  let r := fun i => A i 0 - B i 0 - A 0 0 + B 0 0
  let c := fun j => A 0 j - B 0 j
  have same : A = fun i j => B i j + r i + c j := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i
    · dsimp [r,c]
      ring
    · refine Fin.cases ?_ (fun b => ?_) j
      · dsimp [r,c]
        ring
      · have e := congrFun (congrFun h a) b
        dsimp [dephase,r,c] at e ⊢
        linarith only [e]
  calc
    horizontal A = horizontal (fun i j => B i j + r i + c j) := congrArg horizontal same
    _ = horizontal B := horizontal_rephase B r c

theorem horizontal_idempotent (A : Phase) : horizontal (horizontal A) = horizontal A :=
  horizontal_eq_of_dephase_eq (dephase_horizontal A)

noncomputable def horizontalLinear : Phase →ₗ[ℝ] Phase where
  toFun := horizontal
  map_add' := by
    intro A B
    ext i j
    simp only [horizontal, Matrix.add_apply, Finset.sum_add_distrib,add_div]
    ring
  map_smul' := by
    intro t A
    ext i j
    simp only [horizontal, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

private theorem coordinate_fixed (p : C) : horizontalLinear (coordinate p) = coordinate p :=
  horizontal_idempotent _

private theorem column_fixed (k : I) : horizontalLinear (normalColumn k) = normalColumn k := by
  have form : normalColumn k = ∑ a, (frozen a k) • coordinate (freeCell a) := by
    ext i j
    simp [normalColumn, Matrix.sum_apply, Matrix.smul_apply, mul_comm]
  rw [form,map_sum]
  simp only [map_smul,coordinate_fixed]

theorem normalCombination_fixed (z : I → ℝ) : horizontal (normalCombination z) = normalCombination z := by
  change horizontalLinear (∑ j, z j • normalColumn j) = _
  rw [map_sum]
  simp only [map_smul,column_fixed,normalCombination]

theorem dephase_combination (z : I → ℝ) (i j : Fin 5) :
    dephase (normalCombination z) i j = ∑ k, z k * dephase (normalColumn k) i j := by
  simp only [dephase,normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem freeData_combination (z : I → ℝ) : freeData (normalCombination z) = frozen *ᵥ z := by
  funext i
  simp only [freeData,dephase_combination,normal_free,mulVec,dotProduct]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem seed_combination (z : I → ℝ) (i : Fin 4) :
    dephase (normalCombination z) (seedCell i).1 (seedCell i).2 = 0 := by
  simp [dephase_combination,normal_seed_zero]

theorem coordinates_combination (z : I → ℝ) : normalCoordinates (normalCombination z) = z := by
  rw [normalCoordinates,freeData_combination,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr frozen_det_ne_zero),Matrix.one_mulVec]

/-- The normal-coordinate reconstruction is explicit on the entire horizontal
seed-preserving subspace, so it applies to local differences as well. -/
theorem reconstruct {A : Phase} (centered : horizontal A = A)
    (seed : ∀ i, dephase A (seedCell i).1 (seedCell i).2 = 0) : normalCombination (normalCoordinates A) = A := by
  have free : freeData (normalCombination (normalCoordinates A)) = freeData A := by
    rw [freeData_combination, normalCoordinates, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr frozen_det_ne_zero), Matrix.one_mulVec]
  have all : dephase (normalCombination (normalCoordinates A)) = dephase A := by
    ext i j
    rcases coordinates_exhaust (i,j) with ⟨k,h⟩ | ⟨k,h⟩
    · have sv := (seed_combination (normalCoordinates A) k).trans (seed k).symm
      simpa only [h] using sv
    · have fv := congrFun free k
      simpa only [freeData,h] using fv
  have eqn := horizontal_eq_of_dephase_eq all
  rwa [normalCombination_fixed,centered] at eqn

theorem existsUnique_normal_coordinates {A : Phase} (centered : horizontal A = A)
    (seed : ∀ i, dephase A (seedCell i).1 (seedCell i).2 = 0) :
    ∃! z : I → ℝ, normalCombination z = A := by
  refine ⟨normalCoordinates A,reconstruct centered seed,?_⟩
  intro z hz
  rw [← hz,coordinates_combination]

/-- These are the Euclidean normal parameters used by the contraction on the 21-dimensional ball. -/
noncomputable def normalParameters (A : Phase) : EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm (normalCoordinates A)

theorem normalParameters_zero : normalParameters 0 = 0 := by
  have v : freeData (0:Phase) = 0 := by funext i; simp [freeData,dephase]
  simp only [normalParameters,normalCoordinates,v, Matrix.mulVec_zero,map_zero]

theorem continuous_normalParameters : Continuous normalParameters := by
  have c : Continuous normalCoordinates := by
    unfold normalCoordinates freeData Matrix.mulVec dotProduct dephase
    fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.continuous.comp c

/-- Any continuous matched-phase germ through the predictor has canonical normal
coordinates in the open Euclidean uniqueness tube near the center. -/
theorem germ_in_normal_tube {D : Type*} [TopologicalSpace D] (a : D) (gap : D → Phase)
    (cont : ContinuousAt gap a) (atCenter : gap a = 0) {tau : ℝ} (htau : 0 < tau)
    (shape : ∀ᶠ w in nhds a, horizontal (gap w) = gap w ∧
      ∀ i, dephase (gap w) (seedCell i).1 (seedCell i).2 = 0) :
    ∀ᶠ w in nhds a, normalParameters (gap w) ∈ Metric.ball 0 tau ∧
      normalCombination (normalCoordinates (gap w)) = gap w := by
  have t : Filter.Tendsto (fun w => normalParameters (gap w)) (nhds a) (nhds 0) := by
    simpa only [Function.comp_def,atCenter,normalParameters_zero] using (continuous_normalParameters.continuousAt.comp cont).tendsto
  filter_upwards [t (Metric.ball_mem_nhds (0:EuclideanSpace ℝ I) htau),shape] with w hw hs
  exact ⟨hw,reconstruct hs.1 hs.2⟩

/-- A continuous seed-preserving physical germ agrees with the projected root
whenever both solve the same equation in the Euclidean uniqueness tube. -/
theorem matched_germ {D : Type*} [TopologicalSpace D] (a : D)
    (pred actual : D → Phase) (f : D → EuclideanSpace ℝ I)
    (G : D → EuclideanSpace ℝ I → EuclideanSpace ℝ I) {tau : ℝ} (htau : 0 < tau)
    (ct : ContinuousAt (fun w => actual w - pred w) a) (same : actual a = pred a)
    (shape : ∀ᶠ w in nhds a, horizontal (actual w - pred w) = actual w - pred w ∧
      ∀ i, dephase (actual w - pred w) (seedCell i).1 (seedCell i).2 = 0)
    (solves : ∀ᶠ w in nhds a, G w (normalParameters (actual w - pred w)) = 0)
    (unique : ∀ᶠ w in nhds a, ∀ z ∈ Metric.closedBall 0 tau, G w z = 0 → z = f w) :
    ∀ᶠ w in nhds a, pred w + normalCombination (fun j => f w j) = actual w := by
  have atCenter : actual a - pred a = 0 := sub_eq_zero.mpr same
  have tube := germ_in_normal_tube a (fun w => actual w - pred w) ct atCenter htau shape
  filter_upwards [tube,solves,unique] with w ht hs hu
  have eqn := hu _ (Metric.ball_subset_closedBall ht.1) hs
  have coords : (fun j => f w j) = normalCoordinates (actual w - pred w) := by
    funext j
    exact (congrArg (fun z : EuclideanSpace ℝ I => z j) eqn).symm
  rw [coords,ht.2]
  abel

#print axioms existsUnique_normal_coordinates
run_cmd do
  for n in [``existsUnique_normal_coordinates,``germ_in_normal_tube,``matched_germ] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
