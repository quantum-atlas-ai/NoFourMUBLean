module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericJacobianBox
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericInverseNorm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms

/-!
# A rational Jacobian box implies a real entrywise error bound
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericJacobianMass

open NormalGram (lift N K)
open NormalBasis (frame frame_int xnum xscale)
open ExactCenterGram (H6 weighted normalJac)
open StoredJacobian (rows rowIndex)
open FirstTangent (jac_frame jac_mul)

open GenericJacobianBox (d)
open GenericQuadratic (matrix_directions)
open FirstTangent (magnitude)
open NormalGram.Seed0 (Op length length_nonneg)

private theorem difference_representation (i : K) (k : Fin 6) (j : N) :
    frame ((rows (rowIndex i)).1, k) j - frame ((rows (rowIndex i)).2, k) j =
      (d i k j : ℝ) := by
  rw [frame_int, frame_int]
  simp [d, sub_div]

/-- A finite rational box for the midpoints and radii bounds every real physical entry. -/
theorem physical_entry_error_at (m : H6) (ref : Matrix K N ℚ)
    (a b : K → Fin 6 → ℚ) (δ : K → N → ℚ)
    (weight : ∀ i k, |weighted m i k - (a i k : ℝ)| ≤ (b i k : ℝ))
    (box : ∀ i j, |ref i j - ∑ k, a i k * d i k j| +
      ∑ k, b i k * |d i k j| ≤ δ i j) :
    ∀ i j, |lift ref i j - normalJac m i j| ≤ (δ i j : ℝ) := by
  intro i j
  have hbox := (Rat.cast_le (K := ℝ)).mpr (box i j)
  push_cast at hbox
  have hJac : normalJac m i j = ∑ k, weighted m i k * (d i k j : ℝ) := by
    rw [← jac_frame, jac_mul]
    simp only [difference_representation]
  change |(ref i j : ℝ) - normalJac m i j| ≤ (δ i j : ℝ)
  rw [hJac]
  calc
    |(ref i j : ℝ) - ∑ k, weighted m i k * (d i k j : ℝ)| ≤
        |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          |(∑ k, (a i k : ℝ) * (d i k j : ℝ)) -
            ∑ k, weighted m i k * (d i k j : ℝ)| :=
      abs_sub_le _ _ _
    _ ≤ |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          ∑ k, |((a i k : ℝ) - weighted m i k) * (d i k j : ℝ)| := by
      apply add_le_add_right
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [sub_mul]
    _ ≤ |(ref i j : ℝ) - ∑ k, (a i k : ℝ) * (d i k j : ℝ)| +
          ∑ k, (b i k : ℝ) * |(d i k j : ℝ)| := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_sub_comm]
      exact weight i k
    _ ≤ (δ i j : ℝ) := hbox

/-- The exact pointwise rational enclosure yields an operator bound through its
    finite mass, not through a uniform entrywise relaxation. -/
theorem physical_op_error (m : H6) (ref : Matrix K N ℚ)
    (a b : K → Fin 6 → ℚ) (δ : K → N → ℚ) (β : ℚ)
    (weight : ∀ i k, |weighted m i k - (a i k : ℝ)| ≤ (b i k : ℝ))
    (box : ∀ i j, |ref i j - ∑ k, a i k * d i k j| +
      ∑ k, b i k * |d i k j| ≤ δ i j)
    (hβ : 0 ≤ β) (mass : (∑ i, ∑ j, (δ i j)^2) ≤ β^2) :
    Op (normalJac m - lift ref) (β : ℝ) := by
  intro x
  have ent := physical_entry_error_at m ref a b δ weight box
  have hmag : magnitude (normalJac m - lift ref) ≤ (β : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Rat.cast_nonneg.mpr hβ, ?_⟩
    rw [Finset.sum_comm]
    have hmass : (∑ i, ∑ j, (δ i j : ℝ)^2) ≤ (β : ℝ)^2 := by exact_mod_cast mass
    apply le_trans _ hmass
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h : |(normalJac m - lift ref) i j| ≤ (δ i j : ℝ) := by
      simpa only [Matrix.sub_apply, abs_sub_comm] using ent i j
    have h0 := (abs_nonneg _).trans h
    have hs := (sq_le_sq₀ (abs_nonneg _) h0).mpr h
    simpa only [sq_abs] using hs
  exact (matrix_directions (normalJac m - lift ref) x).trans
    (mul_le_mul_of_nonneg_right hmag (length_nonneg x))

#print axioms physical_entry_error_at
#print axioms physical_op_error
run_cmd do
  for decl in [``physical_entry_error_at, ``physical_op_error] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericJacobianMass
