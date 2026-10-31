import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisColumnsBridge
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.FourBasisDephasing
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.MUB6PolynomialBounds
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeCenters
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedGridFreeFullMatrix
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedCenterFourier
import QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.MUB6GlobalTwoCliques.MUB6GlobalTwoCliques
open QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb
open QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

/-!
# Exclusion / Coverage Same-Input Bridge for Six-Dimensional MUBs

This module formalizes the exact same-input bridge between:
1. The complete-ONB dephased Hadamard representation (`four_basis_dephased_hadamard_representation`
   in `FourBasisDephasing.lean`), which feeds the seed / Stage A / G32–G34 Frobenius coverage chain;
2. The Frobenius-to-overlap perturbation bounds transferring exact mutual-unbiasedness overlaps
   on a dephased matrix `H` to perturbed overlap bounds on a coverage center `H0` for the
   **exact same candidate vector**; and
3. The Sun 48-domain polynomial phase-cover consumer (`MUB6Root.no_four_of_polynomial_cover`) and
   the OpenAI Stage C global two-clique ball-graph consumer (`MUB6Global.no_four_of_ball_graphs`)
   in the `QState (Fin 6)` / `MUB.IsFamily` model, including the analytic Stage C `U`-graph
   compatibility predicate (`canonicalColumnCandidateUCompatible`) and canonical-column candidate
   disjointness (`four_basis_signed_seed_canonical_column_u_compatible`).

No global four-basis exclusion or completed full-root / full-seed certificate is claimed here;
all remaining coverage and graph-exclusion premises stay explicit in the theorem types.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-! ## §1. Entrywise and Columnwise Bounds from Frobenius Coverage -/

/-- Every entry of a `6 × 6` complex matrix is bounded in norm by its exact Frobenius norm. -/
theorem entry_norm_le_frobenius_six
    (A : Matrix (Fin 6) (Fin 6) ℂ) (i j : Fin 6) :
    ‖A i j‖ ≤ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A := by
  have hj : Complex.normSq (A i j) ≤ ∑ k : Fin 6, Complex.normSq (A i k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (A i k)) (Finset.mem_univ j)
  have hi : (∑ k : Fin 6, Complex.normSq (A i k)) ≤
      ∑ l : Fin 6, ∑ k : Fin 6, Complex.normSq (A l k) :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg
      (fun k _ => Complex.normSq_nonneg (A l k))) (Finset.mem_univ i)
  have h := hj.trans hi
  rw [← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, ← Complex.sq_norm] at h
  nlinarith [norm_nonneg (A i j), QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg A]

/-- A Frobenius ball bound `spectralFrobenius (H - H0) ≤ r_H` implies the entrywise enclosure
required by `MUB6Root.polynomialWitness_bounds` and `MUB6Root.no_four_of_polynomial_cover`. -/
theorem entry_sub_norm_le_of_frobenius_le
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H)
    (i j : Fin 6) :
    ‖H i j - H0 i j‖ ≤ r_H :=
  (entry_norm_le_frobenius_six (H - H0) i j).trans hFrob

/-- Unit-modulus entries satisfy the entrywise norm bound `‖H i j‖ ≤ 1`. -/
theorem flat_entry_norm_le_one
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (i j : Fin 6) :
    ‖H i j‖ ≤ 1 := by
  have h := hFlat i j
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (H i j)]

/-- Every column's squared L2 norm is bounded by the matrix squared Frobenius norm. -/
theorem column_normSq_le_frobenius_sq
    (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6) :
    (∑ i : Fin 6, Complex.normSq (A i j)) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A ^ 2 := by
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, Finset.sum_comm]
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg
    (fun i _ => Complex.normSq_nonneg (A i k))) (Finset.mem_univ j)

/-! ## §2. Overlap Perturbation Bridge on the Same Candidate Vector -/

/-- Cauchy–Schwarz inequality for `QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner` on `QState (Fin 6)`. -/
theorem normSq_inner_le
    (x y : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) :
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y) ≤
      (∑ i : Fin 6, Complex.normSq (x i)) *
        (∑ i : Fin 6, Complex.normSq (y i)) := by
  have hsum : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y‖ ≤ ∑ i : Fin 6, ‖x i‖ * ‖y i‖ := by
    rw [QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply]
    calc
      ‖∑ i : Fin 6, (starRingEnd ℂ) (x i) * y i‖ ≤
          ∑ i : Fin 6, ‖(starRingEnd ℂ) (x i) * y i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 6, ‖x i‖ * ‖y i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, Complex.norm_conj]
  have hsq : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner x y‖ ^ 2 ≤ (∑ i : Fin 6, ‖x i‖ * ‖y i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 6 => ‖x i‖) (fun i : Fin 6 => ‖y i‖)
  rw [Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_eq_norm_sq]
  exact hsq.trans hcs

/-- Linearity of column inner products in the left matrix argument. -/
theorem inner_column_sub
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (H - H0) i j) v := by
  rw [QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply,
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.sub_apply, map_sub, sub_mul]

/-- Squared overlap difference between corresponding columns of `H` and `H0` against the same `v`. -/
theorem inner_column_diff_normSq_le
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) :
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) ≤
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ^ 2 *
        (∑ i : Fin 6, Complex.normSq (v i)) := by
  rw [inner_column_sub]
  exact (normSq_inner_le (fun i => (H - H0) i j) v).trans
    (mul_le_mul_of_nonneg_right (column_normSq_le_frobenius_sq (H - H0) j)
      (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))))

/-- For an unnormalized flat vector `v` (`|v_i|^2 = 1`), `spectralFrobenius (H - H0) ≤ r_H`
bounds the complex column overlap shift by `√6 * r_H`. -/
theorem unnormalized_column_overlap_diff_bound
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hv : ∀ i, Complex.normSq (v i) = 1) (j : Fin 6) :
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ ≤ Real.sqrt 6 * r_H := by
  have hr0 : 0 ≤ r_H := (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _).trans hFrob
  have hsum : (∑ i : Fin 6, Complex.normSq (v i)) = 6 := by
    simp [hv]
  have hdiff := inner_column_diff_normSq_le H H0 j v
  rw [hsum, Complex.normSq_eq_norm_sq] at hdiff
  have hf2 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ^ 2 ≤ r_H ^ 2 :=
    pow_le_pow_left₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) hFrob 2
  have hsq : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ ^ 2 ≤ (Real.sqrt 6 * r_H) ^ 2 := by
    calc
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v -
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ ^ 2 ≤
          QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ^ 2 * 6 := hdiff
      _ ≤ r_H ^ 2 * 6 := mul_le_mul_of_nonneg_right hf2 (by norm_num)
      _ = (Real.sqrt 6) ^ 2 * r_H ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
      _ = (Real.sqrt 6 * r_H) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 6) hr0)).mp hsq

/-- Exact unnormalized overlap perturbation bridge on the **same** center matrix `H0` and
candidate vector `v`: if `spectralFrobenius (H - H0) ≤ r_H` and `|⟨col_j(H), v⟩|^2 = 6`,
then `|‖⟨col_j(H0), v⟩‖ - √6| ≤ √6 * r_H` and `||⟨col_j(H0), v⟩|^2 - 6| ≤ 6 * r_H * (2 + r_H)`. -/
theorem unnormalized_overlap_perturbation_bridge
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H)
    (v : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hv : ∀ i, Complex.normSq (v i) = 1) (j : Fin 6)
    (hunbiased : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v) = 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v‖ - Real.sqrt 6| ≤
        Real.sqrt 6 * r_H ∧
      |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v) - 6| ≤
        6 * r_H * (2 + r_H) := by
  let z := QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) v
  let w := QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) v
  have hdiff : ‖z - w‖ ≤ Real.sqrt 6 * r_H :=
    unnormalized_column_overlap_diff_bound H H0 r_H hFrob v hv j
  have hz_norm : ‖z‖ = Real.sqrt 6 := by
    apply (sq_eq_sq₀ (norm_nonneg z) (Real.sqrt_nonneg 6)).mp
    rw [← Complex.normSq_eq_norm_sq, hunbiased, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have habs : |‖w‖ - Real.sqrt 6| ≤ Real.sqrt 6 * r_H := by
    have h1 := abs_norm_sub_norm_le w z
    rw [norm_sub_rev, hz_norm] at h1
    exact h1.trans hdiff
  refine ⟨habs, ?_⟩
  have hw_le : ‖w‖ ≤ Real.sqrt 6 * (1 + r_H) := by
    have hupper := (abs_le.mp habs).2
    linarith
  have hsum_le : ‖w‖ + Real.sqrt 6 ≤ Real.sqrt 6 * (2 + r_H) := by linarith
  have hsum_nonneg : 0 ≤ ‖w‖ + Real.sqrt 6 :=
    add_nonneg (norm_nonneg w) (Real.sqrt_nonneg 6)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [Complex.normSq_eq_norm_sq]
  calc
    |‖w‖ ^ 2 - 6| = |‖w‖ ^ 2 - (Real.sqrt 6) ^ 2| := by rw [h6]
    _ = |‖w‖ - Real.sqrt 6| * (‖w‖ + Real.sqrt 6) := by
      rw [show ‖w‖ ^ 2 - (Real.sqrt 6) ^ 2 = (‖w‖ - Real.sqrt 6) * (‖w‖ + Real.sqrt 6) by ring,
        abs_mul, abs_of_nonneg hsum_nonneg]
    _ ≤ (Real.sqrt 6 * r_H) * (Real.sqrt 6 * (2 + r_H)) :=
      mul_le_mul habs hsum_le hsum_nonneg
        ((abs_nonneg _).trans habs)
    _ = (Real.sqrt 6) ^ 2 * r_H * (2 + r_H) := by ring
    _ = 6 * r_H * (2 + r_H) := by rw [h6]

/-- Every exact `PhaseSolution H θ` of a matrix `H` within Frobenius distance `r_H` of `H0`
has its center phase residual `MUB6Root.residual H0 θ` bounded by `6 * r_H * (2 + r_H)`. -/
theorem phaseSolution_center_residual_bound
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H)
    (θ : Fin 5 → ℝ)
    (hSol : QuantumAlgorithm.MUB6Phase.Exact.PhaseSolution H θ)
    (j : Fin 5) :
    |QuantumAlgorithm.MUB6Root.residual H0 θ j| ≤ 6 * r_H * (2 + r_H) := by
  have hv (i : Fin 6) : Complex.normSq (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phaseVector θ i) = 1 := by
    rw [Complex.normSq_eq_norm_sq, QuantumAlgorithm.MUB6Root.phaseVector_norm, one_pow]
  exact (unnormalized_overlap_perturbation_bridge H H0 r_H hFrob
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phaseVector θ) hv j.castSucc (hSol j.castSucc)).2

/-- Perturbed candidate predicate on a coverage center `H0` with Frobenius radius `r_H`,
retaining the exact normalized state `ψ` and its perturbed overlaps against `H0`. -/
def CenterPerturbedCandidate
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) : Prop :=
  (∀ i, Complex.normSq (ψ i) = (1 : ℝ) / 6) ∧
  ∀ j, |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H0 i j) ψ‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H ∧
    |Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H0 i j) ψ) -
      (1 : ℝ) / 6| ≤ (1 / 6 : ℝ) * r_H * (2 + r_H)

/-- Any `CommonCandidate H ψ` for a source `H` with `spectralFrobenius (H - H0) ≤ r_H`
satisfies `CenterPerturbedCandidate H0 r_H ψ` on the **exact same state `ψ`**. -/
theorem commonCandidate_imp_centerPerturbedCandidate
    (H H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ≤ r_H)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H ψ) :
    CenterPerturbedCandidate H0 r_H ψ := by
  have hr0 : 0 ≤ r_H := (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _).trans hFrob
  have hq0 : 0 ≤ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude :=
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos.le
  refine ⟨hCan.1, fun j => ?_⟩
  have hsum : (∑ i : Fin 6, Complex.normSq (ψ i)) = 1 := by
    simp [hCan.1]
  have hdiff_raw := inner_column_diff_normSq_le H H0 j ψ
  rw [hsum, mul_one, Complex.normSq_eq_norm_sq] at hdiff_raw
  have hf2 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - H0) ^ 2 ≤ r_H ^ 2 :=
    pow_le_pow_left₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _) hFrob 2
  have hraw_norm : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) ψ -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) ψ‖ ≤ r_H :=
    (sq_le_sq₀ (norm_nonneg _) hr0).mp (hdiff_raw.trans hf2)
  let z := QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ψ
  let w := QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H0 i j) ψ
  have hscale (A : Matrix (Fin 6) (Fin 6) ℂ) :
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard A i j) ψ =
        (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) *
          QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => A i j) ψ := by
    rw [QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard]
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc]
  have hzw : z - w = (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) *
      (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H i j) ψ -
        QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => H0 i j) ψ) := by
    dsimp only [z, w]
    rw [hscale H, hscale H0, ← mul_sub]
  have hdiff : ‖z - w‖ ≤ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H := by
    rw [hzw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left hraw_norm hq0
  have hz_norm : ‖z‖ = QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    apply (sq_eq_sq₀ (norm_nonneg z) hq0).mp
    rw [← Complex.normSq_eq_norm_sq, hCan.2 j, QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq]
  have habs : |‖w‖ - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H := by
    have h1 := abs_norm_sub_norm_le w z
    rw [norm_sub_rev, hz_norm] at h1
    exact h1.trans hdiff
  refine ⟨habs, ?_⟩
  have hw_le : ‖w‖ ≤ QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 + r_H) := by
    have hupper := (abs_le.mp habs).2
    linarith
  have hsum_le : ‖w‖ + QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (2 + r_H) := by linarith
  have hsum_nonneg : 0 ≤ ‖w‖ + QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude :=
    add_nonneg (norm_nonneg w) hq0
  rw [Complex.normSq_eq_norm_sq]
  calc
    |‖w‖ ^ 2 - (1 : ℝ) / 6| =
        |‖w‖ ^ 2 - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude ^ 2| := by
      rw [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq]
    _ = |‖w‖ - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| *
          (‖w‖ + QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude) := by
      rw [show ‖w‖ ^ 2 - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude ^ 2 =
          (‖w‖ - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude) *
            (‖w‖ + QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude) by ring,
        abs_mul, abs_of_nonneg hsum_nonneg]
    _ ≤ (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H) *
        (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (2 + r_H)) :=
      mul_le_mul habs hsum_le hsum_nonneg ((abs_nonneg _).trans habs)
    _ = QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude ^ 2 * r_H * (2 + r_H) := by ring
    _ = (1 / 6 : ℝ) * r_H * (2 + r_H) := by
      rw [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq]

/-! ## §3. Unified Same-Input Bridge from `BasisMUBFamily` to Exclusion Consumers -/

/-- The canonical dephased second-basis Hadamard matrix extracted deterministically
from a four-basis family `b : Fin 4 → Basis6` in `four_basis_dephased_hadamard_representation`. -/
noncomputable def dephasedFourBasisHadamard (b : Fin 4 → Basis6) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
    fun r => basisCoordinateMatrix (b 0) (b r)
  let H0 : Matrix (Fin 6) (Fin 6) ℂ := (Real.sqrt 6 : ℝ) • A 1
  let rho : Fin 6 → ℂ := fun i => (starRingEnd ℂ) (H0 i 0)
  let kappa : Fin 6 → ℂ := fun j => H0 0 0 * (starRingEnd ℂ) (H0 0 j)
  Matrix.diagonal rho * H0 * Matrix.diagonal kappa

private theorem sixthAmplitude_mul_sqrt6 :
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * Real.sqrt 6 = 1 := by
  apply (sq_eq_sq₀ (mul_nonneg QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos.le (Real.sqrt_nonneg 6))
    zero_le_one).mp
  rw [mul_pow, QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-- **Unified Same-Input Bridge**: for any complete four-MUB family `b : Fin 4 → Basis6`,
the deterministic dephased matrix `H := dephasedFourBasisHadamard b` simultaneously satisfies:
1. the full unnormalized Hadamard and dephasing contract required by the seed / Stage A / G32–G34
   coverage chain, and
2. existence of a `QState (Fin 6)` four-MUB family `B` with `B 0 = Ket`,
   `B 1 = normalizeHadamard H`, and `CommonCandidate H` for all 12 vectors of `B 2` and `B 3`. -/
theorem four_basis_dephased_same_input_bridge
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    let H := dephasedFourBasisHadamard b
    Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
    (∀ i j, Complex.normSq (H i j) = 1) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
      (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
      (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
      (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
          (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) := by
  dsimp only
  rcases four_basis_dephased_hadamard_representation b hb with
    ⟨hCol, hRow, hFlat, hR0, hC0, hU0, hHU, _hUUnit, _hUPair, ⟨b', hb', _hb'0, hCoords⟩⟩
  let H := dephasedFourBasisHadamard b
  let B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
    fun r => columnsFromBasis (b' r)
  have hFam : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B :=
    columns_from_family_isFamily b' hb'
  have hB0 (j : Fin 6) : B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j := by
    funext i
    change basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' 0) i j =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j i
    rw [hCoords 0, hU0, Matrix.one_apply, QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.ket_apply]
  have hB1 (j : Fin 6) : B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j := by
    funext i
    change basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ) (b' 1) i j =
      (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) * (dephasedFourBasisHadamard b) i j
    rw [hCoords 1]
    dsimp only [dephasedFourBasisHadamard]
    rw [hHU]
    simp only [Matrix.smul_apply, Complex.real_smul, ← mul_assoc]
    have h1 : (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude : ℂ) * (Real.sqrt 6 : ℂ) = 1 := by
      exact_mod_cast sixthAmplitude_mul_sqrt6
    rw [h1, one_mul]
  have hCan (p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot) :
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
        (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) := by
    have hne0 : (0 : Fin 4) ≠ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1 := by
      intro he
      have hv := congrArg Fin.val he
      simp only [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex, Fin.val_zero] at hv
      omega
    have hne1 : (1 : Fin 4) ≠ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1 := by
      intro he
      have hv := congrArg Fin.val he
      simp only [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex, Fin.val_one] at hv
      omega
    refine ⟨fun i => ?_, fun k => ?_⟩
    · exact QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.coordinate_normSq_of_ket_basis B hFam 0
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) hB0 hne0 i p.2
    · have hk := hFam.2 1 (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) hne1 k p.2
      rw [hB1 k] at hk
      exact hk
  exact ⟨hCol, hRow, hFlat, hR0, hC0, ⟨B, hFam, hB0, hB1, hCan⟩⟩

/-- **Sun 48-Domain Same-Input Bridge**: a Frobenius enclosure
`spectralFrobenius (dephasedFourBasisHadamard b - sourceCast A) ≤ eta` together with an accepted
polynomial `CoverTree` on `phaseRoot` directly excludes `BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_frobenius_polynomial_cover
    (b : Fin 4 → Basis6)
    (A : QuantumAlgorithm.MUB6Root.QSource) (eta : ℚ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - QuantumAlgorithm.MUB6Root.sourceCast A) ≤ (eta : ℝ))
    (c : QuantumAlgorithm.MUB6Root.CoverTree 5 48)
    (hc : QuantumAlgorithm.MUB6Root.coverCheck
      QuantumAlgorithm.MUB6Root.phaseTarget
      (QuantumAlgorithm.MUB6Root.polynomialBoundsCheck A eta)
      QuantumAlgorithm.MUB6Root.phaseRoot c = true) :
    ¬ BasisMUBFamily b := by
  intro hb
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨_hCol, _hRow, hFlat, _hR0, _hC0, ⟨B, hFam, hB0, hB1, _hCan⟩⟩
  exact QuantumAlgorithm.MUB6Root.no_four_of_polynomial_cover
    (dephasedFourBasisHadamard b) A eta
    (flat_entry_norm_le_one (dephasedFourBasisHadamard b) hFlat)
    (entry_sub_norm_le_of_frobenius_le (dephasedFourBasisHadamard b)
      (QuantumAlgorithm.MUB6Root.sourceCast A) (eta : ℝ) hFrob)
    c hc B hB0 hB1 hFam

/-- **Stage C Same-Input Bridge on `dephasedFourBasisHadamard b`**:
if all `CommonCandidate (dephasedFourBasisHadamard b)` states are covered by Stage C cycle balls
whose compatibility graphs `(O, U)` exclude `TwoSixPattern O U`, then `¬ BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_dephased_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (hs : ∀ a, 0 ≤ s a ∧ s a < 1 / 10)
    (O U : ι → ι → Prop)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U)
    (hO : ∀ a c ψ φ,
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c)
    (hU : ∀ a c ψ φ,
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c)
    (hcover : ∀ ψ,
      QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) :
    ¬ BasisMUBFamily b := by
  intro hb
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨_hCol, _hRow, _hFlat, _hR0, _hC0, ⟨B, hFam, _hB0, _hB1, hCan⟩⟩
  exact QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.no_four_of_ball_graphs v s hs O U
    (fun _ ψ => QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (dephasedFourBasisHadamard b) ψ)
    () hno (fun _ => hO) (fun _ => hU) B hCan (fun p => hcover _ (hCan p)) hFam

/-- **Center-Ball Stage C Same-Input Bridge**: if `dephasedFourBasisHadamard b` lies within
Frobenius radius `r_H` of a center matrix `H0`, and Stage C ball coverage + graph exclusion
hold for `CenterPerturbedCandidate H0 r_H`, then `¬ BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_center_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dephasedFourBasisHadamard b - H0) ≤ r_H)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (hs : ∀ a, 0 ≤ s a ∧ s a < 1 / 10)
    (O U : ι → ι → Prop)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U)
    (hO : ∀ a c ψ φ,
      CenterPerturbedCandidate H0 r_H ψ →
      CenterPerturbedCandidate H0 r_H φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c)
    (hU : ∀ a c ψ φ,
      CenterPerturbedCandidate H0 r_H ψ →
      CenterPerturbedCandidate H0 r_H φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c)
    (hcover : ∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) :
    ¬ BasisMUBFamily b := by
  apply no_complete_four_bases_of_dephased_ball_graphs b v s hs O U hno
  · intro a c ψ φ hψ hφ ha hc horth
    exact hO a c ψ φ
      (commonCandidate_imp_centerPerturbedCandidate _ H0 r_H hFrob ψ hψ)
      (commonCandidate_imp_centerPerturbedCandidate _ H0 r_H hFrob φ hφ)
      ha hc horth
  · intro a c ψ φ hψ hφ ha hc hunb
    exact hU a c ψ φ
      (commonCandidate_imp_centerPerturbedCandidate _ H0 r_H hFrob ψ hψ)
      (commonCandidate_imp_centerPerturbedCandidate _ H0 r_H hFrob φ hφ)
      ha hc hunb
  · intro ψ hψ
    exact hcover ψ (commonCandidate_imp_centerPerturbedCandidate _ H0 r_H hFrob ψ hψ)

/-- **Signed-Seed 8-Center Same-Input Bridge**: for any complete four-MUB family `b : Fin 4 → Basis6`
whose deterministic dephased matrix `H := dephasedFourBasisHadamard b` lies in the closed
nine-phase signed-seed ball `∑ k, s k^2 ≤ (1/32)^2`, the G34 grid-free eight-center localization
and the `QState (Fin 6)` candidate-basis extraction hold simultaneously on the **exact same `H`**
without external flatness or Gram hypotheses. -/
theorem signed_seed_eight_center_same_input_bridge
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    let H := dephasedFourBasisHadamard b
    (∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      SignedSeed.vertex b_sign ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison (SignedSeed.vertex b_sign)) < 1 / 4) ∧
    (∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
      (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
      (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
      (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
        QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
          (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) := by
  dsimp only
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨hCol, hRow, hFlat, _hR0, _hC0, hB_pack⟩
  exact ⟨SignedSeed.actual_source_grid_free_eight_centers
    (dephasedFourBasisHadamard b) s hFlat hCol hRow hEnergy hE hB hC, hB_pack⟩

/-- **Signed-Seed Full-Matrix & Center-Perturbed Same-Input Bridge (G35 + Exclusion Bridge)**:
for any complete four-MUB family `b : Fin 4 → Basis6` whose deterministic dephased matrix
`H := dephasedFourBasisHadamard b` lies in the closed nine-phase signed-seed ball
`∑ k, s k^2 ≤ (1/32)^2`, there exist a unitary sign matrix `b_sign`, a principal cycles-phase
matrix `φ`, and a `QState (Fin 6)` four-MUB family `B` such that on the **exact same `H`**:
1. `SignedSeed.fullCenter b_sign` is a genuine `6 × 6` complex Hadamard matrix in the single
   permutation orbit of `SignedSeed.canonicalCenter`,
2. `spectralFrobenius (H - SignedSeed.fullCenter b_sign) < 1 / 6` and the cycles-phase norm
   satisfies `Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 < 3 / 100`, and
3. all 12 vectors of `B 2` and `B 3` satisfy both `CommonCandidate H` and
   `CenterPerturbedCandidate (SignedSeed.fullCenter b_sign) (1 / 6)`. -/
theorem signed_seed_full_matrix_same_input_bridge
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    let H := dephasedFourBasisHadamard b
    ∃ b_sign : Fin 2 → Fin 2 → Bool, ∃ φ : Fin 6 → Fin 6 → ℝ,
      SignedSeed.goodSigns b_sign = true ∧
      SignedSeed.vertex b_sign ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ((SignedSeed.fullCenter b_sign)ᴴ * SignedSeed.fullCenter b_sign =
        (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
        SignedSeed.fullCenter b_sign * (SignedSeed.fullCenter b_sign)ᴴ =
          (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) ∧
        ∀ i j, Complex.normSq (SignedSeed.fullCenter b_sign i j) = 1) ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (H - SignedSeed.fullCenter b_sign) ^ 2 < 663169 / 26214400 ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (H - SignedSeed.fullCenter b_sign) < 1 / 6 ∧
      (∀ i j, |φ i j| ≤ 1 / 6) ∧
      (∀ i j, H i j = SignedSeed.fullCenter b_sign i j *
        Complex.exp (2 * Real.pi * Complex.I * (φ i j : ℂ))) ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 1 / 36 ∧
      Real.sqrt (∑ i, ∑ j, (φ i j) ^ 2) < 3 / 100 ∧
      ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
        (∀ j, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
        (∀ j, B 1 j = fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i j) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate H
            (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) ∧
          CenterPerturbedCandidate (SignedSeed.fullCenter b_sign) (1 / 6)
            (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) := by
  dsimp only
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨hCol, hRow, hFlat, _hR0, _hC0, ⟨B, hFam, hB0, hB1, hCan⟩⟩
  obtain ⟨b_sign, φ, hgood, hunit, _hDSq, hFullSq, hFull, hφ, hPhase, _hSumSq, hSqrt36, hSqrt100⟩ :=
    SignedSeed.actual_source_grid_free_full_matrix_with_cycles_phase
      (dephasedFourBasisHadamard b) s hFlat hCol hRow hEnergy hE hB hC
  refine ⟨b_sign, φ, hgood, hunit,
    SignedSeed.fullCenter_is_complex_hadamard b_sign hgood,
    hFullSq, hFull, hφ, hPhase, hSqrt36, hSqrt100,
    ⟨B, hFam, hB0, hB1, fun p => ⟨hCan p,
      commonCandidate_imp_centerPerturbedCandidate
        (dephasedFourBasisHadamard b) (SignedSeed.fullCenter b_sign) (1 / 6)
        hFull.le (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) (hCan p)⟩⟩⟩

/-! ## §4. Permutation-Orbit Reduction to the Single Canonical Fourier Center -/

/-- Coordinate permutation action on a six-dimensional quantum state `ψ : QState (Fin 6)`. -/
def permuteState (σ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
  fun i => ψ (σ.symm i)

/-- Coordinate permutation action on a six-component cycles-phase vector `v : Phase6`. -/
def permutePhase6 (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
  fun i => v (σ.symm i)

/-- Permuting coordinates preserves the flat coordinate-modulus condition `|ψ_i|^2 = 1/6`. -/
theorem permuteState_flat
    (σ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : ∀ i, Complex.normSq (ψ i) = (1 : ℝ) / 6) (i : Fin 6) :
    Complex.normSq (permuteState σ ψ i) = (1 : ℝ) / 6 :=
  hψ (σ.symm i)

/-- Permuting both state vectors by the same permutation `σ` preserves `QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner`. -/
theorem inner_permuteState
    (σ : Equiv.Perm (Fin 6))
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (permuteState σ ψ) (permuteState σ φ) =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ := by
  rw [QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply]
  exact Equiv.sum_comp σ.symm (fun i => (starRingEnd ℂ) (ψ i) * φ i)

/-- Simultaneous coordinate permutation preserves `MUB.IsFamily`. -/
theorem isFamily_permuteState {k : ℕ}
    (σ : Equiv.Perm (Fin 6))
    (B : Fin k → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hB : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B) :
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily (fun r j => permuteState σ (B r j)) := by
  refine ⟨fun r i j => ?_, fun r s hrs i j => ?_⟩
  · rw [inner_permuteState]
    exact hB.1 r i j
  · rw [inner_permuteState]
    exact hB.2 r s hrs i j

/-- `cycleVector` is equivariant with respect to coordinate permutations. -/
theorem permuteState_cycleVector
    (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    permuteState σ (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ v) :=
  rfl

/-- Stage C cycle-ball membership `MUB6Global.InBall` is equivariant under coordinate permutations. -/
theorem inBall_permuteState
    (σ : Equiv.Perm (Fin 6))
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (h : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v s ψ) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (permutePhase6 σ v) s (permuteState σ ψ) := by
  obtain ⟨x, c, hzero, hx, hc, rfl⟩ := h
  refine ⟨permutePhase6 σ x, c, ?_, ?_, hc, rfl⟩
  · rw [← hzero]
    exact Equiv.sum_comp σ.symm x
  · rw [show (∑ j : Fin 6, (permutePhase6 σ x j) ^ 2) = ∑ j : Fin 6, x j ^ 2 from
      Equiv.sum_comp σ.symm (fun j => x j ^ 2)]
    exact hx

/-- Column overlap against a row/column-permuted submatrix `M.submatrix σ τ` equals the
column overlap at `τ j` against `M` and the row-permuted state `permuteState σ ψ`. -/
theorem inner_submatrix_column_eq_permuteState
    (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (j : Fin 6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (fun i => M i (τ j)) (permuteState σ ψ) := by
  rw [QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply, QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.inner_apply,
    ← Equiv.sum_comp σ (fun i => (starRingEnd ℂ) (M i (τ j)) * permuteState σ ψ i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.submatrix_apply, permuteState, Equiv.symm_apply_apply]

/-- Normalized Hadamard column overlap against `M.submatrix σ τ` equals the normalized
Hadamard column overlap at `τ j` against `M` and `permuteState σ ψ`. -/
theorem inner_normalizeHadamard_submatrix_eq_permuteState
    (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6)) (j : Fin 6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard (M.submatrix σ τ) i j) ψ =
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard M i (τ j))
        (permuteState σ ψ) :=
  inner_submatrix_column_eq_permuteState
    (QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard M) σ τ ψ j

/-- The Frobenius norm `spectralFrobenius` is invariant under row and column permutations. -/
theorem spectralFrobenius_submatrix_equiv {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (M.submatrix σ τ) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius M := by
  apply (sq_eq_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
    (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)).mp
  rw [QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq, QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]
  simp only [Matrix.submatrix_apply]
  refine (Equiv.sum_comp σ (fun i => ∑ j : Fin n, Complex.normSq (M i (τ j)))).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp τ (fun j => Complex.normSq (M i j))

/-- Any exact `CommonCandidate (M.submatrix σ τ) ψ` becomes `CommonCandidate M (permuteState σ ψ)`
after permuting state coordinates by `σ` (the column permutation `τ` merely reindexes the
six unbiasedness conditions). -/
theorem commonCandidate_submatrix_imp_permuteState
    (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6))
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate (M.submatrix σ τ) ψ) :
    QuantumAlgorithm.MUB6Phase.Exact.CommonCandidate M (permuteState σ ψ) := by
  refine ⟨permuteState_flat σ ψ hCan.1, fun j => ?_⟩
  have hj := hCan.2 (τ.symm j)
  rw [inner_normalizeHadamard_submatrix_eq_permuteState M σ τ ψ (τ.symm j)] at hj
  simpa only [Equiv.apply_symm_apply] using hj

/-- Any perturbed candidate `CenterPerturbedCandidate (M.submatrix σ τ) r_H ψ` becomes
`CenterPerturbedCandidate M r_H (permuteState σ ψ)` after permuting state coordinates by `σ`. -/
theorem centerPerturbedCandidate_submatrix_imp_permuteState
    (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (M.submatrix σ τ) r_H ψ) :
    CenterPerturbedCandidate M r_H (permuteState σ ψ) := by
  refine ⟨permuteState_flat σ ψ hCan.1, fun j => ?_⟩
  have hj := hCan.2 (τ.symm j)
  rw [inner_normalizeHadamard_submatrix_eq_permuteState M σ τ ψ (τ.symm j)] at hj
  simpa only [Equiv.apply_symm_apply] using hj

/-- Every unitary signed center `SignedSeed.fullCenter b` (`goodSigns b = true`) is a
row/column permutation submatrix of the explicit sixth-root-of-unity Fourier matrix
`SignedSeed.canonicalCenter`. -/
theorem fullCenter_eq_submatrix_canonicalCenter
    (b : Fin 2 → Fin 2 → Bool)
    (hb : SignedSeed.goodSigns b = true) :
    SignedSeed.fullCenter b =
      SignedSeed.canonicalCenter.submatrix
        (SignedSeed.centerRowPerm b) (SignedSeed.centerColPerm b) := by
  rw [SignedSeed.fullCenter_eq_submatrix_canonical b hb,
    SignedSeed.fullCenter_canonicalSigns_eq_canonicalCenter]

/-- Any `CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ` at a unitary sign vertex
`b` (`goodSigns b = true`) maps via `permuteState (SignedSeed.centerRowPerm b)` to a
`CenterPerturbedCandidate SignedSeed.canonicalCenter r_H` on the single canonical Fourier center. -/
theorem centerPerturbedCandidate_fullCenter_imp_canonicalCenter
    (b : Fin 2 → Fin 2 → Bool)
    (hb : SignedSeed.goodSigns b = true) (r_H : ℝ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ) :
    CenterPerturbedCandidate SignedSeed.canonicalCenter r_H
      (permuteState (SignedSeed.centerRowPerm b) ψ) := by
  rw [fullCenter_eq_submatrix_canonicalCenter b hb] at hCan
  exact centerPerturbedCandidate_submatrix_imp_permuteState
    SignedSeed.canonicalCenter (SignedSeed.centerRowPerm b) (SignedSeed.centerColPerm b)
    r_H ψ hCan

/-- **Submatrix-Orbit Stage C Same-Input Bridge**: if `dephasedFourBasisHadamard b` lies within
Frobenius radius `r_H` of a permuted center `H0.submatrix σ τ`, and Stage C ball coverage +
graph exclusion hold for `CenterPerturbedCandidate H0 r_H` on the single unpermuted center `H0`,
then `¬ BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_submatrix_center_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Equiv.Perm (Fin 6)) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - H0.submatrix σ τ) ≤ r_H)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (hs : ∀ a, 0 ≤ s a ∧ s a < 1 / 10)
    (O U : ι → ι → Prop)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U)
    (hO : ∀ a c ψ φ,
      CenterPerturbedCandidate H0 r_H ψ →
      CenterPerturbedCandidate H0 r_H φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c)
    (hU : ∀ a c ψ φ,
      CenterPerturbedCandidate H0 r_H ψ →
      CenterPerturbedCandidate H0 r_H φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c)
    (hcover : ∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) :
    ¬ BasisMUBFamily b := by
  intro hb
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨_hCol, _hRow, _hFlat, _hR0, _hC0, ⟨B, hFam, _hB0, _hB1, hCan⟩⟩
  let B_perm : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
    fun r j => permuteState σ (B r j)
  have hFam_perm : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_perm :=
    isFamily_permuteState σ B hFam
  have hCan_perm (p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot) :
      CenterPerturbedCandidate H0 r_H
        (B_perm (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) :=
    centerPerturbedCandidate_submatrix_imp_permuteState H0 σ τ r_H
      (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)
      (commonCandidate_imp_centerPerturbedCandidate
        (dephasedFourBasisHadamard b) (H0.submatrix σ τ) r_H hFrob
        (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) (hCan p))
  exact QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.no_four_of_ball_graphs v s hs O U
    (fun _ ψ => CenterPerturbedCandidate H0 r_H ψ)
    () hno (fun _ => hO) (fun _ => hU) B_perm hCan_perm
    (fun p => hcover _ (hCan_perm p)) hFam_perm

/-- **Signed-Seed Single Canonical Center Same-Input Bridge**: for any complete four-MUB family
`b : Fin 4 → Basis6` whose deterministic dephased matrix `H := dephasedFourBasisHadamard b`
lies in the closed nine-phase signed-seed ball `∑ k, s k^2 ≤ (1/32)^2`, permuting the
candidate basis vectors by `SignedSeed.centerRowPerm b_sign` reduces all eight signed centers
to the **single** canonical sixth-root-of-unity Fourier center `SignedSeed.canonicalCenter`
at Frobenius radius `1/6`. -/
theorem signed_seed_canonical_center_same_input_bridge
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    let H := dephasedFourBasisHadamard b
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      SignedSeed.fullCenter b_sign =
        SignedSeed.canonicalCenter.submatrix
          (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign) ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (H - SignedSeed.canonicalCenter.submatrix
          (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign)) < 1 / 6 ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
            (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) := by
  dsimp only
  obtain ⟨b_sign, _φ, hgood, _hunit, _hHad, _hFullSq, hFull, _hφ, _hPhase,
      _hSqrt36, _hSqrt100, ⟨B, hFam, _hB0, _hB1, hCan⟩⟩ :=
    signed_seed_full_matrix_same_input_bridge b hb s hEnergy hE hB hC
  have hSub := fullCenter_eq_submatrix_canonicalCenter b_sign hgood
  have hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - SignedSeed.canonicalCenter.submatrix
        (SignedSeed.centerRowPerm b_sign) (SignedSeed.centerColPerm b_sign)) < 1 / 6 := by
    rwa [← hSub]
  refine ⟨b_sign, hgood, hSub, hFrob,
    ⟨fun r j => permuteState (SignedSeed.centerRowPerm b_sign) (B r j),
      isFamily_permuteState (SignedSeed.centerRowPerm b_sign) B hFam,
      fun p => centerPerturbedCandidate_fullCenter_imp_canonicalCenter
        b_sign hgood (1 / 6) (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)
        (hCan p).2⟩⟩

/-- **Single-Center Signed-Seed Stage C Exclusion Theorem**: a Stage C ball-graph certificate
`(v, s_ball, O, U)` on the **single** canonical sixth-root-of-unity Fourier center
`SignedSeed.canonicalCenter` at Frobenius radius `1/6` excludes `BasisMUBFamily b` across the
entire closed nine-phase signed-seed ball `∑ k, s_seed k^2 ≤ (1/32)^2`. -/
theorem no_complete_four_bases_of_signed_seed_canonical_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs : ∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10)
    (O U : ι → ι → Prop)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern O U)
    (hO : ∀ a c ψ φ,
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s_ball c) φ →
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0 → O a c)
    (hU : ∀ a c ψ φ,
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) φ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ →
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s_ball c) φ →
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6 → U a c)
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) :
    ¬ BasisMUBFamily b := by
  intro hb
  obtain ⟨_b_sign, _hgood, _hSub, _hFrob, ⟨B_can, hFam_can, hCan_can⟩⟩ :=
    signed_seed_canonical_center_same_input_bridge b hb s_seed hEnergy hE hB hC
  exact QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.no_four_of_ball_graphs v s_ball hs O U
    (fun _ ψ => CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ)
    () hno (fun _ => hO) (fun _ => hU) B_can hCan_can
    (fun p => hcover _ (hCan_can p)) hFam_can

/-- Permuting a signed center's column cycle-phase profile at column `(centerColPerm b).symm j`
by `centerRowPerm b` yields the `j`-th column cycle-phase profile of `canonicalCenter`. -/
theorem permutePhase6_fullCenterCyclePhase
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6) :
    permutePhase6 (SignedSeed.centerRowPerm b)
      (fun i => SignedSeed.fullCenterCyclePhase b i ((SignedSeed.centerColPerm b).symm j)) =
      fun i => SignedSeed.canonicalCyclePhase i j := by
  funext i
  simp only [permutePhase6, SignedSeed.fullCenterCyclePhase, Equiv.apply_symm_apply]

/-- Permuting the `(centerColPerm b).symm j`-th normalized column of `H` by `centerRowPerm b`
transports `InBall (fullCenterCyclePhase b · ((centerColPerm b).symm j)) r_φ` to
`InBall (canonicalCyclePhase · j) r_φ` on the single canonical Fourier center. -/
theorem inBall_fullCenterCyclePhase_imp_canonicalCyclePhase
    (b : Fin 2 → Fin 2 → Bool) (r_φ : ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6)
    (h : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.fullCenterCyclePhase b i ((SignedSeed.centerColPerm b).symm j)) r_φ
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i ((SignedSeed.centerColPerm b).symm j))) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.canonicalCyclePhase i j) r_φ
      (permuteState (SignedSeed.centerRowPerm b)
        (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i ((SignedSeed.centerColPerm b).symm j))) := by
  simpa only [permutePhase6_fullCenterCyclePhase] using
    inBall_permuteState (SignedSeed.centerRowPerm b)
      (fun i => SignedSeed.fullCenterCyclePhase b i ((SignedSeed.centerColPerm b).symm j)) r_φ
      (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i ((SignedSeed.centerColPerm b).symm j)) h

/-- Every actual complex Hadamard source `H` in the closed nine-phase signed-seed ball of radius
`1/32` has all six row/column-permuted normalized columns inside `MUB6Global.InBall` of
cycle-phase radius `1/36` around the six columns of `SignedSeed.canonicalCenter`. -/
theorem actual_source_permuted_columns_in_canonical_cycle_ball
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b : Fin 2 → Fin 2 → Bool, SignedSeed.goodSigns b = true ∧
      ∀ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
          (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36)
          (permuteState (SignedSeed.centerRowPerm b)
            (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard H i
              ((SignedSeed.centerColPerm b).symm j))) := by
  obtain ⟨b, hgood, hcols⟩ :=
    SignedSeed.actual_source_columns_in_cycle_ball H s
      hFlat hColumn hRow hEnergy hE hB hC
  exact ⟨b, hgood, fun j =>
    inBall_fullCenterCyclePhase_imp_canonicalCyclePhase b (1 / 36) H j
      (hcols ((SignedSeed.centerColPerm b).symm j))⟩

/-- **Signed-Seed Canonical Cycle-Ball & Candidate Same-Input Bridge**:
for any complete four-MUB family `b : Fin 4 → Basis6` whose deterministic dephased matrix
`H := dephasedFourBasisHadamard b` lies in the closed nine-phase signed-seed ball
`∑ k, s k^2 ≤ (1/32)^2`, permuting the extracted `QState (Fin 6)` family by
`SignedSeed.centerRowPerm b_sign` yields a four-MUB family `B_can` on the **exact same `b_sign`**
whose second-basis vectors lie in `InBall (canonicalCyclePhase · j) (1/36)` and whose third- and
fourth-basis vectors satisfy `CenterPerturbedCandidate SignedSeed.canonicalCenter (1/6)`. -/
theorem four_basis_signed_seed_canonical_cycle_ball_bridge
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ j : Fin 6,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
            (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36)
            (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
            (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) := by
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨hCol, hRow, hFlat, _hR0, _hC0, ⟨B, hFam, _hB0, hB1, hCan⟩⟩
  obtain ⟨b_sign, φ, hgood, _hunit, _hDSq, _hFullSq, hFull, _hφ, hPhase,
      hSumSq, _hSqrt36, _hSqrt100⟩ :=
    SignedSeed.actual_source_grid_free_full_matrix_with_cycles_phase
      (dephasedFourBasisHadamard b) s hFlat hCol hRow hEnergy hE hB hC
  let B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6) :=
    fun r j => permuteState (SignedSeed.centerRowPerm b_sign) (B r j)
  refine ⟨b_sign, hgood, ⟨B_can,
    isFamily_permuteState (SignedSeed.centerRowPerm b_sign) B hFam,
    fun j => ?_, fun p => ?_⟩⟩
  · dsimp only [B_can]
    rw [hB1 ((SignedSeed.centerColPerm b_sign).symm j)]
    exact inBall_fullCenterCyclePhase_imp_canonicalCyclePhase
      b_sign (1 / 36) (dephasedFourBasisHadamard b) j
      (SignedSeed.normalizeHadamard_column_inBall b_sign hgood
        (dephasedFourBasisHadamard b) φ (1 / 36) hPhase hSumSq.le
        ((SignedSeed.centerColPerm b_sign).symm j))
  · exact centerPerturbedCandidate_fullCenter_imp_canonicalCenter
      b_sign hgood (1 / 6) (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)
      (commonCandidate_imp_centerPerturbedCandidate
        (dephasedFourBasisHadamard b) (SignedSeed.fullCenter b_sign) (1 / 6)
        hFull.le (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) (hCan p))

/-! ## §5. Stage C Pair-Ball Overlap Perturbation & Edge-Exclusion Soundness -/

/-- Exact Hermitian inner product between two Stage C cycle vectors `cycleVector u`
and `cycleVector w` at arbitrary cycle-phase centers `u, w : Phase6`. -/
theorem cycle_inner_two_centers
    (u w : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector u)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector w) =
      (1 / 6 : ℂ) * ∑ j : Fin 6,
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (w j - u j)) := by
  simpa only [zero_add] using QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycle_inner 0 u w

/-- Cauchy–Schwarz L1-to-L2 bound on `Phase6`: if `∑ j, x j^2 ≤ s^2` with `0 ≤ s`,
then `∑ j, |x j| ≤ √6 * s`. -/
theorem phase6_l1_le_sqrt6_mul
    (x : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ℝ)
    (hs : 0 ≤ s) (hx : (∑ j : Fin 6, x j ^ 2) ≤ s ^ 2) :
    (∑ j : Fin 6, |x j|) ≤ Real.sqrt 6 * s := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 6 => |x j|) (fun _ : Fin 6 => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, sq_abs] at hcs
  have hsq : (∑ j : Fin 6, |x j|) ^ 2 ≤ (Real.sqrt 6 * s) ^ 2 := by
    calc
      (∑ j : Fin 6, |x j|) ^ 2 ≤ (∑ j : Fin 6, x j ^ 2) * 6 := hcs
      _ ≤ s ^ 2 * 6 := mul_le_mul_of_nonneg_right hx (by norm_num)
      _ = (Real.sqrt 6) ^ 2 * s ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
      _ = (Real.sqrt 6 * s) ^ 2 := by ring
  have hsum_nonneg : 0 ≤ ∑ j : Fin 6, |x j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (x j))
  exact (sq_le_sq₀ hsum_nonneg (mul_nonneg (Real.sqrt_nonneg 6) hs)).mp hsq

/-- Perturbation bound for the Hermitian inner product of two Stage C cycle vectors:
if `∑ j, xa j^2 ≤ sa^2` and `∑ j, xc j^2 ≤ sc^2` with `0 ≤ sa`, `0 ≤ sc`, then
`‖⟨cycleVector (va + xa), cycleVector (vc + xc)⟩ - ⟨cycleVector va, cycleVector vc⟩‖ ≤ (2π / √6) * (sa + sc)`. -/
theorem cycleVector_inner_perturbation_le
    (va vc xa xc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ)
    (hsa : 0 ≤ sa) (hsc : 0 ≤ sc)
    (hxa : (∑ j : Fin 6, xa j ^ 2) ≤ sa ^ 2)
    (hxc : (∑ j : Fin 6, xc j ^ 2) ≤ sc ^ 2) :
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (va + xa))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (vc + xc)) -
      QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ ≤
      (2 * Real.pi / Real.sqrt 6) * (sa + sc) := by
  rw [cycle_inner_two_centers (va + xa) (vc + xc), cycle_inner_two_centers va vc,
    ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hnorm_six : ‖(1 / 6 : ℂ)‖ = (1 / 6 : ℝ) := by norm_num
  rw [hnorm_six]
  have heach (j : Fin 6) :
      ‖QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((vc + xc) j - (va + xa) j)) -
        QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (vc j - va j))‖ ≤
        2 * Real.pi * (|xa j| + |xc j|) := by
    have hdist := QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase_distance
      (2 * Real.pi * ((vc + xc) j - (va + xa) j))
      (2 * Real.pi * (vc j - va j))
    have harg :
        2 * Real.pi * ((vc + xc) j - (va + xa) j) - 2 * Real.pi * (vc j - va j) =
          (2 * Real.pi) * (xc j - xa j) := by
      simp only [Pi.add_apply]
      ring
    rw [harg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdist
    have htri := abs_sub_le (xc j) 0 (xa j)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    exact hdist.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsum :
      ‖∑ j : Fin 6,
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((vc + xc) j - (va + xa) j)) -
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (vc j - va j)))‖ ≤
        2 * Real.pi * ((∑ j : Fin 6, |xa j|) + (∑ j : Fin 6, |xc j|)) := by
    calc
      ‖∑ j : Fin 6,
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((vc + xc) j - (va + xa) j)) -
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (vc j - va j)))‖ ≤
          ∑ j : Fin 6,
            ‖QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((vc + xc) j - (va + xa) j)) -
              QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (vc j - va j))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin 6, 2 * Real.pi * (|xa j| + |xc j|) :=
        Finset.sum_le_sum (fun j _ => heach j)
      _ = 2 * Real.pi * ((∑ j : Fin 6, |xa j|) + (∑ j : Fin 6, |xc j|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hl1 :
      (∑ j : Fin 6, |xa j|) + (∑ j : Fin 6, |xc j|) ≤ Real.sqrt 6 * (sa + sc) := by
    have hla := phase6_l1_le_sqrt6_mul xa sa hsa hxa
    have hlc := phase6_l1_le_sqrt6_mul xc sc hsc hxc
    linarith
  have hsqrt6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt6_div : (1 / 6 : ℝ) * Real.sqrt 6 = 1 / Real.sqrt 6 := by
    rw [eq_div_iff hsqrt6_ne]
    calc
      (1 / 6 : ℝ) * Real.sqrt 6 * Real.sqrt 6 = (1 / 6 : ℝ) * (Real.sqrt 6) ^ 2 := by ring
      _ = (1 / 6 : ℝ) * 6 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      _ = 1 := by norm_num
  calc
    (1 / 6 : ℝ) *
        ‖∑ j : Fin 6,
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * ((vc + xc) j - (va + xa) j)) -
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase (2 * Real.pi * (vc j - va j)))‖ ≤
        (1 / 6 : ℝ) * (2 * Real.pi * ((∑ j : Fin 6, |xa j|) + (∑ j : Fin 6, |xc j|))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (1 / 6 : ℝ) * (2 * Real.pi * (Real.sqrt 6 * (sa + sc))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl1 (by positivity))
        (by norm_num)
    _ = 2 * Real.pi * ((1 / 6 : ℝ) * Real.sqrt 6) * (sa + sc) := by ring
    _ = 2 * Real.pi * (1 / Real.sqrt 6) * (sa + sc) := by rw [hsqrt6_div]
    _ = (2 * Real.pi / Real.sqrt 6) * (sa + sc) := by ring

/-- **Stage C Pair-Ball Overlap Perturbation Bound**:
for any two states `ψ ∈ InBall va sa` and `φ ∈ InBall vc sc` with `0 ≤ sa`, `0 ≤ sc`,
the overlap magnitude `‖Inner ψ φ‖` differs from the center overlap magnitude
`‖Inner (cycleVector va) (cycleVector vc)‖` by at most `(2π / √6) * (sa + sc)`. -/
theorem inBall_pair_inner_norm_diff_le
    (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ)
    (hsa : 0 ≤ sa) (hsc : 0 ≤ sc)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ‖ -
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖| ≤
      (2 * Real.pi / Real.sqrt 6) * (sa + sc) := by
  obtain ⟨xa, ca, _hza, hxa, hca, rfl⟩ := hψ
  obtain ⟨xc, cc, _hzc, hxc, hcc, rfl⟩ := hφ
  have hnorm :
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (fun i => ca * QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (va + xa) i)
          (fun i => cc * QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (vc + xc) i)‖ =
        ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (va + xa))
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (vc + xc))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.inner_rephase, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_conj, hca, hcc, one_mul, one_mul]
  rw [hnorm]
  exact (abs_norm_sub_norm_le _ _).trans
    (cycleVector_inner_perturbation_le va vc xa xc sa sc hsa hsc hxa hxc)

/-- **Stage C Orthogonality-Edge (`O`-Edge) Exclusion Soundness**:
if `(2π / √6) * (sa + sc) < ‖⟨cycleVector va, cycleVector vc⟩‖`, then no state `ψ ∈ InBall va sa`
can be orthogonal to any state `φ ∈ InBall vc sc` (`Inner ψ φ ≠ 0`). -/
theorem inBall_pair_inner_ne_zero
    (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ)
    (hsa : 0 ≤ sa) (hsc : 0 ≤ sc)
    (hgap : (2 * Real.pi / Real.sqrt 6) * (sa + sc) <
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ ≠ 0 := by
  intro horth
  have hdiff := inBall_pair_inner_norm_diff_le va vc sa sc hsa hsc ψ φ hψ hφ
  rw [horth, norm_zero] at hdiff
  have hlow := (abs_le.mp hdiff).1
  linarith

/-- **Stage C Unbiasedness-Edge (`U`-Edge) Exclusion Soundness**:
if `(2π / √6) * (sa + sc) < |‖⟨cycleVector va, cycleVector vc⟩‖ - sixthAmplitude|`, then no
state `ψ ∈ InBall va sa` can be mutually unbiased to any state `φ ∈ InBall vc sc`
(`Complex.normSq (Inner ψ φ) ≠ 1 / 6`). -/
theorem inBall_pair_inner_normSq_ne_one_div_six
    (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sa sc : ℝ)
    (hsa : 0 ≤ sa) (hsc : 0 ≤ sc)
    (hgap : (2 * Real.pi / Real.sqrt 6) * (sa + sc) <
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude|)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall va sa ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc φ) :
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 := by
  intro hunb
  have hnorm_eq : ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ‖ = QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    apply (sq_eq_sq₀ (norm_nonneg _) QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos.le).mp
    rw [← Complex.normSq_eq_norm_sq, hunb, QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_sq]
  have hdiff := inBall_pair_inner_norm_diff_le va vc sa sc hsa hsc ψ φ hψ hφ
  rw [hnorm_eq, abs_sub_comm] at hdiff
  linarith

/-- Every Stage C cycle vector `cycleVector v` has unit self-inner product. -/
theorem cycleVector_inner_self
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) = 1 := by
  rw [cycle_inner_two_centers]
  simp [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.phase]

/-- At the proved signed-seed column cycle radius `sa = sc = 1 / 36`, the pair-ball overlap
perturbation `(2π / √6) * (1 / 36 + 1 / 36)` is strictly below `1 - sixthAmplitude`. -/
theorem pair_ball_overlap_budget_at_one_div_36 :
    (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) <
      1 - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
  have hsqrt6_gt_two : (2 : ℝ) < Real.sqrt 6 := by
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg 6)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hsixth_lt_half : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude < 1 / 2 := by
    have hmul : QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * 2 <
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * Real.sqrt 6 :=
      mul_lt_mul_of_pos_left hsqrt6_gt_two QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos
    rw [sixthAmplitude_mul_sqrt6] at hmul
    linarith
  have hdiv_lt_four : 2 * Real.pi / Real.sqrt 6 < 4 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.pi_pos, Real.pi_lt_four, hsqrt6_gt_two]
  linarith

/-- Non-vacuous specialization of `inBall_pair_inner_ne_zero` and
`inBall_pair_inner_normSq_ne_one_div_six` at `sa = sc = 1 / 36`: any two states in the same
`1 / 36` cycle ball satisfy both `Inner ψ φ ≠ 0` and `Complex.normSq (Inner ψ φ) ≠ 1 / 6`. -/
theorem inBall_one_div_36_same_center_ne_zero_and_ne_one_div_six
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v (1 / 36) ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v (1 / 36) φ) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ ≠ 0 ∧
      Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 := by
  have hnorm1 :
      ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v)
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v)‖ = 1 := by
    rw [cycleVector_inner_self, norm_one]
  have hbudget := pair_ball_overlap_budget_at_one_div_36
  have hsixth_pos := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos
  have hpos : 0 < (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) := by
    positivity
  refine ⟨inBall_pair_inner_ne_zero v v (1 / 36) (1 / 36)
      (by norm_num) (by norm_num) ?_ ψ φ hψ hφ,
    inBall_pair_inner_normSq_ne_one_div_six v v (1 / 36) (1 / 36)
      (by norm_num) (by norm_num) ?_ ψ φ hψ hφ⟩
  · rw [hnorm1]
    linarith
  · rw [hnorm1, abs_of_pos (by linarith)]
    exact hbudget

/-- Every normalized column of `SignedSeed.canonicalCenter` is the exact `cycleVector`
of its column cycle-phase profile `fun i => SignedSeed.canonicalCyclePhase i j`. -/
theorem normalizeHadamard_canonicalCenter_eq_cycleVector (j : Fin 6) :
    (fun i => QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard SignedSeed.canonicalCenter i j) =
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (fun i => SignedSeed.canonicalCyclePhase i j) := by
  funext i
  simp only [QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard, Matrix.smul_apply, smul_eq_mul,
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector, SignedSeed.canonicalCenter_eq_phase i j]

/-- Distinct columns `j ≠ k` of `SignedSeed.canonicalCenter` have orthogonal cycle vectors. -/
theorem canonicalCyclePhase_column_inner_eq_zero
    (j k : Fin 6) (hjk : j ≠ k) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => SignedSeed.canonicalCyclePhase i j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fun i => SignedSeed.canonicalCyclePhase i k)) =
      0 := by
  rw [← normalizeHadamard_canonicalCenter_eq_cycleVector j,
    ← normalizeHadamard_canonicalCenter_eq_cycleVector k,
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.inner_matrixColumns,
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard_relative_apply,
    SignedSeed.canonicalCenter_column_gram]
  simp [Matrix.one_apply_ne hjk]

/-- At `sa = sc = 1 / 36`, the pair-ball overlap perturbation `(2π / √6) * (1 / 36 + 1 / 36)`
is strictly below `sixthAmplitude = 1 / √6`. -/
theorem pair_ball_overlap_budget_lt_sixthAmplitude_at_one_div_36 :
    (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) <
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
  have hsqrt6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsixth_eq : 1 / Real.sqrt 6 = QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    rw [div_eq_iff (ne_of_gt hsqrt6_pos)]
    exact sixthAmplitude_mul_sqrt6.symm
  have hrewrite :
      (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) =
        (Real.pi / 9) * QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    calc
      (2 * Real.pi / Real.sqrt 6) * ((1 / 36 : ℝ) + (1 / 36 : ℝ)) =
          (Real.pi / 9) * (1 / Real.sqrt 6) := by ring
      _ = (Real.pi / 9) * QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by rw [hsixth_eq]
  rw [hrewrite]
  have hsixth_pos := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos
  nlinarith [Real.pi_lt_four]

/-- Non-vacuous distinct-center specialization of `inBall_pair_inner_normSq_ne_one_div_six`:
for any two distinct columns `j ≠ k` of `SignedSeed.canonicalCenter`, no state in the `1 / 36`
cycle ball around column `j` can be mutually unbiased to any state in the `1 / 36` cycle ball
around column `k`. -/
theorem inBall_one_div_36_distinct_canonical_columns_normSq_ne_one_div_six
    (j k : Fin 6) (hjk : j ≠ k)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.canonicalCyclePhase i j) (1 / 36) ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
      (fun i => SignedSeed.canonicalCyclePhase i k) (1 / 36) φ) :
    Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) ≠ (1 : ℝ) / 6 := by
  apply inBall_pair_inner_normSq_ne_one_div_six
    (fun i => SignedSeed.canonicalCyclePhase i j)
    (fun i => SignedSeed.canonicalCyclePhase i k)
    (1 / 36) (1 / 36) (by norm_num) (by norm_num) ?_ ψ φ hψ hφ
  rw [canonicalCyclePhase_column_inner_eq_zero j k hjk, norm_zero, zero_sub, abs_neg,
    abs_of_pos QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos]
  exact pair_ball_overlap_budget_lt_sixthAmplitude_at_one_div_36

/-! ## §6. Analytic Stage C Center-Ball Compatibility Graphs & Canonical Column Classification -/

/-- Analytic Stage C orthogonality compatibility graph (`O`-graph) induced by center cycle vectors
`v` and radii `s`: an edge `(a, c)` is retained iff the center overlap magnitude is at most the
worst-case pair-ball perturbation `(2π / √6) * (s a + s c)`. -/
def ballPairOrthogonalGraph {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι) : Prop :=
  ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (v a))
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (v c))‖ ≤
    (2 * Real.pi / Real.sqrt 6) * (s a + s c)

/-- Analytic Stage C unbiasedness compatibility graph (`U`-graph) induced by center cycle vectors
`v` and radii `s`: an edge `(a, c)` is retained iff the center overlap magnitude lies within
`(2π / √6) * (s a + s c)` of `sixthAmplitude = 1 / √6`. -/
def ballPairUnbiasedGraph {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι) : Prop :=
  |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (v a))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (v c))‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    (2 * Real.pi / Real.sqrt 6) * (s a + s c)

/-- Soundness of `ballPairOrthogonalGraph`: any orthogonal pair `ψ ∈ InBall (v a) (s a)` and
`φ ∈ InBall (v c) (s c)` with `0 ≤ s a`, `0 ≤ s c` forces `ballPairOrthogonalGraph v s a c`. -/
theorem ballPairOrthogonalGraph_sound {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (a c : ι) (hsa : 0 ≤ s a) (hsc : 0 ≤ s c)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ)
    (horth : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ = 0) :
    ballPairOrthogonalGraph v s a c := by
  by_contra hnot
  rw [ballPairOrthogonalGraph, not_le] at hnot
  exact inBall_pair_inner_ne_zero (v a) (v c) (s a) (s c) hsa hsc hnot ψ φ hψ hφ horth

/-- Soundness of `ballPairUnbiasedGraph`: any mutually unbiased pair `ψ ∈ InBall (v a) (s a)` and
`φ ∈ InBall (v c) (s c)` with `0 ≤ s a`, `0 ≤ s c` forces `ballPairUnbiasedGraph v s a c`. -/
theorem ballPairUnbiasedGraph_sound {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (a c : ι) (hsa : 0 ≤ s a) (hsc : 0 ≤ s c)
    (ψ φ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ)
    (hφ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v c) (s c) φ)
    (hunb : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner ψ φ) = (1 : ℝ) / 6) :
    ballPairUnbiasedGraph v s a c := by
  by_contra hnot
  rw [ballPairUnbiasedGraph, not_le] at hnot
  exact inBall_pair_inner_normSq_ne_one_div_six (v a) (v c) (s a) (s c) hsa hsc hnot ψ φ hψ hφ hunb

/-- **Analytic Center-Ball Stage C Exclusion Consumer**: eliminates the abstract compatibility
graphs `O`, `U` and edge-retention hypotheses `hO`, `hU` from
`no_complete_four_bases_of_center_ball_graphs` using `ballPairOrthogonalGraph` and
`ballPairUnbiasedGraph`. -/
theorem no_complete_four_bases_of_analytic_center_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (H0 : Matrix (Fin 6) (Fin 6) ℂ) (r_H : ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (dephasedFourBasisHadamard b - H0) ≤ r_H)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ)
    (hs : ∀ a, 0 ≤ s a ∧ s a < 1 / 10)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph v s) (ballPairUnbiasedGraph v s))
    (hcover : ∀ ψ, CenterPerturbedCandidate H0 r_H ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s a) ψ) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_center_ball_graphs b H0 r_H hFrob v s hs
    (ballPairOrthogonalGraph v s) (ballPairUnbiasedGraph v s) hno
    (fun a c ψ φ _hψ _hφ ha hc horth =>
      ballPairOrthogonalGraph_sound v s a c (hs a).1 (hs c).1 ψ φ ha hc horth)
    (fun a c ψ φ _hψ _hφ ha hc hunb =>
      ballPairUnbiasedGraph_sound v s a c (hs a).1 (hs c).1 ψ φ ha hc hunb)
    hcover

/-- **Single-Center Signed-Seed Analytic Stage C Exclusion Consumer**: eliminates the abstract
compatibility graphs `O`, `U` and edge-retention hypotheses `hO`, `hU` from
`no_complete_four_bases_of_signed_seed_canonical_ball_graphs`. -/
theorem no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs : ∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph v s_ball) (ballPairUnbiasedGraph v s_ball))
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_signed_seed_canonical_ball_graphs
    b s_seed hEnergy hE hB hC v s_ball hs
    (ballPairOrthogonalGraph v s_ball) (ballPairUnbiasedGraph v s_ball) hno
    (fun a c ψ φ _hψ _hφ ha hc horth =>
      ballPairOrthogonalGraph_sound v s_ball a c (hs a).1 (hs c).1 ψ φ ha hc horth)
    (fun a c ψ φ _hψ _hφ ha hc hunb =>
      ballPairUnbiasedGraph_sound v s_ball a c (hs a).1 (hs c).1 ψ φ ha hc hunb)
    hcover

/-- The `j`-th column cycle-phase profile of `SignedSeed.canonicalCenter` as a `Phase6` vector. -/
noncomputable def canonicalColumnPhase (j : Fin 6) : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
  fun i => SignedSeed.canonicalCyclePhase i j

/-- Uniform Stage C cycle-ball radius `1 / 36` on the six canonical columns. -/
noncomputable def canonicalColumnRadius : Fin 6 → ℝ :=
  fun _ => 1 / 36

/-- Complete classification of the `6 × 6` canonical column orthogonality compatibility graph
at radius `1 / 36`: `ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius j k`
holds if and only if `j ≠ k` (the off-diagonal complete graph `K_6`). -/
theorem ballPairOrthogonalGraph_canonicalColumnPhase_iff (j k : Fin 6) :
    ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius j k ↔ j ≠ k := by
  constructor
  · intro h hjk
    subst hjk
    unfold ballPairOrthogonalGraph canonicalColumnRadius at h
    rw [cycleVector_inner_self, norm_one] at h
    have hbudget := pair_ball_overlap_budget_at_one_div_36
    have hsixth_pos := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos
    linarith
  · intro hjk
    unfold ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius
    rw [canonicalCyclePhase_column_inner_eq_zero j k hjk, norm_zero]
    positivity

/-- Complete classification of the `6 × 6` canonical column unbiasedness compatibility graph
at radius `1 / 36`: `ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k`
is false for all `36` pairs `(j, k)` (empty graph). -/
theorem not_ballPairUnbiasedGraph_canonicalColumnPhase (j k : Fin 6) :
    ¬ ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k := by
  intro h
  unfold ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius at h
  by_cases hjk : j = k
  · subst hjk
    rw [cycleVector_inner_self, norm_one] at h
    linarith [le_abs_self (1 - QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude),
      pair_ball_overlap_budget_at_one_div_36]
  · rw [canonicalCyclePhase_column_inner_eq_zero j k hjk, norm_zero, zero_sub, abs_neg] at h
    linarith [le_abs_self QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude,
      pair_ball_overlap_budget_lt_sixthAmplitude_at_one_div_36]

/-- The six canonical column balls at radius `1 / 36` do not admit a `TwoSixPattern` under
their analytic compatibility graphs. -/
theorem not_twoSixPattern_canonicalColumnPhase :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius)
      (ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius) := by
  rintro ⟨label, _hO, hU⟩
  exact not_ballPairUnbiasedGraph_canonicalColumnPhase (label (0, 0)) (label (1, 0)) (hU 0 0)

/-- The `j`-th column cycle-phase profile of `SignedSeed.fullCenter b` as a `Phase6` vector. -/
noncomputable def fullCenterColumnPhase
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6) : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6 :=
  fun i => SignedSeed.fullCenterCyclePhase b i j

/-- Permuting the `j`-th column cycle-phase profile of `SignedSeed.fullCenter b` by
`SignedSeed.centerRowPerm b` yields the `SignedSeed.centerColPerm b j`-th canonical column
cycle-phase profile. -/
theorem permutePhase6_fullCenterColumnPhase
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6) :
    permutePhase6 (SignedSeed.centerRowPerm b) (fullCenterColumnPhase b j) =
      canonicalColumnPhase (SignedSeed.centerColPerm b j) := by
  funext i
  simp only [permutePhase6, fullCenterColumnPhase, canonicalColumnPhase,
    SignedSeed.fullCenterCyclePhase, Equiv.apply_symm_apply]

/-- Exact complex inner-product invariance reducing any pair of column cycle vectors of
`SignedSeed.fullCenter b` to the corresponding `SignedSeed.centerColPerm b`-reindexed columns
of `SignedSeed.canonicalCenter`. -/
theorem cycleVector_fullCenterColumnPhase_inner_eq
    (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b k)) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b j)))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b k))) := by
  rw [← inner_permuteState (SignedSeed.centerRowPerm b),
    permuteState_cycleVector, permuteState_cycleVector,
    permutePhase6_fullCenterColumnPhase, permutePhase6_fullCenterColumnPhase]

/-- Complete classification of the `6 × 6` column orthogonality compatibility graph at radius
`1 / 36` for every signed center `b`: `ballPairOrthogonalGraph (fullCenterColumnPhase b)
canonicalColumnRadius j k` holds iff `j ≠ k` (the off-diagonal complete graph `K_6`). -/
theorem ballPairOrthogonalGraph_fullCenterColumnPhase_iff
    (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) :
    ballPairOrthogonalGraph (fullCenterColumnPhase b) canonicalColumnRadius j k ↔ j ≠ k := by
  have heq :
      ballPairOrthogonalGraph (fullCenterColumnPhase b) canonicalColumnRadius j k ↔
        ballPairOrthogonalGraph canonicalColumnPhase canonicalColumnRadius
          (SignedSeed.centerColPerm b j) (SignedSeed.centerColPerm b k) := by
    unfold ballPairOrthogonalGraph canonicalColumnRadius
    rw [cycleVector_fullCenterColumnPhase_inner_eq]
  rw [heq, ballPairOrthogonalGraph_canonicalColumnPhase_iff,
    (SignedSeed.centerColPerm b).injective.ne_iff]

/-- Complete classification of the `6 × 6` column unbiasedness compatibility graph at radius
`1 / 36` for every signed center `b`: `ballPairUnbiasedGraph (fullCenterColumnPhase b)
canonicalColumnRadius j k` is false for all `36` pairs `(j, k)`. -/
theorem not_ballPairUnbiasedGraph_fullCenterColumnPhase
    (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) :
    ¬ ballPairUnbiasedGraph (fullCenterColumnPhase b) canonicalColumnRadius j k := by
  intro h
  unfold ballPairUnbiasedGraph canonicalColumnRadius at h
  rw [cycleVector_fullCenterColumnPhase_inner_eq] at h
  exact not_ballPairUnbiasedGraph_canonicalColumnPhase
    (SignedSeed.centerColPerm b j) (SignedSeed.centerColPerm b k) h

/-- For every signed center `b`, the six column balls of `SignedSeed.fullCenter b` at radius
`1 / 36` exclude `TwoSixPattern` under their analytic compatibility graphs. -/
theorem not_twoSixPattern_fullCenterColumnPhase
    (b : Fin 2 → Fin 2 → Bool) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph (fullCenterColumnPhase b) canonicalColumnRadius)
      (ballPairUnbiasedGraph (fullCenterColumnPhase b) canonicalColumnRadius) := by
  rintro ⟨label, _hO, hU⟩
  exact not_ballPairUnbiasedGraph_fullCenterColumnPhase b (label (0, 0)) (label (1, 0)) (hU 0 0)

/-! ## §7. Candidate-to-Cycle-Ball Center Overlap Transport -/

/-- Every Stage C center vector `cycleVector v` lies in its own cycle ball of radius `0`. -/
theorem cycleVector_mem_inBall_zero
    (v : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall v 0
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector v) := by
  refine ⟨0, 1, by simp, by simp, Complex.normSq_one, ?_⟩
  funext i
  simp

/-- **Frobenius-to-Cycle-Ball Center Overlap Transport**: if a state `ψ` satisfies both
`CenterPerturbedCandidate SignedSeed.canonicalCenter r_H ψ` and `InBall vc sc ψ` (`0 ≤ sc`),
then for every canonical column `j : Fin 6`, the center overlap magnitude
`‖⟨cycleVector (canonicalColumnPhase j), cycleVector vc⟩‖` lies within
`sixthAmplitude * r_H + (2π / √6) * sc` of `sixthAmplitude`. -/
theorem centerPerturbedCandidate_inBall_center_overlap_bound
    (r_H : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (hsc : 0 ≤ sc) (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter r_H ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ) (j : Fin 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
        (2 * Real.pi / Real.sqrt 6) * sc := by
  have h1 :
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j)) ψ‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H := by
    unfold canonicalColumnPhase
    rw [← normalizeHadamard_canonicalCenter_eq_cycleVector j]
    exact (hCan.2 j).1
  have h2 := inBall_pair_inner_norm_diff_le (canonicalColumnPhase j) vc 0 sc
    le_rfl hsc
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j)) ψ
    (cycleVector_mem_inBall_zero (canonicalColumnPhase j)) hψ
  rw [zero_add, abs_sub_comm] at h2
  have htri := abs_sub_le
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j)) ψ‖
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude
  linarith

/-- **Column-Cycle-Ball-to-Candidate Center Overlap Transport**: if a second-basis column state
`col_j ∈ InBall (canonicalColumnPhase j) s_col` (`0 ≤ s_col`) is mutually unbiased to a candidate
state `ψ ∈ InBall vc sc` (`0 ≤ sc`), then the center overlap magnitude
`‖⟨cycleVector (canonicalColumnPhase j), cycleVector vc⟩‖` lies within
`(2π / √6) * (s_col + sc)` of `sixthAmplitude`. -/
theorem canonical_column_ball_candidate_center_overlap_bound
    (j : Fin 6) (s_col : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (hs_col : 0 ≤ s_col) (hsc : 0 ≤ sc)
    (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hcol : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase j) s_col col_j)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ)
    (hunb : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      (2 * Real.pi / Real.sqrt 6) * (s_col + sc) := by
  by_contra hnot
  exact inBall_pair_inner_normSq_ne_one_div_six
    (canonicalColumnPhase j) vc s_col sc hs_col hsc (not_le.mp hnot) col_j ψ hcol hψ hunb

/-- **All-8-Center Frobenius-to-Cycle-Ball Center Overlap Transport**: for any unitary signed
center `b` (`SignedSeed.goodSigns b = true`), if a state `ψ` satisfies both
`CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ` and `InBall vc sc ψ` (`0 ≤ sc`),
then for every column `j : Fin 6`, the center overlap magnitude
`‖⟨cycleVector (fullCenterColumnPhase b j), cycleVector vc⟩‖` lies within
`sixthAmplitude * r_H + (2π / √6) * sc` of `sixthAmplitude`. -/
theorem fullCenter_perturbedCandidate_inBall_center_overlap_bound
    (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (r_H : ℝ) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (hsc : 0 ≤ sc) (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) r_H ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ) (j : Fin 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
        (2 * Real.pi / Real.sqrt 6) * sc := by
  have h1 :
      |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j)) ψ‖ -
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H := by
    unfold fullCenterColumnPhase
    rw [← SignedSeed.normalizeHadamard_fullCenter_eq_cycleVector b hb j]
    exact (hCan.2 j).1
  have h2 := inBall_pair_inner_norm_diff_le (fullCenterColumnPhase b j) vc 0 sc
    le_rfl hsc
    (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j)) ψ
    (cycleVector_mem_inBall_zero (fullCenterColumnPhase b j)) hψ
  rw [zero_add, abs_sub_comm] at h2
  have htri := abs_sub_le
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖
    ‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j)) ψ‖
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude
  linarith

/-- **All-8-Center Column-Cycle-Ball-to-Candidate Center Overlap Transport**: for any signed
center `b`, if a second-basis column state `col_j ∈ InBall (fullCenterColumnPhase b j) s_col`
(`0 ≤ s_col`) is mutually unbiased to a candidate state `ψ ∈ InBall vc sc` (`0 ≤ sc`), then
the center overlap magnitude `‖⟨cycleVector (fullCenterColumnPhase b j), cycleVector vc⟩‖`
lies within `(2π / √6) * (s_col + sc)` of `sixthAmplitude`. -/
theorem fullCenter_column_ball_candidate_center_overlap_bound
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6) (s_col : ℝ)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (hs_col : 0 ≤ s_col) (hsc : 0 ≤ sc)
    (col_j ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hcol : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b j) s_col col_j)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ)
    (hunb : Complex.normSq (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner col_j ψ) = (1 : ℝ) / 6) :
    |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
        (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
      QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
      (2 * Real.pi / Real.sqrt 6) * (s_col + sc) := by
  by_contra hnot
  exact inBall_pair_inner_normSq_ne_one_div_six
    (fullCenterColumnPhase b j) vc s_col sc hs_col hsc (not_le.mp hnot) col_j ψ hcol hψ hunb

/-- **End-to-End Four-Basis Signed-Seed Column-to-Candidate Center Overlap Obstruction**:
for any complete four-MUB family `b : Fin 4 → Basis6` whose deterministic dephased matrix
`H := dephasedFourBasisHadamard b` lies in the closed nine-phase signed-seed ball
`∑ k, s k^2 ≤ (1/32)^2`, the canonical-permuted four-MUB family `B_can` satisfies: whenever any
third- or fourth-basis candidate vector `B_can (extraIndex p.1) p.2` lies in a Stage C cycle ball
`InBall vc sc` (`0 ≤ sc`), its ball center `cycleVector vc` must simultaneously satisfy both the
`1 / 36` column-cycle-ball overlap bound and the `1 / 6` Frobenius overlap bound against all six
canonical column cycle vectors `cycleVector (canonicalColumnPhase j)`. -/
theorem four_basis_signed_seed_canonical_column_candidate_overlap_bound
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ j : Fin 6,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
            (canonicalColumnPhase j) (1 / 36)
            (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)
            (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) ∧
          ∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
            0 ≤ sc →
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6,
              |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                (2 * Real.pi / Real.sqrt 6) * (1 / 36 + sc) ∧
              |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
                  (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
                QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6) +
                  (2 * Real.pi / Real.sqrt 6) * sc) := by
  obtain ⟨b_sign, hgood, B_can, hFam, hColBall, hCan⟩ :=
    four_basis_signed_seed_canonical_cycle_ball_bridge b hb s hEnergy hE hB hC
  refine ⟨b_sign, hgood, B_can, hFam, hColBall, fun p => ⟨hCan p, fun vc sc hsc hψ j => ?_⟩⟩
  have hne1 : (1 : Fin 4) ≠ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex, Fin.val_one] at hv
    omega
  have hunb :
      Complex.normSq
        (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
          (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))
          (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) = (1 : ℝ) / 6 :=
    hFam.2 1 (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) hne1
      ((SignedSeed.centerColPerm b_sign).symm j) p.2
  exact ⟨canonical_column_ball_candidate_center_overlap_bound j (1 / 36) vc sc
      (by norm_num) hsc
      (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))
      (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)
      (hColBall j) hψ hunb,
    centerPerturbedCandidate_inBall_center_overlap_bound (1 / 6) vc sc hsc
      (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) (hCan p) hψ j⟩

/-- Analytic Stage C `U`-graph compatibility predicate between the `j`-th canonical column ball
`(canonicalColumnPhase j, 1 / 36)` and a candidate cycle ball `(vc, sc)`. -/
def canonicalColumnCandidateUCompatible
    (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) : Prop :=
  |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    (2 * Real.pi / Real.sqrt 6) * (1 / 36 + sc)

/-- Monotonicity of `canonicalColumnCandidateUCompatible` in the candidate ball radius `sc`. -/
theorem canonicalColumnCandidateUCompatible_mono
    (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) {sc sc' : ℝ}
    (hle : sc ≤ sc')
    (h : canonicalColumnCandidateUCompatible j vc sc) :
    canonicalColumnCandidateUCompatible j vc sc' := by
  unfold canonicalColumnCandidateUCompatible at h ⊢
  have hpos : 0 ≤ 2 * Real.pi / Real.sqrt 6 := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hpos)

/-- At `vc = canonicalColumnPhase k` and `sc = 1 / 36`, `canonicalColumnCandidateUCompatible`
coincides with `ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k`. -/
theorem canonicalColumnCandidateUCompatible_canonicalColumnPhase_iff
    (j k : Fin 6) :
    canonicalColumnCandidateUCompatible j (canonicalColumnPhase k) (1 / 36) ↔
      ballPairUnbiasedGraph canonicalColumnPhase canonicalColumnRadius j k :=
  Iff.rfl

/-- No canonical column center `canonicalColumnPhase k` at radius `sc ≤ 1 / 36` is
`U`-compatible with any canonical column ball `(canonicalColumnPhase j, 1 / 36)`. -/
theorem not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le
    (j k : Fin 6) {sc : ℝ} (hsc : sc ≤ 1 / 36) :
    ¬ canonicalColumnCandidateUCompatible j (canonicalColumnPhase k) sc := by
  intro h
  exact not_ballPairUnbiasedGraph_canonicalColumnPhase j k
    (canonicalColumnCandidateUCompatible_mono j (canonicalColumnPhase k) hsc h)

/-- **Analytic `U`-Graph Edge Retention & Canonical-Column Disjointness for Signed-Seed 4-MUBs**:
for any complete four-MUB family `b : Fin 4 → Basis6` whose deterministic dephased matrix
`H := dephasedFourBasisHadamard b` lies in the closed nine-phase signed-seed ball
`∑ k, s k^2 ≤ (1/32)^2`, the canonical-permuted four-MUB family `B_can` satisfies:
1. every candidate cycle ball `(vc, sc)` (`0 ≤ sc`) containing `B_can (extraIndex p.1) p.2`
   satisfies `canonicalColumnCandidateUCompatible j vc sc` simultaneously for all `j : Fin 6`, and
2. consequently, for any `0 ≤ sc` with `sc ≤ 1 / 36` and any `k : Fin 6`, no third- or fourth-basis
   candidate state `B_can (extraIndex p.1) p.2` can lie in `InBall (canonicalColumnPhase k) sc`. -/
theorem four_basis_signed_seed_canonical_column_u_compatible
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B_can : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B_can ∧
        (∀ j : Fin 6,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
            (canonicalColumnPhase j) (1 / 36)
            (B_can 1 ((SignedSeed.centerColPerm b_sign).symm j))) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
            0 ≤ sc →
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6, canonicalColumnCandidateUCompatible j vc sc) ∧
          (∀ (k : Fin 6) (sc : ℝ),
            0 ≤ sc → sc ≤ 1 / 36 →
            ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase k) sc
              (B_can (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) := by
  obtain ⟨b_sign, hgood, B_can, hFam, hColBall, hObs⟩ :=
    four_basis_signed_seed_canonical_column_candidate_overlap_bound
      b hb s hEnergy hE hB hC
  refine ⟨b_sign, hgood, B_can, hFam, hColBall, fun p => ⟨?_, ?_⟩⟩
  · intro vc sc hsc hψ j
    exact ((hObs p).2 vc sc hsc hψ j).1
  · intro k sc hsc0 hsc_le hψ
    exact not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le k k hsc_le
      (((hObs p).2 (canonicalColumnPhase k) sc hsc0 hψ k).1)

/-- Analytic Stage C `U`-compatibility between column `j` of the signed Hadamard center
`SignedSeed.fullCenter b` (at cycle radius `1 / 36`) and an arbitrary candidate cycle ball
`(vc, sc)`. -/
def fullCenterColumnCandidateUCompatible
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) : Prop :=
  |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    (2 * Real.pi / Real.sqrt 6) * (1 / 36 + sc)

/-- Monotonicity of `fullCenterColumnCandidateUCompatible` in the candidate ball radius `sc`. -/
theorem fullCenterColumnCandidateUCompatible_mono
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) {sc sc' : ℝ}
    (hle : sc ≤ sc')
    (h : fullCenterColumnCandidateUCompatible b j vc sc) :
    fullCenterColumnCandidateUCompatible b j vc sc' := by
  unfold fullCenterColumnCandidateUCompatible at h ⊢
  have hpos : 0 ≤ 2 * Real.pi / Real.sqrt 6 := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hpos)

/-- Exact permutation-orbit inner-product identity between column `j` of `fullCenterColumnPhase b`
and an arbitrary candidate phase `vc`. -/
theorem cycleVector_fullCenterColumnPhase_candidate_inner_eq
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (canonicalColumnPhase (SignedSeed.centerColPerm b j)))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector
        (permutePhase6 (SignedSeed.centerRowPerm b) vc)) := by
  rw [← inner_permuteState (SignedSeed.centerRowPerm b),
    permuteState_cycleVector, permuteState_cycleVector,
    permutePhase6_fullCenterColumnPhase]

/-- `fullCenterColumnCandidateUCompatible` for center `b` and column `j` is equivalent under
row/column permutation to `canonicalColumnCandidateUCompatible` for column `centerColPerm b j`
and permuted candidate phase `permutePhase6 (centerRowPerm b) vc`. -/
theorem fullCenterColumnCandidateUCompatible_permutePhase6_iff
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) :
    fullCenterColumnCandidateUCompatible b j vc sc ↔
      canonicalColumnCandidateUCompatible
        (SignedSeed.centerColPerm b j)
        (permutePhase6 (SignedSeed.centerRowPerm b) vc) sc := by
  unfold fullCenterColumnCandidateUCompatible canonicalColumnCandidateUCompatible
  rw [cycleVector_fullCenterColumnPhase_candidate_inner_eq]

/-- When `(vc, sc) = (fullCenterColumnPhase b k, 1 / 36)`, `fullCenterColumnCandidateUCompatible`
coincides with `ballPairUnbiasedGraph (fullCenterColumnPhase b) (fun _ => 1 / 36) j k`. -/
theorem fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_iff
    (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) :
    fullCenterColumnCandidateUCompatible b j (fullCenterColumnPhase b k) (1 / 36) ↔
      ballPairUnbiasedGraph (fullCenterColumnPhase b) (fun _ => 1 / 36) j k := by
  rfl

/-- No signed-center column phase `fullCenterColumnPhase b k` with radius `sc ≤ 1 / 36`
is analytically `U`-compatible with any signed-center column `j` at radius `1 / 36`. -/
theorem not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
    (b : Fin 2 → Fin 2 → Bool) (j k : Fin 6) {sc : ℝ} (hsc : sc ≤ 1 / 36) :
    ¬ fullCenterColumnCandidateUCompatible b j (fullCenterColumnPhase b k) sc := by
  intro h
  exact not_ballPairUnbiasedGraph_fullCenterColumnPhase b j k
    (fullCenterColumnCandidateUCompatible_mono b j (fullCenterColumnPhase b k) hsc h)

/-- End-to-end 8-center Stage C analytic `U`-compatibility and column-ball disjointness
theorem for any 4-basis MUB family in the closed signed-seed ball `∑ s_k^2 ≤ (1/32)^2`:
there exists a good sign vertex `b_sign` such that the dephased basis family `B` has all 6 columns
of basis 1 inside `InBall (fullCenterColumnPhase b_sign j) (1 / 36)`, every candidate ball
`(vc, sc)` containing any 3rd/4th-basis state `B (extraIndex p.1) p.2` is simultaneously
`fullCenterColumnCandidateUCompatible b_sign j vc sc` with all 6 columns `j`, and no
3rd/4th-basis state can lie in `InBall (fullCenterColumnPhase b_sign k) sc` for `0 ≤ sc ≤ 1 / 36`. -/
theorem four_basis_signed_seed_fullCenter_column_u_compatible
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) (s : Fin 9 → ℝ)
    (hEnergy : (∑ k, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    ∃ b_sign : Fin 2 → Fin 2 → Bool,
      SignedSeed.goodSigns b_sign = true ∧
      ∃ B : Fin 4 → Fin 6 → QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6),
        QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.IsFamily B ∧
        (∀ j : Fin 6, B 0 j = QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Ket j) ∧
        (∀ j : Fin 6,
          QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
            (fullCenterColumnPhase b_sign j) (1 / 36) (B 1 j)) ∧
        (∀ p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot,
          (∀ (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ),
            0 ≤ sc →
            QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2) →
            ∀ j : Fin 6, fullCenterColumnCandidateUCompatible b_sign j vc sc) ∧
          (∀ (k : Fin 6) (sc : ℝ),
            0 ≤ sc → sc ≤ 1 / 36 →
            ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b_sign k) sc
              (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))) := by
  rcases four_basis_dephased_same_input_bridge b hb with
    ⟨hCol, hRow, hFlat, _hR0, _hC0, ⟨B, hFam, hB0, hB1, _hCan⟩⟩
  obtain ⟨b_sign, hgood, hcols⟩ :=
    SignedSeed.actual_source_columns_in_cycle_ball
      (dephasedFourBasisHadamard b) s hFlat hCol hRow hEnergy hE hB hC
  have hColBall (j : Fin 6) :
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall
        (fullCenterColumnPhase b_sign j) (1 / 36) (B 1 j) := by
    rw [hB1 j]
    exact hcols j
  have hU (p : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Slot)
      (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) (hsc : 0 ≤ sc)
      (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc
        (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2))
      (j : Fin 6) :
      fullCenterColumnCandidateUCompatible b_sign j vc sc := by
    have hne1 : (1 : Fin 4) ≠ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1 := by
      intro he
      have hv := congrArg Fin.val he
      simp only [QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex, Fin.val_one] at hv
      omega
    have hunb :
        Complex.normSq
          (QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner (B 1 j)
            (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)) = (1 : ℝ) / 6 :=
      hFam.2 1 (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) hne1 j p.2
    exact fullCenter_column_ball_candidate_center_overlap_bound
      b_sign j (1 / 36) vc sc (by norm_num) hsc
      (B 1 j) (B (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.extraIndex p.1) p.2)
      (hColBall j) hψ hunb
  refine ⟨b_sign, hgood, B, hFam, hB0, hColBall, fun p => ⟨hU p, ?_⟩⟩
  intro k sc hsc0 hsc_le hψ
  exact not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le
    b_sign k k hsc_le (hU p (fullCenterColumnPhase b_sign k) sc hsc0 hψ k)

/-! ## §8. Stage C Candidate-Ball Pruning & Filtered Analytic Ball-Graph Exclusion -/

/-- Analytic Stage C Frobenius-perturbed center-overlap compatibility predicate between the `j`-th
canonical column `canonicalColumnPhase j` and a candidate cycle ball `(vc, sc)` at Frobenius
radius `r_H`. -/
def canonicalFrobeniusCandidateCompatible
    (r_H : ℝ) (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) : Prop :=
  |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (canonicalColumnPhase j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
      (2 * Real.pi / Real.sqrt 6) * sc

/-- At Frobenius radius `r_H = 1 / 6`, the center overlap perturbation budget
`sixthAmplitude * (1 / 6)` is strictly tighter than the `1 / 36` column cycle-ball budget
`(2π / √6) * (1 / 36)` because `3 < π`. -/
theorem frobenius_one_div_six_lt_column_ball_one_div_36 :
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * (1 / 6 : ℝ) <
      (2 * Real.pi / Real.sqrt 6) * (1 / 36 : ℝ) := by
  have hsqrt6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsixth_eq : 1 / Real.sqrt 6 = QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    rw [div_eq_iff (ne_of_gt hsqrt6_pos)]
    exact sixthAmplitude_mul_sqrt6.symm
  have hrewrite :
      (2 * Real.pi / Real.sqrt 6) * (1 / 36 : ℝ) =
        (Real.pi / 18) * QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by
    calc
      (2 * Real.pi / Real.sqrt 6) * (1 / 36 : ℝ) =
          (Real.pi / 18) * (1 / Real.sqrt 6) := by ring
      _ = (Real.pi / 18) * QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude := by rw [hsixth_eq]
  rw [hrewrite]
  have hsixth_pos := QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude_pos
  nlinarith [Real.pi_gt_three]

/-- Frobenius candidate compatibility at `r_H = 1 / 6` implies `canonicalColumnCandidateUCompatible`. -/
theorem canonicalFrobeniusCandidateCompatible_imp_uCompatible
    (j : Fin 6) (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (h : canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc) :
    canonicalColumnCandidateUCompatible j vc sc := by
  unfold canonicalFrobeniusCandidateCompatible at h
  unfold canonicalColumnCandidateUCompatible
  have hlt := frobenius_one_div_six_lt_column_ball_one_div_36
  linarith

/-- Any state `ψ` satisfying `CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ` and
lying in `InBall vc sc ψ` (`0 ≤ sc`) forces `(vc, sc)` to satisfy both
`canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc` and
`canonicalColumnCandidateUCompatible j vc sc` for all six canonical columns `j : Fin 6`. -/
theorem centerPerturbedCandidate_inBall_imp_uCompatible
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) (hsc : 0 ≤ sc)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ) (j : Fin 6) :
    canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc ∧
      canonicalColumnCandidateUCompatible j vc sc := by
  have hFrob : canonicalFrobeniusCandidateCompatible (1 / 6) j vc sc :=
    centerPerturbedCandidate_inBall_center_overlap_bound (1 / 6) vc sc hsc ψ hCan hψ j
  exact ⟨hFrob, canonicalFrobeniusCandidateCompatible_imp_uCompatible j vc sc hFrob⟩

/-- No state `ψ` satisfying `CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ`
can lie in any canonical column ball `InBall (canonicalColumnPhase k) sc` of radius `0 ≤ sc ≤ 1 / 36`. -/
theorem centerPerturbedCandidate_not_inBall_canonicalColumnPhase_of_le
    (k : Fin 6) {sc : ℝ} (hsc0 : 0 ≤ sc) (hsc_le : sc ≤ 1 / 36)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (canonicalColumnPhase k) sc ψ := by
  intro hψ
  exact not_canonicalColumnCandidateUCompatible_canonicalColumnPhase_of_le k k hsc_le
    (centerPerturbedCandidate_inBall_imp_uCompatible
      (canonicalColumnPhase k) sc hsc0 ψ hCan hψ k).2

/-- Subtype of candidate ball indices `a : ι` whose cycle balls `(v a, s_ball a)` are
simultaneously `U`-compatible with all six canonical columns `j : Fin 6`. -/
abbrev CanonicalUCompatibleIndex {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) : Type _ :=
  {a : ι // ∀ j : Fin 6, canonicalColumnCandidateUCompatible j (v a) (s_ball a)}

/-- **Stage C Automatic Candidate-Cover Pruning**: any cycle-ball cover `(v, s_ball)` of
`CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)` with `0 ≤ s_ball a` automatically
restricts to a cover indexed by the pruned subtype `CanonicalUCompatibleIndex v s_ball`. -/
theorem centerPerturbedCandidate_cover_pruned_uCompatible
    {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ) :
    ∃ a' : CanonicalUCompatibleIndex v s_ball,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ := by
  obtain ⟨a, ha⟩ := hcover ψ hCan
  exact ⟨⟨a, fun j =>
    (centerPerturbedCandidate_inBall_imp_uCompatible
      (v a) (s_ball a) (hs0 a) ψ hCan ha j).2⟩, ha⟩

/-- **Pruned Single-Center Signed-Seed Analytic Stage C Exclusion Consumer**:
excludes `BasisMUBFamily b` across the entire closed nine-phase signed-seed ball
`∑ k, s_seed k^2 ≤ (1/32)^2` whenever an unpruned cover `(v, s_ball)` of
`CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)` has no `TwoSixPattern` on the
pruned `U`-compatible subtype `CanonicalUCompatibleIndex v s_ball`. -/
theorem no_complete_four_bases_of_signed_seed_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs : ∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10)
    (hno_pruned : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : CanonicalUCompatibleIndex v s_ball => v a'.1)
        (fun a' : CanonicalUCompatibleIndex v s_ball => s_ball a'.1))
      (ballPairUnbiasedGraph
        (fun a' : CanonicalUCompatibleIndex v s_ball => v a'.1)
        (fun a' : CanonicalUCompatibleIndex v s_ball => s_ball a'.1)))
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs
    b s_seed hEnergy hE hB hC
    (fun a' : CanonicalUCompatibleIndex v s_ball => v a'.1)
    (fun a' : CanonicalUCompatibleIndex v s_ball => s_ball a'.1)
    (fun a' => hs a'.1) hno_pruned
    (centerPerturbedCandidate_cover_pruned_uCompatible v s_ball (fun a => (hs a).1) hcover)

/-- Subtype of ball-cover indices `a : ι` whose candidate ball `(v a, s_ball a)` satisfies
the tighter Frobenius overlap-compatibility condition `canonicalFrobeniusCandidateCompatible (1 / 6)`
with every column `j : Fin 6` of `SignedSeed.canonicalCenter`. -/
abbrev CanonicalFrobeniusCompatibleIndex {ι : Type*}
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) : Type _ :=
  {a : ι // ∀ j : Fin 6, canonicalFrobeniusCandidateCompatible (1 / 6) j (v a) (s_ball a)}

/-- Canonical embedding from the Frobenius-compatible subtype into the `U`-compatible subtype. -/
def canonicalFrobeniusCompatibleIndex_to_uCompatible
    {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalFrobeniusCompatibleIndex v s_ball) :
    CanonicalUCompatibleIndex v s_ball :=
  ⟨a'.1, fun j => canonicalFrobeniusCandidateCompatible_imp_uCompatible j (v a'.1) (s_ball a'.1) (a'.2 j)⟩

/-- The canonical embedding `canonicalFrobeniusCompatibleIndex_to_uCompatible` is injective. -/
theorem canonicalFrobeniusCompatibleIndex_to_uCompatible_injective
    {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    Function.Injective (canonicalFrobeniusCompatibleIndex_to_uCompatible v s_ball) := by
  intro a₁ a₂ h
  exact Subtype.ext (congrArg (fun x : CanonicalUCompatibleIndex v s_ball => x.1) h)

/-- Every `CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6)` cover `(v, s_ball)`
with nonnegative radii automatically prunes to the tighter Frobenius-compatible subtype
`CanonicalFrobeniusCompatibleIndex v s_ball`. -/
theorem centerPerturbedCandidate_cover_pruned_frobeniusCompatible
    {ι : Type*} (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ) :
    ∃ a' : CanonicalFrobeniusCompatibleIndex v s_ball,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ := by
  obtain ⟨a, ha⟩ := hcover ψ hCan
  exact ⟨⟨a, fun j =>
    (centerPerturbedCandidate_inBall_imp_uCompatible
      (v a) (s_ball a) (hs0 a) ψ hCan ha j).1⟩, ha⟩

/-- Stage-C exclusion consumer on the closed signed-seed ball that requires `¬ TwoSixPattern`
only on the tighter Frobenius-pruned candidate ball subtype `CanonicalFrobeniusCompatibleIndex v s_ball`. -/
theorem no_complete_four_bases_of_signed_seed_frobenius_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs : ∀ a, 0 ≤ s_ball a ∧ s_ball a < 1 / 10)
    (hno_frob : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => v a'.1)
        (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => s_ball a'.1))
      (ballPairUnbiasedGraph
        (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => v a'.1)
        (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => s_ball a'.1)))
    (hcover : ∀ ψ, CenterPerturbedCandidate SignedSeed.canonicalCenter (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_signed_seed_canonical_analytic_ball_graphs
    b s_seed hEnergy hE hB hC
    (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => v a'.1)
    (fun a' : CanonicalFrobeniusCompatibleIndex v s_ball => s_ball a'.1)
    (fun a' => hs a'.1) hno_frob
    (centerPerturbedCandidate_cover_pruned_frobeniusCompatible v s_ball (fun a => (hs a).1) hcover)

/-- Analytic Frobenius-ball compatibility predicate between column `j` of `SignedSeed.fullCenter b`
at Frobenius radius `r_H` and a Stage C candidate ball `(vc, sc)`. -/
def fullCenterFrobeniusCandidateCompatible
    (b : Fin 2 → Fin 2 → Bool) (r_H : ℝ) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) : Prop :=
  |‖QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (fullCenterColumnPhase b j))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc)‖ -
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude| ≤
    QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.sixthAmplitude * r_H +
      (2 * Real.pi / Real.sqrt 6) * sc

/-- Permutation equivariance of `fullCenterFrobeniusCandidateCompatible` with
`canonicalFrobeniusCandidateCompatible`. -/
theorem fullCenterFrobeniusCandidateCompatible_permutePhase6_iff
    (b : Fin 2 → Fin 2 → Bool) (r_H : ℝ) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) :
    fullCenterFrobeniusCandidateCompatible b r_H j vc sc ↔
      canonicalFrobeniusCandidateCompatible r_H
        (SignedSeed.centerColPerm b j)
        (permutePhase6 (SignedSeed.centerRowPerm b) vc) sc := by
  unfold fullCenterFrobeniusCandidateCompatible canonicalFrobeniusCandidateCompatible
  rw [cycleVector_fullCenterColumnPhase_candidate_inner_eq]

/-- At `r_H = 1 / 6`, `fullCenterFrobeniusCandidateCompatible` strictly implies
`fullCenterColumnCandidateUCompatible`. -/
theorem fullCenterFrobeniusCandidateCompatible_imp_uCompatible
    (b : Fin 2 → Fin 2 → Bool) (j : Fin 6)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ)
    (h : fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc) :
    fullCenterColumnCandidateUCompatible b j vc sc := by
  unfold fullCenterFrobeniusCandidateCompatible at h
  unfold fullCenterColumnCandidateUCompatible
  have hlt := frobenius_one_div_six_lt_column_ball_one_div_36
  linarith

/-- Any state `ψ` satisfying `CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ`
and `InBall vc sc ψ` (`0 ≤ sc`) forces both `fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc`
and `fullCenterColumnCandidateUCompatible b j vc sc` for every column `j : Fin 6`. -/
theorem fullCenter_perturbedCandidate_inBall_imp_uCompatible
    (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (sc : ℝ) (hsc : 0 ≤ sc)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ)
    (hψ : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall vc sc ψ) (j : Fin 6) :
    fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc ∧
      fullCenterColumnCandidateUCompatible b j vc sc := by
  have hFrob : fullCenterFrobeniusCandidateCompatible b (1 / 6) j vc sc :=
    fullCenter_perturbedCandidate_inBall_center_overlap_bound b hb (1 / 6) vc sc hsc ψ hCan hψ j
  exact ⟨hFrob, fullCenterFrobeniusCandidateCompatible_imp_uCompatible b j vc sc hFrob⟩

/-- For any unitary signed center `b` (`goodSigns b = true`), no state satisfying
`CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6)` can lie in `InBall (fullCenterColumnPhase b k) sc`
when `0 ≤ sc ≤ 1 / 36`. -/
theorem fullCenter_perturbedCandidate_not_inBall_fullCenterColumnPhase_of_le
    (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (k : Fin 6) {sc : ℝ} (hsc0 : 0 ≤ sc) (hsc_le : sc ≤ 1 / 36)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ) :
    ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (fullCenterColumnPhase b k) sc ψ := by
  intro hψ
  exact not_fullCenterColumnCandidateUCompatible_fullCenterColumnPhase_of_le b k k hsc_le
    (fullCenter_perturbedCandidate_inBall_imp_uCompatible
      b hb (fullCenterColumnPhase b k) sc hsc0 ψ hCan hψ k).2

/-- Subtype of candidate ball indices `a : ι` whose cycle balls `(v a, s_ball a)` are
simultaneously `U`-compatible with all six columns `j : Fin 6` of `SignedSeed.fullCenter b`
at column cycle radius `1 / 36`. -/
abbrev FullCenterUCompatibleIndex {ι : Type*}
    (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) : Type _ :=
  {a : ι // ∀ j : Fin 6, fullCenterColumnCandidateUCompatible b j (v a) (s_ball a)}

/-- Subtype of candidate ball indices `a : ι` whose cycle balls `(v a, s_ball a)` satisfy
the tighter Frobenius overlap-compatibility predicate `fullCenterFrobeniusCandidateCompatible b (1 / 6)`
with all six columns `j : Fin 6` of `SignedSeed.fullCenter b`. -/
abbrev FullCenterFrobeniusCompatibleIndex {ι : Type*}
    (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) : Type _ :=
  {a : ι // ∀ j : Fin 6, fullCenterFrobeniusCandidateCompatible b (1 / 6) j (v a) (s_ball a)}

/-- Canonical embedding from the 8-center Frobenius-compatible subtype into the 8-center
`U`-compatible subtype. -/
def fullCenterFrobeniusCompatibleIndex_to_uCompatible
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterFrobeniusCompatibleIndex b v s_ball) :
    FullCenterUCompatibleIndex b v s_ball :=
  ⟨a'.1, fun j =>
    fullCenterFrobeniusCandidateCompatible_imp_uCompatible b j (v a'.1) (s_ball a'.1) (a'.2 j)⟩

/-- The canonical embedding `fullCenterFrobeniusCompatibleIndex_to_uCompatible` is injective. -/
theorem fullCenterFrobeniusCompatibleIndex_to_uCompatible_injective
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    Function.Injective (fullCenterFrobeniusCompatibleIndex_to_uCompatible b v s_ball) := by
  intro a₁ a₂ h
  exact Subtype.ext (congrArg (fun x : FullCenterUCompatibleIndex b v s_ball => x.1) h)

/-- Permutation transport from `FullCenterUCompatibleIndex b v s_ball` to
`CanonicalUCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`. -/
def fullCenterUCompatibleIndex_to_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterUCompatibleIndex b v s_ball) :
    CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  ⟨a'.1, fun j => by
    have h := (fullCenterColumnCandidateUCompatible_permutePhase6_iff
      b ((SignedSeed.centerColPerm b).symm j) (v a'.1) (s_ball a'.1)).mp
      (a'.2 ((SignedSeed.centerColPerm b).symm j))
    rwa [Equiv.apply_symm_apply] at h⟩

/-- Inverse permutation transport from
`CanonicalUCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`
back to `FullCenterUCompatibleIndex b v s_ball`. -/
def canonicalUCompatibleIndex_to_fullCenter
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball) :
    FullCenterUCompatibleIndex b v s_ball :=
  ⟨a'.1, fun j =>
    (fullCenterColumnCandidateUCompatible_permutePhase6_iff
      b j (v a'.1) (s_ball a'.1)).mpr
      (a'.2 (SignedSeed.centerColPerm b j))⟩

/-- `canonicalUCompatibleIndex_to_fullCenter` is a left inverse to
`fullCenterUCompatibleIndex_to_canonical`. -/
theorem fullCenterUCompatibleIndex_to_canonical_left_inv
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterUCompatibleIndex b v s_ball) :
    canonicalUCompatibleIndex_to_fullCenter b v s_ball
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a') = a' :=
  Subtype.ext rfl

/-- Permutation transport from `FullCenterFrobeniusCompatibleIndex b v s_ball` to
`CanonicalFrobeniusCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`. -/
def fullCenterFrobeniusCompatibleIndex_to_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterFrobeniusCompatibleIndex b v s_ball) :
    CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball :=
  ⟨a'.1, fun j => by
    have h := (fullCenterFrobeniusCandidateCompatible_permutePhase6_iff
      b (1 / 6) ((SignedSeed.centerColPerm b).symm j) (v a'.1) (s_ball a'.1)).mp
      (a'.2 ((SignedSeed.centerColPerm b).symm j))
    rwa [Equiv.apply_symm_apply] at h⟩

/-- Inverse permutation transport from
`CanonicalFrobeniusCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`
back to `FullCenterFrobeniusCompatibleIndex b v s_ball`. -/
def canonicalFrobeniusCompatibleIndex_to_fullCenter
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball) :
    FullCenterFrobeniusCompatibleIndex b v s_ball :=
  ⟨a'.1, fun j =>
    (fullCenterFrobeniusCandidateCompatible_permutePhase6_iff
      b (1 / 6) j (v a'.1) (s_ball a'.1)).mpr
      (a'.2 (SignedSeed.centerColPerm b j))⟩

/-- `canonicalFrobeniusCompatibleIndex_to_fullCenter` is a left inverse to
`fullCenterFrobeniusCompatibleIndex_to_canonical`. -/
theorem fullCenterFrobeniusCompatibleIndex_to_canonical_left_inv
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : FullCenterFrobeniusCompatibleIndex b v s_ball) :
    canonicalFrobeniusCompatibleIndex_to_fullCenter b v s_ball
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a') = a' :=
  Subtype.ext rfl

/-- **All-8-Center Stage C Automatic `U`-Compatible Candidate-Cover Pruning**: for any unitary
signed center `b` (`goodSigns b = true`), any cycle-ball cover `(v, s_ball)` of
`CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6)` with `0 ≤ s_ball a` automatically
restricts to a cover indexed by `FullCenterUCompatibleIndex b v s_ball`. -/
theorem fullCenter_perturbedCandidate_cover_pruned_uCompatible
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ) :
    ∃ a' : FullCenterUCompatibleIndex b v s_ball,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ := by
  obtain ⟨a, ha⟩ := hcover ψ hCan
  exact ⟨⟨a, fun j =>
    (fullCenter_perturbedCandidate_inBall_imp_uCompatible
      b hb (v a) (s_ball a) (hs0 a) ψ hCan ha j).2⟩, ha⟩

/-- **All-8-Center Stage C Automatic Frobenius-Compatible Candidate-Cover Pruning**: for any
unitary signed center `b` (`goodSigns b = true`), any cycle-ball cover `(v, s_ball)` of
`CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6)` with `0 ≤ s_ball a` automatically
restricts to a cover indexed by the tighter `FullCenterFrobeniusCompatibleIndex b v s_ball`. -/
theorem fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool) (hb : SignedSeed.goodSigns b = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (ψ : QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.QState (Fin 6))
    (hCan : CenterPerturbedCandidate (SignedSeed.fullCenter b) (1 / 6) ψ) :
    ∃ a' : FullCenterFrobeniusCompatibleIndex b v s_ball,
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a'.1) (s_ball a'.1) ψ := by
  obtain ⟨a, ha⟩ := hcover ψ hCan
  exact ⟨⟨a, fun j =>
    (fullCenter_perturbedCandidate_inBall_imp_uCompatible
      b hb (v a) (s_ball a) (hs0 a) ψ hCan ha j).1⟩, ha⟩

/-- `canonicalUCompatibleIndex_to_fullCenter` is a right inverse to
`fullCenterUCompatibleIndex_to_canonical`. -/
theorem fullCenterUCompatibleIndex_to_canonical_right_inv
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalUCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball) :
    fullCenterUCompatibleIndex_to_canonical b v s_ball
      (canonicalUCompatibleIndex_to_fullCenter b v s_ball a') = a' :=
  Subtype.ext rfl

/-- `canonicalFrobeniusCompatibleIndex_to_fullCenter` is a right inverse to
`fullCenterFrobeniusCompatibleIndex_to_canonical`. -/
theorem fullCenterFrobeniusCompatibleIndex_to_canonical_right_inv
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a' : CanonicalFrobeniusCompatibleIndex
      (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball) :
    fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball
      (canonicalFrobeniusCompatibleIndex_to_fullCenter b v s_ball a') = a' :=
  Subtype.ext rfl

/-- Explicit equivalence (`Equiv`) between `FullCenterUCompatibleIndex b v s_ball` and
`CanonicalUCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`. -/
def fullCenterUCompatibleIndex_equiv_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    FullCenterUCompatibleIndex b v s_ball ≃
      CanonicalUCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball where
  toFun := fullCenterUCompatibleIndex_to_canonical b v s_ball
  invFun := canonicalUCompatibleIndex_to_fullCenter b v s_ball
  left_inv := fullCenterUCompatibleIndex_to_canonical_left_inv b v s_ball
  right_inv := fullCenterUCompatibleIndex_to_canonical_right_inv b v s_ball

/-- Explicit equivalence (`Equiv`) between `FullCenterFrobeniusCompatibleIndex b v s_ball` and
`CanonicalFrobeniusCompatibleIndex (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball`. -/
def fullCenterFrobeniusCompatibleIndex_equiv_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    FullCenterFrobeniusCompatibleIndex b v s_ball ≃
      CanonicalFrobeniusCompatibleIndex
        (fun a => permutePhase6 (SignedSeed.centerRowPerm b) (v a)) s_ball where
  toFun := fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball
  invFun := canonicalFrobeniusCompatibleIndex_to_fullCenter b v s_ball
  left_inv := fullCenterFrobeniusCompatibleIndex_to_canonical_left_inv b v s_ball
  right_inv := fullCenterFrobeniusCompatibleIndex_to_canonical_right_inv b v s_ball

/-- **All-8-Center Pruned `U`-Compatible Stage C Exclusion Consumer**: for any unitary signed center
`b0` (`goodSigns b0 = true`) and any four-basis candidate `b` within Frobenius radius `1 / 6` of
`SignedSeed.fullCenter b0`, excluding `TwoSixPattern` on `FullCenterUCompatibleIndex b0 v s_ball`
suffices to exclude `BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_fullCenter_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool) (hb0 : SignedSeed.goodSigns b0 = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hs : ∀ a' : FullCenterUCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : FullCenterUCompatibleIndex b0 v s_ball => v a'.1)
        (fun a' : FullCenterUCompatibleIndex b0 v s_ball => s_ball a'.1))
      (ballPairUnbiasedGraph
        (fun a' : FullCenterUCompatibleIndex b0 v s_ball => v a'.1)
        (fun a' : FullCenterUCompatibleIndex b0 v s_ball => s_ball a'.1))) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_analytic_center_ball_graphs
    b (SignedSeed.fullCenter b0) (1 / 6) hFrob
    (fun a' : FullCenterUCompatibleIndex b0 v s_ball => v a'.1)
    (fun a' : FullCenterUCompatibleIndex b0 v s_ball => s_ball a'.1)
    (fun a' => ⟨hs0 a'.1, hs a'⟩)
    hno
    (fullCenter_perturbedCandidate_cover_pruned_uCompatible b0 hb0 v s_ball hs0 hcover)

/-- **All-8-Center Pruned Frobenius-Compatible Stage C Exclusion Consumer**: for any unitary signed
center `b0` (`goodSigns b0 = true`) and any four-basis candidate `b` within Frobenius radius `1 / 6`
of `SignedSeed.fullCenter b0`, excluding `TwoSixPattern` on the tighter subtype
`FullCenterFrobeniusCompatibleIndex b0 v s_ball` suffices to exclude `BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool) (hb0 : SignedSeed.goodSigns b0 = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hs : ∀ a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (hno : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => v a'.1)
        (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => s_ball a'.1))
      (ballPairUnbiasedGraph
        (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => v a'.1)
        (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => s_ball a'.1))) :
    ¬ BasisMUBFamily b := by
  exact no_complete_four_bases_of_analytic_center_ball_graphs
    b (SignedSeed.fullCenter b0) (1 / 6) hFrob
    (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => v a'.1)
    (fun a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball => s_ball a'.1)
    (fun a' => ⟨hs0 a'.1, hs a'⟩)
    hno
    (fullCenter_perturbedCandidate_cover_pruned_frobeniusCompatible b0 hb0 v s_ball hs0 hcover)

/-- Permuting both cycle-phase vectors by the same permutation `σ` preserves the complex
inner product of their `cycleVector` states. -/
theorem cycleVector_permutePhase6_inner_eq
    (σ : Equiv.Perm (Fin 6))
    (va vc : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) :
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ va))
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector (permutePhase6 σ vc)) =
    QuantumAlgorithm.Concepts.MbqcFlow.FlowDecision.Inner
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector va)
      (QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.cycleVector vc) := by
  rw [← permuteState_cycleVector σ va, ← permuteState_cycleVector σ vc,
    inner_permuteState σ]

/-- The analytic Stage C orthogonality compatibility graph `ballPairOrthogonalGraph` is
invariant under simultaneous coordinate permutation `permutePhase6 σ`. -/
theorem ballPairOrthogonalGraph_permutePhase6_iff
    {ι : Type*} (σ : Equiv.Perm (Fin 6))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι) :
    ballPairOrthogonalGraph (fun i => permutePhase6 σ (v i)) s a c ↔
      ballPairOrthogonalGraph v s a c := by
  unfold ballPairOrthogonalGraph
  rw [cycleVector_permutePhase6_inner_eq]

/-- The analytic Stage C unbiasedness compatibility graph `ballPairUnbiasedGraph` is
invariant under simultaneous coordinate permutation `permutePhase6 σ`. -/
theorem ballPairUnbiasedGraph_permutePhase6_iff
    {ι : Type*} (σ : Equiv.Perm (Fin 6))
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s : ι → ℝ) (a c : ι) :
    ballPairUnbiasedGraph (fun i => permutePhase6 σ (v i)) s a c ↔
      ballPairUnbiasedGraph v s a c := by
  unfold ballPairUnbiasedGraph
  rw [cycleVector_permutePhase6_inner_eq]

/-- `ballPairOrthogonalGraph` on `CanonicalUCompatibleIndex` corresponds `iff` via
`fullCenterUCompatibleIndex_to_canonical` to `ballPairOrthogonalGraph` on
`FullCenterUCompatibleIndex b v s_ball`. -/
theorem ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterUCompatibleIndex b v s_ball) :
    ballPairOrthogonalGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairOrthogonalGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c := by
  unfold ballPairOrthogonalGraph
  dsimp only [fullCenterUCompatibleIndex_to_canonical]
  rw [cycleVector_permutePhase6_inner_eq]

/-- `ballPairUnbiasedGraph` on `CanonicalUCompatibleIndex` corresponds `iff` via
`fullCenterUCompatibleIndex_to_canonical` to `ballPairUnbiasedGraph` on
`FullCenterUCompatibleIndex b v s_ball`. -/
theorem ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterUCompatibleIndex b v s_ball) :
    ballPairUnbiasedGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterUCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairUnbiasedGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c := by
  unfold ballPairUnbiasedGraph
  dsimp only [fullCenterUCompatibleIndex_to_canonical]
  rw [cycleVector_permutePhase6_inner_eq]

/-- `ballPairOrthogonalGraph` on `CanonicalFrobeniusCompatibleIndex` corresponds `iff` via
`fullCenterFrobeniusCompatibleIndex_to_canonical` to `ballPairOrthogonalGraph` on
`FullCenterFrobeniusCompatibleIndex b v s_ball`. -/
theorem ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterFrobeniusCompatibleIndex b v s_ball) :
    ballPairOrthogonalGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairOrthogonalGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c := by
  unfold ballPairOrthogonalGraph
  dsimp only [fullCenterFrobeniusCompatibleIndex_to_canonical]
  rw [cycleVector_permutePhase6_inner_eq]

/-- `ballPairUnbiasedGraph` on `CanonicalFrobeniusCompatibleIndex` corresponds `iff` via
`fullCenterFrobeniusCompatibleIndex_to_canonical` to `ballPairUnbiasedGraph` on
`FullCenterFrobeniusCompatibleIndex b v s_ball`. -/
theorem ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (a c : FullCenterFrobeniusCompatibleIndex b v s_ball) :
    ballPairUnbiasedGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball a)
      (fullCenterFrobeniusCompatibleIndex_to_canonical b v s_ball c) ↔
    ballPairUnbiasedGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1) a c := by
  unfold ballPairUnbiasedGraph
  dsimp only [fullCenterFrobeniusCompatibleIndex_to_canonical]
  rw [cycleVector_permutePhase6_inner_eq]

/-- **All-8-Center Pruned Signed-Seed Analytic Stage C Exclusion Consumer**: excludes
`BasisMUBFamily b` across the entire closed nine-phase signed-seed ball
`∑ k, s_seed k ^ 2 ≤ (1 / 32) ^ 2` whenever for every unitary signed center `b0`
(`goodSigns b0 = true`), the cycle-ball family `(v b0, s_ball b0)` covers
`CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6)` and its `U`-pruned subtype
`FullCenterUCompatibleIndex b0 (v b0) (s_ball b0)` excludes `TwoSixPattern`. -/
theorem no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ)
    (hs0 : ∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a)
    (hs : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ)
    (hno : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
          (fun a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))) :
    ¬ BasisMUBFamily b := by
  intro hb
  obtain ⟨b0, _φ, hb0, _hunit, _hHad, _hFullSq, hFull, _hφ, _hPhase,
      _hSqrt36, _hSqrt100, _hB_pack⟩ :=
    signed_seed_full_matrix_same_input_bridge b hb s_seed hEnergy hE hB hC
  exact no_complete_four_bases_of_fullCenter_pruned_ball_graphs
    b b0 hb0 (v b0) (s_ball b0) hFull.le
    (hs0 b0 hb0) (hs b0 hb0) (hcover b0 hb0) (hno b0 hb0) hb

/-- **All-8-Center Frobenius-Pruned Signed-Seed Analytic Stage C Exclusion Consumer**: excludes
`BasisMUBFamily b` across the entire closed nine-phase signed-seed ball
`∑ k, s_seed k ^ 2 ≤ (1 / 32) ^ 2` whenever for every unitary signed center `b0`
(`goodSigns b0 = true`), the cycle-ball family `(v b0, s_ball b0)` covers
`CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6)` and its tighter Frobenius-pruned
subtype `FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0)` excludes `TwoSixPattern`. -/
theorem no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ)
    (hs0 : ∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a)
    (hs : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ)
    (hno : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))
        (ballPairUnbiasedGraph
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => v b0 a'.1)
          (fun a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0) => s_ball b0 a'.1))) :
    ¬ BasisMUBFamily b := by
  intro hb
  obtain ⟨b0, _φ, hb0, _hunit, _hHad, _hFullSq, hFull, _hφ, _hPhase,
      _hSqrt36, _hSqrt100, _hB_pack⟩ :=
    signed_seed_full_matrix_same_input_bridge b hb s_seed hEnergy hE hB hC
  exact no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs
    b b0 hb0 (v b0) (s_ball b0) hFull.le
    (hs0 b0 hb0) (hs b0 hb0) (hcover b0 hb0) (hno b0 hb0) hb

/-- Pushforward of `TwoSixPattern` along any injective vertex map `f : α → β` that preserves
retained `O`-edges and `U`-edges. -/
theorem twoSixPattern_map_of_imp
    {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (Oα Uα : α → α → Prop) (Oβ Uβ : β → β → Prop)
    (hO : ∀ a c, Oα a c → Oβ (f a) (f c))
    (hU : ∀ a c, Uα a c → Uβ (f a) (f c))
    (h : QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oα Uα) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oβ Uβ := by
  rcases h with ⟨label, hO_pat, hU_pat⟩
  exact ⟨⟨fun p => f (label p), hf.comp label.injective⟩,
    fun r i j hij => hO (label (r, i)) (label (r, j)) (hO_pat r i j hij),
    fun i j => hU (label (0, i)) (label (1, j)) (hU_pat i j)⟩

/-- Invariance of `TwoSixPattern` under any vertex equivalence `e : α ≃ β` that preserves
`O`-edges and `U`-edges in both directions. -/
theorem twoSixPattern_equiv_iff
    {α β : Type*} (e : α ≃ β)
    (Oα Uα : α → α → Prop) (Oβ Uβ : β → β → Prop)
    (hO : ∀ a c, Oβ (e a) (e c) ↔ Oα a c)
    (hU : ∀ a c, Uβ (e a) (e c) ↔ Uα a c) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oβ Uβ ↔
      QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern Oα Uα := by
  constructor
  · apply twoSixPattern_map_of_imp e.symm e.symm.injective Oβ Uβ Oα Uα
    · intro b₁ b₂ hb
      exact (hO (e.symm b₁) (e.symm b₂)).mp
        (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact hb)
    · intro b₁ b₂ hb
      exact (hU (e.symm b₁) (e.symm b₂)).mp
        (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact hb)
  · exact twoSixPattern_map_of_imp e e.injective Oα Uα Oβ Uβ
      (fun a c ha => (hO a c).mpr ha)
      (fun a c ha => (hU a c).mpr ha)

/-- `TwoSixPattern` on `CanonicalUCompatibleIndex` holds if and only if `TwoSixPattern` holds
on `FullCenterUCompatibleIndex b v s_ball`. -/
theorem twoSixPattern_fullCenterUCompatibleIndex_iff_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1)) :=
  twoSixPattern_equiv_iff
    (fullCenterUCompatibleIndex_equiv_canonical b v s_ball)
    (ballPairOrthogonalGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1))
    (ballPairUnbiasedGraph
      (fun x : FullCenterUCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1))
    (ballPairOrthogonalGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1))
    (ballPairUnbiasedGraph
      (fun x : CanonicalUCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1))
    (ballPairOrthogonalGraph_fullCenterUCompatibleIndex_to_canonical_iff b v s_ball)
    (ballPairUnbiasedGraph_fullCenterUCompatibleIndex_to_canonical_iff b v s_ball)

/-- `TwoSixPattern` on `CanonicalFrobeniusCompatibleIndex` holds if and only if `TwoSixPattern`
holds on `FullCenterFrobeniusCompatibleIndex b v s_ball`. -/
theorem twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical
    {ι : Type*} (b : Fin 2 → Fin 2 → Bool)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ) :
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
        (fun x => s_ball x.1)) ↔
    QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
        (fun x => s_ball x.1)) :=
  twoSixPattern_equiv_iff
    (fullCenterFrobeniusCompatibleIndex_equiv_canonical b v s_ball)
    (ballPairOrthogonalGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1))
    (ballPairUnbiasedGraph
      (fun x : FullCenterFrobeniusCompatibleIndex b v s_ball => v x.1)
      (fun x => s_ball x.1))
    (ballPairOrthogonalGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1))
    (ballPairUnbiasedGraph
      (fun x : CanonicalFrobeniusCompatibleIndex
          (fun i => permutePhase6 (SignedSeed.centerRowPerm b) (v i)) s_ball =>
        permutePhase6 (SignedSeed.centerRowPerm b) (v x.1))
      (fun x => s_ball x.1))
    (ballPairOrthogonalGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff b v s_ball)
    (ballPairUnbiasedGraph_fullCenterFrobeniusCompatibleIndex_to_canonical_iff b v s_ball)

/-- **All-8-Center Pruned Stage C Exclusion Consumer via Canonical Pruned Subtype Graphs**:
for any unitary signed center `b0` (`goodSigns b0 = true`) and any four-basis candidate `b`
within Frobenius radius `1 / 6` of `SignedSeed.fullCenter b0`, excluding `TwoSixPattern` on the
canonical `U`-pruned subtype
`CanonicalUCompatibleIndex (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball`
suffices to exclude `BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_fullCenter_pruned_via_canonical_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool) (hb0 : SignedSeed.goodSigns b0 = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hs : ∀ a' : FullCenterUCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (hno_can : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalUCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
        (fun x => s_ball x.1))) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_pruned_ball_graphs
    b b0 hb0 v s_ball hFrob hs0 hs hcover
    (fun hpat => hno_can
      ((twoSixPattern_fullCenterUCompatibleIndex_iff_canonical b0 v s_ball).mpr hpat))

/-- **All-8-Center Frobenius-Pruned Stage C Exclusion Consumer via Canonical Pruned Subtype Graphs**:
for any unitary signed center `b0` (`goodSigns b0 = true`) and any four-basis candidate `b`
within Frobenius radius `1 / 6` of `SignedSeed.fullCenter b0`, excluding `TwoSixPattern` on the
canonical Frobenius-pruned subtype
`CanonicalFrobeniusCompatibleIndex (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball`
suffices to exclude `BasisMUBFamily b`. -/
theorem no_complete_four_bases_of_fullCenter_frobenius_pruned_via_canonical_graphs
    {ι : Type*} (b : Fin 4 → Basis6)
    (b0 : Fin 2 → Fin 2 → Bool) (hb0 : SignedSeed.goodSigns b0 = true)
    (v : ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6) (s_ball : ι → ℝ)
    (hFrob : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (dephasedFourBasisHadamard b - SignedSeed.fullCenter b0) ≤ 1 / 6)
    (hs0 : ∀ a, 0 ≤ s_ball a)
    (hs : ∀ a' : FullCenterFrobeniusCompatibleIndex b0 v s_ball, s_ball a'.1 < 1 / 10)
    (hcover : ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
      ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v a) (s_ball a) ψ)
    (hno_can : ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
      (ballPairOrthogonalGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
        (fun x => s_ball x.1))
      (ballPairUnbiasedGraph
        (fun x : CanonicalFrobeniusCompatibleIndex
            (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v i)) s_ball =>
          permutePhase6 (SignedSeed.centerRowPerm b0) (v x.1))
        (fun x => s_ball x.1))) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_fullCenter_frobenius_pruned_ball_graphs
    b b0 hb0 v s_ball hFrob hs0 hs hcover
    (fun hpat => hno_can
      ((twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical b0 v s_ball).mpr hpat))

/-- **Signed-Seed All-8-Center Pruned Stage C Exclusion Consumer via Canonical Pruned Subtype Graphs**:
excludes `BasisMUBFamily b` across the closed nine-phase signed-seed ball `∑ k, s_seed k ^ 2 ≤ (1 / 32) ^ 2`
whenever for every unitary signed center `b0`, the cycle-ball cover `(v b0, s_ball b0)` of
`CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6)` has no `TwoSixPattern` on
`CanonicalUCompatibleIndex (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0)`. -/
theorem no_complete_four_bases_of_signed_seed_fullCenter_pruned_via_canonical_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ)
    (hs0 : ∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a)
    (hs : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ a' : FullCenterUCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ)
    (hno_can : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun x => s_ball b0 x.1))
        (ballPairUnbiasedGraph
          (fun x : CanonicalUCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun x => s_ball b0 x.1))) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_pruned_ball_graphs
    b s_seed hEnergy hE hB hC v s_ball hs0 hs hcover
    (fun b0 hb0 hpat => hno_can b0 hb0
      ((twoSixPattern_fullCenterUCompatibleIndex_iff_canonical b0 (v b0) (s_ball b0)).mpr hpat))

/-- **Signed-Seed All-8-Center Frobenius-Pruned Stage C Exclusion Consumer via Canonical Pruned Subtype Graphs**:
excludes `BasisMUBFamily b` across the closed nine-phase signed-seed ball `∑ k, s_seed k ^ 2 ≤ (1 / 32) ^ 2`
whenever for every unitary signed center `b0`, the cycle-ball cover `(v b0, s_ball b0)` of
`CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6)` has no `TwoSixPattern` on
`CanonicalFrobeniusCompatibleIndex (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0)`. -/
theorem no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_via_canonical_graphs
    {ι : Type*} (b : Fin 4 → Basis6) (s_seed : Fin 9 → ℝ)
    (hEnergy : (∑ k, s_seed k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hE : completionBlockE (dephasedFourBasisHadamard b) = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s_seed 0 : ℂ))))
    (hB : completionBlockB (dephasedFourBasisHadamard b) = seedBlockB
      (fun j : Fin 4 => SignedSeed.signs j *
        Complex.exp (Complex.I * (s_seed (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC (dephasedFourBasisHadamard b) = seedBlockC
      (fun i : Fin 4 => SignedSeed.signs i *
        Complex.exp (Complex.I * (s_seed (Fin.natAdd 4 i).succ : ℂ))))
    (v : (Fin 2 → Fin 2 → Bool) → ι → QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.Phase6)
    (s_ball : (Fin 2 → Fin 2 → Bool) → ι → ℝ)
    (hs0 : ∀ b0, SignedSeed.goodSigns b0 = true → ∀ a, 0 ≤ s_ball b0 a)
    (hs : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ a' : FullCenterFrobeniusCompatibleIndex b0 (v b0) (s_ball b0), s_ball b0 a'.1 < 1 / 10)
    (hcover : ∀ b0, SignedSeed.goodSigns b0 = true →
      ∀ ψ, CenterPerturbedCandidate (SignedSeed.fullCenter b0) (1 / 6) ψ →
        ∃ a, QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.InBall (v b0 a) (s_ball b0 a) ψ)
    (hno_can : ∀ b0, SignedSeed.goodSigns b0 = true →
      ¬ QuantumAlgorithm.OpenQuestions.Mub6BallCover.ExclusionCheck.TwoSixPattern
        (ballPairOrthogonalGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun x => s_ball b0 x.1))
        (ballPairUnbiasedGraph
          (fun x : CanonicalFrobeniusCompatibleIndex
              (fun i => permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 i)) (s_ball b0) =>
            permutePhase6 (SignedSeed.centerRowPerm b0) (v b0 x.1))
          (fun x => s_ball b0 x.1))) :
    ¬ BasisMUBFamily b :=
  no_complete_four_bases_of_signed_seed_fullCenter_frobenius_pruned_ball_graphs
    b s_seed hEnergy hE hB hC v s_ball hs0 hs hcover
    (fun b0 hb0 hpat => hno_can b0 hb0
      ((twoSixPattern_fullCenterFrobeniusCompatibleIndex_iff_canonical b0 (v b0) (s_ball b0)).mpr hpat))

end QuantumAlgorithm.OpenQuestions.MUB6
