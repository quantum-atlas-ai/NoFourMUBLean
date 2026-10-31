import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedJacobianSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedSeedPhaseEquations
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedFlatDirection
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedRemainderSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedCellCover
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-!
# Concrete 20×13 Stage-A Jacobian and Positive-Width Cell Exclusion

This module constructs the explicit `20 × 13` real Stage-A Jacobian matrix
`stageAJacobian` coupling:
* Rows `0..3` (`Fin.castAdd 16 r` for `r : Fin 4`): the 4 real seed phase equations
  from `SharedSeedPhaseEquations` (real and imaginary parts of the two 5-term
  phase sums sharing coordinate `s 0` on the 9-dimensional seed ball), and
* Rows `4..19` (`Fin.natAdd 4 i` for `i : Fin 16`): the 16 comparison
  modulus-squared linear forms `(star (D i) * J(s, theta) i).re` across the
  9 seed coordinates (`Fin.castAdd 4 k`) and 4 angular cell coordinates
  (`Fin.natAdd 9 k`).

We prove:
1. The exact matrix-vector multiplication decompositions `stageAJacobian_mulVec_seed`,
   `stageAJacobian_mulVec_flat`, and `stageAJacobian_dotProduct_mulVec`, together
   with the transposed dual-multiplier formulas `stageAJacobian_vecMul_seed` and
   `stageAJacobian_vecMul_theta` and the seed-flat column cancellation identities
   `stageAJacobian_seed_row_cancellation` and `stageAJacobian_four_row_cancellation`.
2. The unified 20×13 Stage-A directional bound `stage_a_jacobian_direction_bound`
   and cell exclusion certificate `not_stage_a_cell_of_jacobian_certificate`,
   combining `shared_jacobian_support_bound`, `seed_shared_phase_equations`,
   `seed_pair_remainder_support`, `flat_remainder_support_bound`, and
   `seed_flat_direction_bound`.
3. Concrete instantiation at the signed seed (`a = -1`, `b = c = SignedSeed.signs`)
   with explicit evaluation of all 13 columns of `y ᵥ* signedSeedStageAJacobian`
   and genuine positive-width cell exclusion (`Rs ≤ 1/32`, `h ≤ π/256`) on the
   off-diagonal mixing slabs (`|T0| ≤ 7/12` and `|π/2 - T0| ≤ 7/12`, covering all
   rejected mixing slices `j : Fin 64` with `SignedSeed.rejectMixing j = true`,
   including the concrete cell `j = 0`) with exact rational margin `37 / 768 > 0`,
   the coupled `--` seed-row mode certificate (`x = ![-3/2, 0, 0, 0]`) with
   exact rational margin `583 / 12288 > 0`, the general 4-mode signed-seed
   certificate `signedSeedFourModeStageAJacobian` (`signedSeedFourModeStageAJacobian_rejected_margin_positive`
   and `signed_seed_four_mode_rejected_cell_stage_a_excluded` with uniform margin
   `139 / 3072 > 0` for `∑ r, |w r| ≤ 6`), simultaneous 2-mode (`b` and `c`
   `--` modes) rejection `signed_seed_two_mode_rejected_cell_stage_a_excluded` with
   exact rational margin `287 / 6144 > 0`, concrete full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`)
   rejection `signed_seed_full_four_mode_rejected_cell_stage_a_excluded`, general-center
   4-mode seed column cancellation `generalFourModeStageAJacobian_vecMul_seed` with
   general-center support/defect reductions `generalFourModeStageAJacobian_linearSupport_eq`,
   `generalFourModeStageAJacobian_remainderSupport_le_l1`,
   `generalFourModeStageAJacobian_constantDefect_eq`, and cell exclusion reduction
   `general_four_mode_stage_a_cell_excluded_of_uncoupled`, and the
   end-to-end source-to-48-bin rejection theorems
   `actual_source_surviving_cells_via_stage_a_jacobian`,
   `actual_source_surviving_cells_via_coupled_stage_a_jacobian`,
   `actual_source_surviving_cells_via_two_mode_stage_a_jacobian`,
   `actual_source_surviving_cells_via_four_mode_stage_a_jacobian`, and
   `actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace QuantumAlgorithm.OpenQuestions.MUB6

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-- Nine-coordinate seed row vector with shared coordinate `0`,
`b`-coordinates `1..4`, and `c`-coordinates `5..8`. -/
def seedRowVector (v0 : ℝ) (vb vc : Fin 4 → ℝ) : Fin 9 → ℝ :=
  Fin.cons v0 (Fin.append vb vc)

lemma seedRowVector_dot (v0 : ℝ) (vb vc : Fin 4 → ℝ) (s : Fin 9 → ℝ) :
    (∑ k : Fin 9, seedRowVector v0 vb vc k * s k) =
      v0 * s 0 +
        (∑ j : Fin 4, vb j * s (Fin.castAdd 4 j).succ) +
        (∑ j : Fin 4, vc j * s (Fin.natAdd 4 j).succ) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [seedRowVector, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right]
  ring

/-- Constant terms of the four real seed phase equations (real and imaginary
parts of the `b`-sum and `c`-sum constant defects). -/
noncomputable def stageASeedConstant (a : ℂ) (b c : Fin 4 → ℂ) : Fin 4 → ℝ :=
  ![((1 + a + ∑ j, b j) / Complex.I).re,
    ((1 + a + ∑ j, b j) / Complex.I).im,
    ((1 + a + ∑ j, c j) / Complex.I).re,
    ((1 + a + ∑ j, c j) / Complex.I).im]

/-- The four 9-dimensional real Jacobian rows of the shared-phase seed system. -/
def stageASeedJacobianRow (a : ℂ) (b c : Fin 4 → ℂ) : Fin 4 → Fin 9 → ℝ :=
  ![seedRowVector a.re (fun j => (b j).re) (fun _ => 0),
    seedRowVector a.im (fun j => (b j).im) (fun _ => 0),
    seedRowVector a.re (fun _ => 0) (fun j => (c j).re),
    seedRowVector a.im (fun _ => 0) (fun j => (c j).im)]

/-- Linear part of the four real seed phase equations evaluated at `s : Fin 9 → ℝ`. -/
def stageASeedLinear (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) : Fin 4 → ℝ :=
  fun r => ∑ k : Fin 9, stageASeedJacobianRow a b c r k * s k

/-- Remainder vector of the four real seed phase equations from `rhoX, rhoY : ℂ`. -/
def stageASeedRemainder (rhoX rhoY : ℂ) : Fin 4 → ℝ :=
  ![rhoX.re, rhoX.im, rhoY.re, rhoY.im]

private lemma complex_linear_sum_re (a : ℂ) (t0 : ℝ) (p : Fin 4 → ℂ) (t : Fin 4 → ℝ) :
    a.re * t0 + (∑ j : Fin 4, (p j).re * t j) =
      (a * (t0 : ℂ) + ∑ j : Fin 4, p j * (t j : ℂ)).re := by
  simp only [Fin.sum_univ_four, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma complex_linear_sum_im (a : ℂ) (t0 : ℝ) (p : Fin 4 → ℂ) (t : Fin 4 → ℝ) :
    a.im * t0 + (∑ j : Fin 4, (p j).im * t j) =
      (a * (t0 : ℂ) + ∑ j : Fin 4, p j * (t j : ℂ)).im := by
  simp only [Fin.sum_univ_four, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  ring

lemma stageASeedLinear_zero (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) :
    stageASeedLinear a b c s 0 =
      (a * (s 0 : ℂ) + ∑ j : Fin 4, b j * (s (Fin.castAdd 4 j).succ : ℂ)).re := by
  dsimp only [stageASeedLinear, stageASeedJacobianRow, Matrix.cons_val_zero]
  rw [seedRowVector_dot]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  exact complex_linear_sum_re a (s 0) b (fun j => s (Fin.castAdd 4 j).succ)

lemma stageASeedLinear_one (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) :
    stageASeedLinear a b c s 1 =
      (a * (s 0 : ℂ) + ∑ j : Fin 4, b j * (s (Fin.castAdd 4 j).succ : ℂ)).im := by
  dsimp only [stageASeedLinear, stageASeedJacobianRow]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [seedRowVector_dot]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  exact complex_linear_sum_im a (s 0) b (fun j => s (Fin.castAdd 4 j).succ)

lemma stageASeedLinear_two (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) :
    stageASeedLinear a b c s 2 =
      (a * (s 0 : ℂ) + ∑ j : Fin 4, c j * (s (Fin.natAdd 4 j).succ : ℂ)).re := by
  dsimp only [stageASeedLinear, stageASeedJacobianRow]
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [seedRowVector_dot]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  exact complex_linear_sum_re a (s 0) c (fun j => s (Fin.natAdd 4 j).succ)

lemma stageASeedLinear_three (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) :
    stageASeedLinear a b c s 3 =
      (a * (s 0 : ℂ) + ∑ j : Fin 4, c j * (s (Fin.natAdd 4 j).succ : ℂ)).im := by
  dsimp only [stageASeedLinear, stageASeedJacobianRow]
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [seedRowVector_dot]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  exact complex_linear_sum_im a (s 0) c (fun j => s (Fin.natAdd 4 j).succ)

/-- The two complex shared-phase equations decompose into four real equations
with explicit constant, linear, and remainder vectors. -/
theorem stage_a_seed_equations_from_shared
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ) (Rs : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hEnergy : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0) :
    ∃ rhoX rhoY : ℂ,
      (∀ r : Fin 4,
        stageASeedConstant a b c r +
          stageASeedLinear a b c s r +
          stageASeedRemainder rhoX rhoY r = 0) ∧
      Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2 ∧
      Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2 := by
  obtain ⟨rhoX, rhoY, hEqX, hEqY, hRhoX, hRhoY⟩ :=
    seed_shared_phase_equations a b c s Rs ha hb hc hEnergy hExactX hExactY
  have hXRe := congrArg Complex.re hEqX
  have hXIm := congrArg Complex.im hEqX
  have hYRe := congrArg Complex.re hEqY
  have hYIm := congrArg Complex.im hEqY
  simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at hXRe hXIm hYRe hYIm
  refine ⟨rhoX, rhoY, ?_, hRhoX, hRhoY⟩
  intro r
  fin_cases r
  · change stageASeedConstant a b c 0 + stageASeedLinear a b c s 0 +
      stageASeedRemainder rhoX rhoY 0 = 0
    rw [stageASeedLinear_zero, Complex.add_re]
    dsimp only [stageASeedConstant, stageASeedRemainder, Matrix.cons_val_zero]
    linarith [hXRe]
  · change stageASeedConstant a b c 1 + stageASeedLinear a b c s 1 +
      stageASeedRemainder rhoX rhoY 1 = 0
    rw [stageASeedLinear_one, Complex.add_im]
    dsimp only [stageASeedConstant, stageASeedRemainder]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [hXIm]
  · change stageASeedConstant a b c 2 + stageASeedLinear a b c s 2 +
      stageASeedRemainder rhoX rhoY 2 = 0
    rw [stageASeedLinear_two, Complex.add_re]
    dsimp only [stageASeedConstant, stageASeedRemainder]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hYRe]
  · change stageASeedConstant a b c 3 + stageASeedLinear a b c s 3 +
      stageASeedRemainder rhoX rhoY 3 = 0
    rw [stageASeedLinear_three, Complex.add_im]
    dsimp only [stageASeedConstant, stageASeedRemainder]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith [hYIm]

/-- The four real seed remainder terms obey the paired Euclidean support bound. -/
theorem stage_a_seed_remainder_bound
    (x : Fin 4 → ℝ) (rhoX rhoY : ℂ) (Rs : ℝ)
    (hRhoX : Complex.normSq rhoX ≤ (Rs ^ 2 / 2) ^ 2)
    (hRhoY : Complex.normSq rhoY ≤ (Rs ^ 2 / 2) ^ 2) :
    (∑ r : Fin 4, -(x r * stageASeedRemainder rhoX rhoY r)) ≤
      (Rs ^ 2 / 2) *
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) := by
  let u : ℂ := ⟨x 0, x 1⟩
  let v : ℂ := ⟨x 2, x 3⟩
  have hPair := seed_pair_remainder_support u v rhoX rhoY Rs hRhoX hRhoY
  have hLHS :
      (∑ r : Fin 4, -(x r * stageASeedRemainder rhoX rhoY r)) =
        -(star u * rhoX).re - (star v * rhoY).re := by
    rw [Fin.sum_univ_four]
    dsimp only [stageASeedRemainder, u, v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hNormU : Complex.normSq u = x 0 ^ 2 + x 1 ^ 2 := by
    dsimp only [u]
    rw [Complex.normSq_apply]
    ring
  have hNormV : Complex.normSq v = x 2 ^ 2 + x 3 ^ 2 := by
    dsimp only [v]
    rw [Complex.normSq_apply]
    ring
  rw [hLHS]
  rw [hNormU, hNormV] at hPair
  exact hPair

/-- First-order complex perturbation of the 16 comparison entries in the 9 seed
coordinates `s` and 4 angular coordinates `theta`. -/
noncomputable def stageALinearPerturbation
    (Jseed : Fin 9 → Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) : Fin 16 → ℂ :=
  fun i =>
    (∑ k : Fin 9, (s k : ℂ) * Jseed k i) +
      (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)

/-- The concrete 20×13 real Stage-A Jacobian matrix coupling the 4 real seed
phase equations (rows `0..3`) and the 16 comparison modulus-squared linear
forms (rows `4..19`) across the 9 seed phases (columns `0..8`) and 4 angular
offsets (columns `9..12`). -/
noncomputable def stageAJacobian
    (a : ℂ) (b c : Fin 4 → ℂ)
    (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  Fin.append
    (fun r : Fin 4 =>
      Fin.append (stageASeedJacobianRow a b c r) (fun _ : Fin 4 => 0))
    (fun i : Fin 16 =>
      Fin.append
        (fun k : Fin 9 => (star (D i) * Jseed k i).re)
        (fun k : Fin 4 => (star (D i) * Jtheta k i).re))

private lemma re_star_mul_sum_real :
    ∀ {n : ℕ} (d : ℂ) (J : Fin n → ℂ) (t : Fin n → ℝ),
      (∑ k : Fin n, (star d * J k).re * t k) =
        (star d * (∑ k : Fin n, (t k : ℂ) * J k)).re
  | 0, d, J, t => by
    simp only [Fin.sum_univ_zero, mul_zero, Complex.zero_re]
  | n + 1, d, J, t => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
      mul_add, Complex.add_re,
      re_star_mul_sum_real d (fun k => J k.succ) (fun k => t k.succ)]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- On the first four rows (`Fin.castAdd 16 r`), `stageAJacobian *ᵥ Fin.append s theta`
evaluates to the exact four real seed linear forms `stageASeedLinear`. -/
theorem stageAJacobian_mulVec_seed
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (r : Fin 4) :
    (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)
      (Fin.castAdd 16 r) = stageASeedLinear a b c s r := by
  change (∑ col : Fin 13,
    stageAJacobian a b c D Jseed Jtheta (Fin.castAdd 16 r) col *
      Fin.append s theta col) = stageASeedLinear a b c s r
  rw [Fin.sum_univ_add (a := 9) (b := 4)]
  simp only [stageAJacobian, stageASeedLinear,
    Fin.append_left, Fin.append_right,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- On the sixteen flat rows (`Fin.natAdd 4 i`), `stageAJacobian *ᵥ Fin.append s theta`
evaluates to the comparison flat-direction linear forms
`(star (D i) * stageALinearPerturbation Jseed Jtheta s theta i).re`. -/
theorem stageAJacobian_mulVec_flat
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16) :
    (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)
      (Fin.natAdd 4 i) =
        (star (D i) * stageALinearPerturbation Jseed Jtheta s theta i).re := by
  change (∑ col : Fin 13,
    stageAJacobian a b c D Jseed Jtheta (Fin.natAdd 4 i) col *
      Fin.append s theta col) = _
  rw [Fin.sum_univ_add (a := 9) (b := 4)]
  simp only [stageAJacobian, stageALinearPerturbation,
    Fin.append_left, Fin.append_right]
  rw [re_star_mul_sum_real (D i) (fun k => Jseed k i) s,
    re_star_mul_sum_real (D i) (fun k => Jtheta k i) theta,
    ← Complex.add_re, ← mul_add]

/-- Pairing a twenty-equation dual multiplier `Fin.append x y` with
`stageAJacobian *ᵥ Fin.append s theta` yields the exact joint linear form
of `seed_flat_direction_bound`. -/
theorem stageAJacobian_dotProduct_mulVec
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) :
    -(Fin.append x y ⬝ᵥ
        (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta)) =
      (∑ r : Fin 4, -(x r * stageASeedLinear a b c s r)) +
        (∑ i : Fin 16,
          -(y i * (star (D i) *
            stageALinearPerturbation Jseed Jtheta s theta i).re)) := by
  change -(∑ row : Fin 20,
    Fin.append x y row *
      (stageAJacobian a b c D Jseed Jtheta *ᵥ Fin.append s theta) row) = _
  rw [Fin.sum_univ_add (a := 4) (b := 16)]
  simp only [Fin.append_left, Fin.append_right,
    stageAJacobian_mulVec_seed, stageAJacobian_mulVec_flat,
    Finset.sum_neg_distrib]
  ring

/-- Transposed dual combination on the nine seed columns (`Fin.castAdd 4 k`). -/
theorem stageAJacobian_vecMul_seed
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) (k : Fin 9) :
    (Fin.append x y ᵥ* stageAJacobian a b c D Jseed Jtheta)
      (Fin.castAdd 4 k) =
        (∑ r : Fin 4, x r * stageASeedJacobianRow a b c r k) +
          (∑ i : Fin 16, y i * (star (D i) * Jseed k i).re) := by
  change (∑ row : Fin 20,
    Fin.append x y row *
      stageAJacobian a b c D Jseed Jtheta row (Fin.castAdd 4 k)) = _
  rw [Fin.sum_univ_add (a := 4) (b := 16)]
  simp only [stageAJacobian, Fin.append_left, Fin.append_right]

/-- Transposed dual combination on the four angular columns (`Fin.natAdd 9 k`). -/
theorem stageAJacobian_vecMul_theta
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) (k : Fin 4) :
    (Fin.append x y ᵥ* stageAJacobian a b c D Jseed Jtheta)
      (Fin.natAdd 9 k) =
        ∑ i : Fin 16, y i * (star (D i) * Jtheta k i).re := by
  change (∑ row : Fin 20,
    Fin.append x y row *
      stageAJacobian a b c D Jseed Jtheta row (Fin.natAdd 9 k)) = _
  rw [Fin.sum_univ_add (a := 4) (b := 16)]
  simp only [stageAJacobian, Fin.append_left, Fin.append_right,
    mul_zero, Finset.sum_const_zero, zero_add]

/-- When a flat seed perturbation is aligned with Seed Row `0`, choosing the
first seed multiplier `x 0 = -(∑ i, y i * c i)` cancels all nine seed columns
of `Fin.append x y ᵥ* stageAJacobian` identically to zero. -/
theorem stageAJacobian_seed_row_cancellation
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (coeff : Fin 16 → ℝ) (y : Fin 16 → ℝ)
    (hAlign : ∀ i : Fin 16, ∀ k : Fin 9,
      (star (D i) * Jseed k i).re =
        coeff i * stageASeedJacobianRow a b c 0 k)
    (k : Fin 9) :
    (Fin.append ![-∑ i : Fin 16, y i * coeff i, 0, 0, 0] y ᵥ*
        stageAJacobian a b c D Jseed Jtheta)
      (Fin.castAdd 4 k) = 0 := by
  rw [stageAJacobian_vecMul_seed, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero, hAlign]
  have hFactor :
      (∑ i : Fin 16, y i * (coeff i * stageASeedJacobianRow a b c 0 k)) =
        (∑ i : Fin 16, y i * coeff i) * stageASeedJacobianRow a b c 0 k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hFactor]
  ring

/-- When a flat seed perturbation is a linear combination of all four seed rows
`stageASeedJacobianRow a b c r` (`r : Fin 4`), choosing the four seed multipliers
`x r = -∑ i, y i * coeff r i` cancels all nine seed columns of
`Fin.append x y ᵥ* stageAJacobian` identically to zero. -/
theorem stageAJacobian_four_row_cancellation
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (coeff : Fin 4 → Fin 16 → ℝ) (y : Fin 16 → ℝ)
    (hAlign : ∀ i : Fin 16, ∀ k : Fin 9,
      (star (D i) * Jseed k i).re =
        ∑ r : Fin 4, coeff r i * stageASeedJacobianRow a b c r k)
    (k : Fin 9) :
    (Fin.append (fun r : Fin 4 => -∑ i : Fin 16, y i * coeff r i) y ᵥ*
        stageAJacobian a b c D Jseed Jtheta)
      (Fin.castAdd 4 k) = 0 := by
  rw [stageAJacobian_vecMul_seed]
  simp only [hAlign, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro r _
  have hFactor :
      (∑ i : Fin 16, y i * (coeff r i * stageASeedJacobianRow a b c r k)) =
        (∑ i : Fin 16, y i * coeff r i) * stageASeedJacobianRow a b c r k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hFactor]
  ring

/-- Joint Euclidean/L1 support bound for the 20×13 Stage-A Jacobian on the
product of the 9-dimensional seed ball and 4-dimensional angular box. -/
noncomputable def stageALinearSupport
    (A : Matrix (Fin 20) (Fin 13) ℝ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs h : ℝ) : ℝ :=
  Rs * Real.sqrt (∑ k : Fin 9, (Fin.append x y ᵥ* A) (Fin.castAdd 4 k) ^ 2) +
    h * (∑ k : Fin 4, |(Fin.append x y ᵥ* A) (Fin.natAdd 9 k)|)

/-- Joint remainder support bound for the 4 seed equations and 16 flat equations. -/
noncomputable def stageARemainderSupport
    (D : Fin 16 → ℂ) (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ) : ℝ :=
  (Rs ^ 2 / 2) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) +
    Er * Real.sqrt (∑ i : Fin 16, Complex.normSq (D i) * (y i ^ 2))

/-- Constant defect of the 20-equation Stage-A system under dual weights `(x, y)`. -/
noncomputable def stageAConstantDefect
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) : ℝ :=
  (∑ r : Fin 4, x r * stageASeedConstant a b c r) +
    (∑ i : Fin 16, y i * ((Complex.normSq (D i) - 1) / 2))

/-- Instantiation of `shared_jacobian_support_bound` on `stageAJacobian`. -/
theorem stageAJacobian_linear_support_bound
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs h : ℝ)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h) :
    (∑ r : Fin 4, -(x r * stageASeedLinear a b c s r)) +
        (∑ i : Fin 16,
          -(y i * (star (D i) *
            stageALinearPerturbation Jseed Jtheta s theta i).re)) ≤
      stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h := by
  rw [← stageAJacobian_dotProduct_mulVec]
  exact shared_jacobian_support_bound
    (stageAJacobian a b c D Jseed Jtheta) (Fin.append x y) s theta Rs h
    hRs hSeed hTheta

/-- Unified 20×13 Stage-A directional inequality on a positive-width `(s, theta)` cell. -/
theorem stage_a_jacobian_direction_bound
    (a : ℂ) (b c : Fin 4 → ℂ)
    (D Dactual : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hFlat : ∀ i : Fin 16, Complex.normSq (Dactual i) = 1)
    (hEr : 0 ≤ Er)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation Jseed Jtheta s theta i)) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2) :
    stageAConstantDefect a b c D x y ≤
      stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h +
        stageARemainderSupport D x y Rs Er +
        m * z2 / 2 := by
  obtain ⟨rhoX, rhoY, hSeedEq, hRhoX, hRhoY⟩ :=
    stage_a_seed_equations_from_shared a b c s Rs ha hb hc hSeed hExactX hExactY
  let J := stageALinearPerturbation Jseed Jtheta s theta
  let R : Fin 16 → ℂ := fun i => Dactual i - D i - J i
  have hFlatDecomp (i : Fin 16) : Complex.normSq (D i + J i + R i) = 1 := by
    have hId : D i + J i + R i = Dactual i := by
      dsimp only [R]
      ring
    rw [hId]
    exact hFlat i
  have hZDecomp : (∑ i : Fin 16, Complex.normSq (J i + R i)) ≤ z2 := by
    have hId (i : Fin 16) : J i + R i = Dactual i - D i := by
      dsimp only [R]
      ring
    simp_rw [hId]
    exact hZ
  have hLinear := stageAJacobian_linear_support_bound
    a b c D Jseed Jtheta x y s theta Rs h hRs hSeed hTheta
  have hSeedRem := stage_a_seed_remainder_bound x rhoX rhoY Rs hRhoX hRhoY
  have hFlatRem := flat_remainder_support_bound D R y Er hEr hRem
  have hRemTotal :
      (∑ r : Fin 4, -(x r * stageASeedRemainder rhoX rhoY r)) +
        (∑ i : Fin 16, -(y i * (star (D i) * R i).re)) ≤
      stageARemainderSupport D x y Rs Er := by
    dsimp only [stageARemainderSupport]
    rw [Finset.sum_neg_distrib (f := fun i : Fin 16 => y i * (star (D i) * R i).re)]
    exact add_le_add hSeedRem hFlatRem
  exact seed_flat_direction_bound
    (stageASeedConstant a b c) (stageASeedLinear a b c s)
    (stageASeedRemainder rhoX rhoY) x D J R y
    (stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h)
    (stageARemainderSupport D x y Rs Er) m z2
    hSeedEq hFlatDecomp hLinear hRemTotal hm hy hZDecomp

/-- Strict certificate violation excludes any flat completion on the entire
positive-width 13-dimensional `(s, theta)` cell. -/
theorem not_stage_a_cell_of_jacobian_certificate
    (a : ℂ) (b c : Fin 4 → ℂ)
    (D Dactual : Fin 16 → ℂ)
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (x : Fin 4 → ℝ) (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr : 0 ≤ Er)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation Jseed Jtheta s theta i)) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hViolation :
      stageALinearSupport (stageAJacobian a b c D Jseed Jtheta) x y Rs h +
        stageARemainderSupport D x y Rs Er +
        m * z2 / 2 <
      stageAConstantDefect a b c D x y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  intro hFlat
  exact (not_lt_of_ge
    (stage_a_jacobian_direction_bound a b c D Dactual Jseed Jtheta x y s theta
      Rs h Er m z2 ha hb hc hRs hSeed hTheta hExactX hExactY hFlat hEr hRem
      hm hy hZ)) hViolation

/-! ## Concrete Instantiation at the Signed Seed (`a = -1, b = c = SignedSeed.signs`) -/

/-- Flatten a `4 × 4` matrix into `Fin 16` by appending its four rows in order. -/
def flattenMatrix4 {α : Type*} (M : Matrix (Fin 4) (Fin 4) α) : Fin 16 → α :=
  Fin.append (Fin.append (M 0) (M 1)) (Fin.append (M 2) (M 3))

/-- Embed a 4-entry row-0 weight vector into `Fin 16` with zeros on rows `1..3`. -/
def row0FlatVector (y0 : Fin 4 → ℝ) : Fin 16 → ℝ :=
  Fin.append (Fin.append y0 (fun _ : Fin 4 => 0))
    (Fin.append (fun _ : Fin 4 => 0) (fun _ : Fin 4 => 0))

lemma sum_flattenMatrix4 {α : Type*} (M : Matrix (Fin 4) (Fin 4) α) (f : α → ℝ) :
    (∑ i : Fin 16, f (flattenMatrix4 M i)) =
      ∑ r : Fin 4, ∑ col : Fin 4, f (M r col) := by
  rw [Fin.sum_univ_add (a := 8) (b := 8),
    Fin.sum_univ_add (a := 4) (b := 4),
    Fin.sum_univ_add (a := 4) (b := 4),
    Fin.sum_univ_four (fun r : Fin 4 => ∑ col : Fin 4, f (M r col))]
  simp only [flattenMatrix4, Fin.append_left, Fin.append_right]
  ring

lemma sum_normSq_flattenMatrix4 (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (∑ i : Fin 16, Complex.normSq (flattenMatrix4 A i)) =
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius A ^ 2 := by
  rw [sum_flattenMatrix4 A Complex.normSq, ← QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_sq]

lemma sum_row0FlatVector_mul (y0 : Fin 4 → ℝ) (g : Fin 16 → ℝ) :
    (∑ i : Fin 16, row0FlatVector y0 i * g i) =
      ∑ j : Fin 4, y0 j * g (Fin.castAdd 8 (Fin.castAdd 4 j)) := by
  rw [Fin.sum_univ_add (a := 8) (b := 8),
    Fin.sum_univ_add (a := 4) (b := 4),
    Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [row0FlatVector, Fin.append_left, Fin.append_right,
    zero_mul, Finset.sum_const_zero, add_zero]

private lemma zero_sq : (0 : ℝ) ^ 2 = 0 := by ring
private lemma neg_one_sq : (-1 : ℝ) ^ 2 = 1 := by ring

lemma sum_row0FlatVector_sq_mul (y0 : Fin 4 → ℝ) (g : Fin 16 → ℝ) :
    (∑ i : Fin 16, g i * (row0FlatVector y0 i ^ 2)) =
      ∑ j : Fin 4, g (Fin.castAdd 8 (Fin.castAdd 4 j)) * (y0 j ^ 2) := by
  rw [Fin.sum_univ_add (a := 8) (b := 8),
    Fin.sum_univ_add (a := 4) (b := 4),
    Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [row0FlatVector, Fin.append_left, Fin.append_right,
    zero_sq, mul_zero, Finset.sum_const_zero, add_zero]

lemma row0FlatVector_neg_le (y0 : Fin 4 → ℝ) (m : ℝ)
    (hm : 0 ≤ m) (hy0 : ∀ j : Fin 4, -y0 j ≤ m) (i : Fin 16) :
    -row0FlatVector y0 i ≤ m := by
  dsimp only [row0FlatVector]
  refine Fin.addCases (m := 8) (n := 8) ?_ ?_ i
  · intro i8
    refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i8
    · intro j
      simp only [Fin.append_left]
      exact hy0 j
    · intro _
      simp only [Fin.append_left, Fin.append_right]
      linarith
  · intro i8
    refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i8 <;>
      (intro _; simp only [Fin.append_left, Fin.append_right]; linarith)

lemma flattenMatrix4_sub (A B : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 16) :
    flattenMatrix4 A i - flattenMatrix4 B i = flattenMatrix4 (A - B) i := by
  dsimp only [flattenMatrix4]
  refine Fin.addCases (m := 8) (n := 8) ?_ ?_ i <;>
    (intro i8; refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i8 <;>
      (intro col; simp only [Fin.append_left, Fin.append_right, Matrix.sub_apply]))

lemma flattenMatrix4_normSq_eq_one (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hFlat : ∀ r col : Fin 4, Complex.normSq (A r col) = 1) (i : Fin 16) :
    Complex.normSq (flattenMatrix4 A i) = 1 := by
  dsimp only [flattenMatrix4]
  refine Fin.addCases (m := 8) (n := 8) ?_ ?_ i <;>
    (intro i8; refine Fin.addCases (m := 4) (n := 4) ?_ ?_ i8 <;>
      (intro col; simp only [Fin.append_left, Fin.append_right]; exact hFlat _ col))

/-- At the vanishing signed seed center (`a = -1, b = c = SignedSeed.signs`),
all four constant seed defects are identically zero. -/
lemma signedSeed_stageASeedConstant_zero (r : Fin 4) :
    stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs r = 0 := by
  have hSum : (1 : ℂ) + (-1 : ℂ) + (∑ j, SignedSeed.signs j) = 0 := by
    rw [SignedSeed.signs_sum]
    ring
  fin_cases r
  · change stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs 0 = 0
    simp only [stageASeedConstant, hSum, zero_div, Complex.zero_re, Matrix.cons_val_zero]
  · change stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs 1 = 0
    simp only [stageASeedConstant, hSum, zero_div, Complex.zero_im,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  · change stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs 2 = 0
    simp only [stageASeedConstant, hSum, zero_div, Complex.zero_re,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · change stageASeedConstant (-1) SignedSeed.signs SignedSeed.signs 3 = 0
    simp only [stageASeedConstant, hSum, zero_div, Complex.zero_im,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Basis velocity matrices of `unitaryRadianVelocity A0 T0 B0 G0` along the
four angular coordinates `(x, y, z, w)`. -/
noncomputable def unitaryRadianBasisVelocity (A0 T0 B0 G0 : ℝ) :
    Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![unitaryRadianVelocity A0 T0 B0 G0 1 0 0 0,
    unitaryRadianVelocity A0 T0 B0 G0 0 1 0 0,
    unitaryRadianVelocity A0 T0 B0 G0 0 0 1 0,
    unitaryRadianVelocity A0 T0 B0 G0 0 0 0 1]

/-- First-order `4 × 4` comparison velocity matrices at the signed seed. -/
noncomputable def signedSeedVelocityMatrix (A0 T0 B0 G0 : ℝ) (k : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.sqrt 6 : ℝ) •
    (SignedSeed.K * unitaryRadianBasisVelocity A0 T0 B0 G0 k * SignedSeed.Kᴴ)

/-- Flattened 16-entry comparison center at midpoint `(A0, T0, B0, G0)`. -/
noncomputable def signedSeedComparisonFlat (A0 T0 B0 G0 : ℝ) : Fin 16 → ℂ :=
  flattenMatrix4 (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0))

/-- Flattened 16-entry angular velocity basis at midpoint `(A0, T0, B0, G0)`. -/
noncomputable def signedSeedJTheta (A0 T0 B0 G0 : ℝ) (k : Fin 4) : Fin 16 → ℂ :=
  flattenMatrix4 (signedSeedVelocityMatrix A0 T0 B0 G0 k)

/-- Concrete 20×13 Stage-A Jacobian matrix at the signed seed and angular
midpoint `(A0, T0, B0, G0)`. -/
noncomputable def signedSeedStageAJacobian (A0 T0 B0 G0 : ℝ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  stageAJacobian (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0)
    (fun _ _ => 0)
    (signedSeedJTheta A0 T0 B0 G0)

/-- Dual flat weights `y = -1` on entries `(0, 2)` and `(0, 3)` for small mixing angles. -/
def signedSeedSmallRow0Weights : Fin 4 → ℝ := ![0, 0, -1, -1]

/-- Dual flat weights in `Fin 16 → ℝ` for the small-mixing slab (`|T0| ≤ 7/12`). -/
def signedSeedSmallFlatWeights : Fin 16 → ℝ :=
  row0FlatVector signedSeedSmallRow0Weights

/-- Dual flat weights `y = -1` on entries `(0, 0)` and `(0, 1)` for large mixing angles. -/
def signedSeedLargeRow0Weights : Fin 4 → ℝ := ![-1, -1, 0, 0]

/-- Dual flat weights in `Fin 16 → ℝ` for the large-mixing slab (`|π/2 - T0| ≤ 7/12`). -/
def signedSeedLargeFlatWeights : Fin 16 → ℝ :=
  row0FlatVector signedSeedLargeRow0Weights

lemma signedSeedSmallFlatWeights_neg_le_one (i : Fin 16) :
    -signedSeedSmallFlatWeights i ≤ 1 := by
  apply row0FlatVector_neg_le signedSeedSmallRow0Weights 1 (by norm_num)
  intro j
  fin_cases j <;> norm_num [signedSeedSmallRow0Weights]

lemma signedSeedLargeFlatWeights_neg_le_one (i : Fin 16) :
    -signedSeedLargeFlatWeights i ≤ 1 := by
  apply row0FlatVector_neg_le signedSeedLargeRow0Weights 1 (by norm_num)
  intro j
  fin_cases j <;> norm_num [signedSeedLargeRow0Weights]

lemma signedSeed_kernel_00 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 0 =
      (Real.sqrt 6 : ℂ) / 2 * M 0 0 := by
  simp only [Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [SignedSeed.K, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [SignedSeed.r_sq] <;> ring

lemma signedSeed_kernel_01 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 1 =
      -((Real.sqrt 6 : ℂ) / 2 * M 0 0) := by
  simp only [Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [SignedSeed.K, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [SignedSeed.r_sq] <;> ring

lemma signedSeed_kernel_02 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 2 =
      (Real.sqrt 6 : ℂ) / 2 * M 0 1 := by
  simp only [Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [SignedSeed.K, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [SignedSeed.r_sq] <;> ring

lemma signedSeed_kernel_03 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 3 =
      -((Real.sqrt 6 : ℂ) / 2 * M 0 1) := by
  simp only [Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Complex.ext <;>
    norm_num [SignedSeed.K, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring_nf <;> rw [SignedSeed.r_sq] <;> ring

/-- Paired inner product on entries `(0, 2)` and `(0, 3)`: the `-1/2` constant
parts cancel identically, leaving `3 * (star (U 0 1) * M 0 1).re`. -/
lemma paired_velocity_re_02_03 (U M : Matrix (Fin 2) (Fin 2) ℂ) :
    (star (SignedSeed.comparison U 0 2) *
        ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 2).re +
      (star (SignedSeed.comparison U 0 3) *
        ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 3).re =
      3 * (star (U 0 1) * M 0 1).re := by
  rw [SignedSeed.comparison_02, SignedSeed.comparison_03,
    signedSeed_kernel_02, signedSeed_kernel_03]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

/-- Paired inner product on entries `(0, 0)` and `(0, 1)`: the `-1/2` constant
parts cancel identically, leaving `3 * (star (U 0 0) * M 0 0).re`. -/
lemma paired_velocity_re_00_01 (U M : Matrix (Fin 2) (Fin 2) ℂ) :
    (star (SignedSeed.comparison U 0 0) *
        ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 0).re +
      (star (SignedSeed.comparison U 0 1) *
        ((Real.sqrt 6 : ℝ) • (SignedSeed.K * M * SignedSeed.Kᴴ)) 0 1).re =
      3 * (star (U 0 0) * M 0 0).re := by
  rw [SignedSeed.comparison_00, SignedSeed.comparison_01,
    signedSeed_kernel_00, signedSeed_kernel_01]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

private lemma phase_velocity_re_01 (p : ℂ) (s c u y : ℝ)
    (hp : Complex.normSq p = 1) :
    (star (p * (s : ℂ)) *
        (p * (Complex.I * (u : ℂ) * (s : ℂ) + (y : ℂ) * (c : ℂ)))).re =
      y * (s * c) := by
  have hp' : p.re * p.re + p.im * p.im = 1 := by
    simpa only [Complex.normSq_apply] using hp
  calc
    (star (p * (s : ℂ)) *
        (p * (Complex.I * (u : ℂ) * (s : ℂ) + (y : ℂ) * (c : ℂ)))).re =
      (p.re * p.re + p.im * p.im) * (y * (s * c)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    _ = y * (s * c) := by rw [hp', one_mul]

private lemma phase_velocity_re_00 (p : ℂ) (c s u y : ℝ)
    (hp : Complex.normSq p = 1) :
    (star (p * (c : ℂ)) *
        (p * (Complex.I * (u : ℂ) * (c : ℂ) - (y : ℂ) * (s : ℂ)))).re =
      -(y * (c * s)) := by
  have hp' : p.re * p.re + p.im * p.im = 1 := by
    simpa only [Complex.normSq_apply] using hp
  calc
    (star (p * (c : ℂ)) *
        (p * (Complex.I * (u : ℂ) * (c : ℂ) - (y : ℂ) * (s : ℂ)))).re =
      (p.re * p.re + p.im * p.im) * -(y * (c * s)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    _ = -(y * (c * s)) := by rw [hp', one_mul]

/-- Exact real inner product of entry `(0, 1)` of `unitaryRadianMatrix` with
`unitaryRadianVelocity`: the phase-angle variations `x, z, w` vanish identically,
leaving only `y * (Real.sin T0 * Real.cos T0)`. -/
lemma unitaryRadian_velocity_re_01 (A0 T0 B0 G0 x y z w : ℝ) :
    (star (unitaryRadianMatrix A0 T0 B0 G0 0 1) *
        unitaryRadianVelocity A0 T0 B0 G0 x y z w 0 1).re =
      y * (Real.sin T0 * Real.cos T0) := by
  change (star (radianPhase (A0 + G0) * (Real.sin T0 : ℂ)) *
    (radianPhase (A0 + G0) *
      (Complex.I * ((x + w : ℝ) : ℂ) * (Real.sin T0 : ℂ) +
        (y : ℂ) * (Real.cos T0 : ℂ)))).re = _
  exact phase_velocity_re_01 (radianPhase (A0 + G0))
    (Real.sin T0) (Real.cos T0) (x + w) y (SignedSeed.phase_normSq (A0 + G0))

/-- Exact real inner product of entry `(0, 0)` of `unitaryRadianMatrix` with
`unitaryRadianVelocity`: the phase-angle variations `x, z, w` vanish identically,
leaving only `-(y * (Real.cos T0 * Real.sin T0))`. -/
lemma unitaryRadian_velocity_re_00 (A0 T0 B0 G0 x y z w : ℝ) :
    (star (unitaryRadianMatrix A0 T0 B0 G0 0 0) *
        unitaryRadianVelocity A0 T0 B0 G0 x y z w 0 0).re =
      -(y * (Real.cos T0 * Real.sin T0)) := by
  change (star (radianPhase (A0 + B0) * (Real.cos T0 : ℂ)) *
    (radianPhase (A0 + B0) *
      (Complex.I * ((x + z : ℝ) : ℂ) * (Real.cos T0 : ℂ) -
        (y : ℂ) * (Real.sin T0 : ℂ)))).re = _
  exact phase_velocity_re_00 (radianPhase (A0 + B0))
    (Real.cos T0) (Real.sin T0) (x + z) y (SignedSeed.phase_normSq (A0 + B0))

/-- All 9 seed columns of `Fin.append 0 signedSeedSmallFlatWeights ᵥ* signedSeedStageAJacobian`
vanish identically. -/
theorem signedSeedStageAJacobian_small_vecMul_seed
    (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  dsimp only [signedSeedStageAJacobian]
  rw [stageAJacobian_vecMul_seed]
  simp only [zero_mul, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero]

private lemma signedSeedStageAJacobian_small_vecMul_theta_aux
    (A0 T0 B0 G0 : ℝ) (k : Fin 4) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 k) =
        -3 * (star (unitaryRadianMatrix A0 T0 B0 G0 0 1) *
          unitaryRadianBasisVelocity A0 T0 B0 G0 k 0 1).re := by
  dsimp only [signedSeedStageAJacobian, signedSeedSmallFlatWeights]
  rw [stageAJacobian_vecMul_theta, sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedSmallRow0Weights, signedSeedComparisonFlat,
    signedSeedJTheta, signedSeedVelocityMatrix, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, zero_add]
  have hPair := paired_velocity_re_02_03
    (unitaryRadianMatrix A0 T0 B0 G0)
    (unitaryRadianBasisVelocity A0 T0 B0 G0 k)
  linarith [hPair]

theorem signedSeedStageAJacobian_small_vecMul_theta_zero (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (0 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_small_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity, Matrix.cons_val_zero]
  rw [unitaryRadian_velocity_re_01]
  ring

theorem signedSeedStageAJacobian_small_vecMul_theta_one (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (1 : Fin 4)) = -3 * (Real.sin T0 * Real.cos T0) := by
  rw [signedSeedStageAJacobian_small_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [unitaryRadian_velocity_re_01]
  ring

theorem signedSeedStageAJacobian_small_vecMul_theta_two (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (2 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_small_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [unitaryRadian_velocity_re_01]
  ring

theorem signedSeedStageAJacobian_small_vecMul_theta_three (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedSmallFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (3 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_small_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [unitaryRadian_velocity_re_01]
  ring

/-- Exact linear support of `signedSeedStageAJacobian` under `signedSeedSmallFlatWeights`:
only column 10 (`theta 1`) survives. -/
theorem signedSeedStageAJacobian_small_linearSupport (A0 T0 B0 G0 Rs h : ℝ) :
    stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
      (fun _ => 0) signedSeedSmallFlatWeights Rs h =
        h * |-3 * (Real.sin T0 * Real.cos T0)| := by
  dsimp only [stageALinearSupport]
  simp only [signedSeedStageAJacobian_small_vecMul_seed,
    zero_sq, Finset.sum_const_zero, Real.sqrt_zero, mul_zero,
    Fin.sum_univ_four,
    signedSeedStageAJacobian_small_vecMul_theta_zero,
    signedSeedStageAJacobian_small_vecMul_theta_one,
    signedSeedStageAJacobian_small_vecMul_theta_two,
    signedSeedStageAJacobian_small_vecMul_theta_three,
    abs_zero, zero_add, add_zero]

/-- Exact constant defect of the signed seed comparison under `signedSeedSmallFlatWeights`. -/
theorem signedSeedStageAJacobian_small_constantDefect (A0 T0 B0 G0 : ℝ) :
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedSmallFlatWeights =
        3 / 4 - 3 / 2 * Real.sin T0 ^ 2 := by
  dsimp only [stageAConstantDefect, signedSeedSmallFlatWeights]
  rw [sum_row0FlatVector_mul]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_four,
    signedSeedSmallRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hPair :
      Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 2) +
        Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 3) =
      1 / 2 + 3 * Real.sin T0 ^ 2 := by
    rw [SignedSeed.comparison_02, SignedSeed.comparison_03,
      SignedSeed.paired_energy, SignedSeed.unitary_01_normSq]
  linarith [hPair]

/-- Exact remainder support of the signed seed comparison under `signedSeedSmallFlatWeights`. -/
theorem signedSeedStageAJacobian_small_remainderSupport (A0 T0 B0 G0 Rs Er : ℝ) :
    stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedSmallFlatWeights Rs Er =
        Er * Real.sqrt (1 / 2 + 3 * Real.sin T0 ^ 2) := by
  dsimp only [stageARemainderSupport, signedSeedSmallFlatWeights]
  rw [sum_row0FlatVector_sq_mul, Fin.sum_univ_four]
  simp only [zero_sq, neg_one_sq, mul_zero, mul_one, add_zero, zero_add,
    Real.sqrt_zero, signedSeedSmallRow0Weights, signedSeedComparisonFlat,
    flattenMatrix4, Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hPair :
      Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 2) +
        Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 3) =
      1 / 2 + 3 * Real.sin T0 ^ 2 := by
    rw [SignedSeed.comparison_02, SignedSeed.comparison_03,
      SignedSeed.paired_energy, SignedSeed.unitary_01_normSq]
  rw [hPair]

private lemma abs_sin_cos_le_one (t : ℝ) :
    |Real.sin t| ≤ 1 ∧ |Real.cos t| ≤ 1 := by
  have hId := Real.sin_sq_add_cos_sq t
  have hSinSq : |Real.sin t| ^ 2 ≤ 1 := by
    nlinarith [sq_abs (Real.sin t), sq_nonneg (Real.cos t)]
  have hCosSq : |Real.cos t| ^ 2 ≤ 1 := by
    nlinarith [sq_abs (Real.cos t), sq_nonneg (Real.sin t)]
  constructor
  · nlinarith [abs_nonneg (Real.sin t)]
  · nlinarith [abs_nonneg (Real.cos t)]

/-- On the small-mixing slab `|T0| ≤ 7 / 12` with positive cell widths
`Rs ≤ 1 / 32`, `h ≤ π / 256`, `Er ≤ 1 / 8`, and `z2 ≤ (1 / 8) ^ 2`, the
20×13 Stage-A Jacobian certificate has a strict rational margin `≥ 37 / 768 > 0`. -/
theorem signedSeedStageAJacobian_small_margin_positive
    (A0 T0 B0 G0 Rs h Er z2 : ℝ)
    (hT0 : |T0| ≤ 7 / 12)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights Rs h +
      stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights Rs Er +
      1 * z2 / 2 + 37 / 768 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedSmallFlatWeights := by
  have hSinAbs : |Real.sin T0| ≤ 7 / 12 :=
    (Real.abs_sin_le_abs (x := T0)).trans hT0
  have hSinSq : Real.sin T0 ^ 2 ≤ (7 / 12 : ℝ) ^ 2 := by
    nlinarith [sq_abs (Real.sin T0), abs_nonneg (Real.sin T0)]
  have hCosAbs : |Real.cos T0| ≤ 1 := (abs_sin_cos_le_one T0).2
  have hProdAbs : |-3 * (Real.sin T0 * Real.cos T0)| ≤ 7 / 4 := by
    rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
    nlinarith [abs_nonneg (Real.sin T0), abs_nonneg (Real.cos T0)]
  have hhBound : h ≤ 1 / 64 := by
    linarith [Real.pi_lt_four]
  have hLinear :
      stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights Rs h ≤ 7 / 256 := by
    rw [signedSeedStageAJacobian_small_linearSupport]
    nlinarith [abs_nonneg (-3 * (Real.sin T0 * Real.cos T0))]
  have hSqrt : Real.sqrt (1 / 2 + 3 * Real.sin T0 ^ 2) ≤ 5 / 4 := by
    calc
      Real.sqrt (1 / 2 + 3 * Real.sin T0 ^ 2) ≤
          Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hSinSq])
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  have hRem :
      stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights Rs Er ≤ 5 / 32 := by
    rw [signedSeedStageAJacobian_small_remainderSupport]
    nlinarith [Real.sqrt_nonneg (1 / 2 + 3 * Real.sin T0 ^ 2)]
  have hDefect :
      23 / 96 ≤ stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
        (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedSmallFlatWeights := by
    rw [signedSeedStageAJacobian_small_constantDefect]
    linarith [hSinSq]
  linarith

/-- Positive-width cell exclusion on the small-mixing slab (`|T0| ≤ 7 / 12`)
certified directly by the 20×13 Stage-A Jacobian `signedSeedStageAJacobian`. -/
theorem signed_seed_small_mixing_stage_a_excluded
    (A0 T0 B0 G0 : ℝ)
    (Dactual : Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er z2 : ℝ)
    (hT0 : |T0| ≤ 7 / 12)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - signedSeedComparisonFlat A0 T0 B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 T0 B0 G0) s theta i)) ≤ Er ^ 2)
    (hz2 : z2 ≤ (1 / 8) ^ 2)
    (hZ : (∑ i : Fin 16,
      Complex.normSq (Dactual i - signedSeedComparisonFlat A0 T0 B0 G0 i)) ≤ z2) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  have hMargin := signedSeedStageAJacobian_small_margin_positive
    A0 T0 B0 G0 Rs h Er z2 hT0 hh0 hh hEr0 hEr hz2
  exact not_stage_a_cell_of_jacobian_certificate
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0) Dactual
    (fun _ _ => 0) (signedSeedJTheta A0 T0 B0 G0)
    (fun _ => 0) signedSeedSmallFlatWeights s theta
    Rs h Er 1 z2 ha SignedSeed.signs_unit SignedSeed.signs_unit
    hRs hSeed hTheta hExactX hExactY hEr0 hRem
    (by norm_num) signedSeedSmallFlatWeights_neg_le_one hZ
    (by dsimp only [signedSeedStageAJacobian] at hMargin; linarith [hMargin])

/-- Concrete positive-width cell exclusion (`Rs = 1/32, h = π/256`) for any
off-diagonal mixing index `j : Fin 64` with `j.val ≤ 23` (such as `j = 0`)
via the 20×13 Stage-A Jacobian certificate. -/
theorem signed_seed_cell_stage_a_excluded
    (j : Fin 64) (hj : j.val ≤ 23)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  intro hFlat
  have hFlat16 : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 Dactual i) = 1 :=
    flattenMatrix4_normSq_eq_one Dactual hFlat
  have hZ16 :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 Dactual i -
          signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i =
        flattenMatrix4
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i :=
      flattenMatrix4_sub Dactual
        (SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hZ
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  exact signed_seed_small_mixing_stage_a_excluded
    A0 (SignedSeed.mixAngle j) B0 G0 (flattenMatrix4 Dactual) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) ((1 / 8) ^ 2)
    (SignedSeed.mixing_left j hj) (by norm_num) hSeed hh0 (le_refl _)
    hTheta hExactX hExactY (by norm_num) (le_refl _) hRem (le_refl _) hZ16 hFlat16

/-! ## Large-Mixing Slab (`|π / 2 - T0| ≤ 7 / 12`) and Unified 48-Bin Certificate -/

/-- All 9 seed columns of `Fin.append 0 signedSeedLargeFlatWeights ᵥ* signedSeedStageAJacobian`
vanish identically. -/
theorem signedSeedStageAJacobian_large_vecMul_seed
    (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  dsimp only [signedSeedStageAJacobian]
  rw [stageAJacobian_vecMul_seed]
  simp only [zero_mul, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero]

private lemma signedSeedStageAJacobian_large_vecMul_theta_aux
    (A0 T0 B0 G0 : ℝ) (k : Fin 4) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 k) =
        -3 * (star (unitaryRadianMatrix A0 T0 B0 G0 0 0) *
          unitaryRadianBasisVelocity A0 T0 B0 G0 k 0 0).re := by
  dsimp only [signedSeedStageAJacobian, signedSeedLargeFlatWeights]
  rw [stageAJacobian_vecMul_theta, sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedLargeRow0Weights, signedSeedComparisonFlat,
    signedSeedJTheta, signedSeedVelocityMatrix, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero]
  have hPair := paired_velocity_re_00_01
    (unitaryRadianMatrix A0 T0 B0 G0)
    (unitaryRadianBasisVelocity A0 T0 B0 G0 k)
  linarith [hPair]

theorem signedSeedStageAJacobian_large_vecMul_theta_zero (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (0 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_large_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity, Matrix.cons_val_zero]
  rw [unitaryRadian_velocity_re_00]
  ring

theorem signedSeedStageAJacobian_large_vecMul_theta_one (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (1 : Fin 4)) = 3 * (Real.cos T0 * Real.sin T0) := by
  rw [signedSeedStageAJacobian_large_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [unitaryRadian_velocity_re_00]
  ring

theorem signedSeedStageAJacobian_large_vecMul_theta_two (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (2 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_large_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [unitaryRadian_velocity_re_00]
  ring

theorem signedSeedStageAJacobian_large_vecMul_theta_three (A0 T0 B0 G0 : ℝ) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) signedSeedLargeFlatWeights ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 (3 : Fin 4)) = 0 := by
  rw [signedSeedStageAJacobian_large_vecMul_theta_aux]
  dsimp only [unitaryRadianBasisVelocity]
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [unitaryRadian_velocity_re_00]
  ring

/-- Exact linear support of `signedSeedStageAJacobian` under `signedSeedLargeFlatWeights`:
only column 10 (`theta 1`) survives. -/
theorem signedSeedStageAJacobian_large_linearSupport (A0 T0 B0 G0 Rs h : ℝ) :
    stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
      (fun _ => 0) signedSeedLargeFlatWeights Rs h =
        h * |3 * (Real.cos T0 * Real.sin T0)| := by
  dsimp only [stageALinearSupport]
  simp only [signedSeedStageAJacobian_large_vecMul_seed,
    zero_sq, Finset.sum_const_zero, Real.sqrt_zero, mul_zero,
    Fin.sum_univ_four,
    signedSeedStageAJacobian_large_vecMul_theta_zero,
    signedSeedStageAJacobian_large_vecMul_theta_one,
    signedSeedStageAJacobian_large_vecMul_theta_two,
    signedSeedStageAJacobian_large_vecMul_theta_three,
    abs_zero, zero_add, add_zero]

/-- Exact constant defect of the signed seed comparison under `signedSeedLargeFlatWeights`. -/
theorem signedSeedStageAJacobian_large_constantDefect (A0 T0 B0 G0 : ℝ) :
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedLargeFlatWeights =
        3 / 4 - 3 / 2 * Real.cos T0 ^ 2 := by
  dsimp only [stageAConstantDefect, signedSeedLargeFlatWeights]
  rw [sum_row0FlatVector_mul]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_four,
    signedSeedLargeRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hPair :
      Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 0) +
        Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 1) =
      1 / 2 + 3 * Real.cos T0 ^ 2 := by
    rw [SignedSeed.comparison_00, SignedSeed.comparison_01,
      SignedSeed.paired_energy, SignedSeed.unitary_00_normSq]
  linarith [hPair]

/-- Exact remainder support of the signed seed comparison under `signedSeedLargeFlatWeights`. -/
theorem signedSeedStageAJacobian_large_remainderSupport (A0 T0 B0 G0 Rs Er : ℝ) :
    stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedLargeFlatWeights Rs Er =
        Er * Real.sqrt (1 / 2 + 3 * Real.cos T0 ^ 2) := by
  dsimp only [stageARemainderSupport, signedSeedLargeFlatWeights]
  rw [sum_row0FlatVector_sq_mul, Fin.sum_univ_four]
  simp only [zero_sq, neg_one_sq, mul_zero, mul_one, add_zero, zero_add,
    Real.sqrt_zero, signedSeedLargeRow0Weights, signedSeedComparisonFlat,
    flattenMatrix4, Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hPair :
      Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 0) +
        Complex.normSq (SignedSeed.comparison (unitaryRadianMatrix A0 T0 B0 G0) 0 1) =
      1 / 2 + 3 * Real.cos T0 ^ 2 := by
    rw [SignedSeed.comparison_00, SignedSeed.comparison_01,
      SignedSeed.paired_energy, SignedSeed.unitary_00_normSq]
  rw [hPair]

/-- On the large-mixing slab `|Real.pi / 2 - T0| ≤ 7 / 12` with positive cell widths
`Rs ≤ 1 / 32`, `h ≤ π / 256`, `Er ≤ 1 / 8`, and `z2 ≤ (1 / 8) ^ 2`, the
20×13 Stage-A Jacobian certificate has a strict rational margin `≥ 37 / 768 > 0`. -/
theorem signedSeedStageAJacobian_large_margin_positive
    (A0 T0 B0 G0 Rs h Er z2 : ℝ)
    (hT0 : |Real.pi / 2 - T0| ≤ 7 / 12)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights Rs h +
      stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights Rs Er +
      1 * z2 / 2 + 37 / 768 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 T0 B0 G0)
      (fun _ => 0) signedSeedLargeFlatWeights := by
  have hCosAbs : |Real.cos T0| ≤ 7 / 12 := by
    have hs := (Real.abs_sin_le_abs (x := Real.pi / 2 - T0)).trans hT0
    rwa [Real.sin_pi_div_two_sub] at hs
  have hCosSq : Real.cos T0 ^ 2 ≤ (7 / 12 : ℝ) ^ 2 := by
    nlinarith [sq_abs (Real.cos T0), abs_nonneg (Real.cos T0)]
  have hSinAbs : |Real.sin T0| ≤ 1 := (abs_sin_cos_le_one T0).1
  have hProdAbs : |3 * (Real.cos T0 * Real.sin T0)| ≤ 7 / 4 := by
    rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    nlinarith [abs_nonneg (Real.cos T0), abs_nonneg (Real.sin T0)]
  have hhBound : h ≤ 1 / 64 := by
    linarith [Real.pi_lt_four]
  have hLinear :
      stageALinearSupport (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights Rs h ≤ 7 / 256 := by
    rw [signedSeedStageAJacobian_large_linearSupport]
    nlinarith [abs_nonneg (3 * (Real.cos T0 * Real.sin T0))]
  have hSqrt : Real.sqrt (1 / 2 + 3 * Real.cos T0 ^ 2) ≤ 5 / 4 := by
    calc
      Real.sqrt (1 / 2 + 3 * Real.cos T0 ^ 2) ≤
          Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [hCosSq])
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  have hRem :
      stageARemainderSupport (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights Rs Er ≤ 5 / 32 := by
    rw [signedSeedStageAJacobian_large_remainderSupport]
    nlinarith [Real.sqrt_nonneg (1 / 2 + 3 * Real.cos T0 ^ 2)]
  have hDefect :
      23 / 96 ≤ stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
        (signedSeedComparisonFlat A0 T0 B0 G0)
        (fun _ => 0) signedSeedLargeFlatWeights := by
    rw [signedSeedStageAJacobian_large_constantDefect]
    linarith [hCosSq]
  linarith

/-- Positive-width cell exclusion on the large-mixing slab (`|Real.pi / 2 - T0| ≤ 7 / 12`)
certified directly by the 20×13 Stage-A Jacobian `signedSeedStageAJacobian`. -/
theorem signed_seed_large_mixing_stage_a_excluded
    (A0 T0 B0 G0 : ℝ)
    (Dactual : Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er z2 : ℝ)
    (hT0 : |Real.pi / 2 - T0| ≤ 7 / 12)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, SignedSeed.signs j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - signedSeedComparisonFlat A0 T0 B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 T0 B0 G0) s theta i)) ≤ Er ^ 2)
    (hz2 : z2 ≤ (1 / 8) ^ 2)
    (hZ : (∑ i : Fin 16,
      Complex.normSq (Dactual i - signedSeedComparisonFlat A0 T0 B0 G0 i)) ≤ z2) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  have hMargin := signedSeedStageAJacobian_large_margin_positive
    A0 T0 B0 G0 Rs h Er z2 hT0 hh0 hh hEr0 hEr hz2
  exact not_stage_a_cell_of_jacobian_certificate
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0) Dactual
    (fun _ _ => 0) (signedSeedJTheta A0 T0 B0 G0)
    (fun _ => 0) signedSeedLargeFlatWeights s theta
    Rs h Er 1 z2 ha SignedSeed.signs_unit SignedSeed.signs_unit
    hRs hSeed hTheta hExactX hExactY hEr0 hRem
    (by norm_num) signedSeedLargeFlatWeights_neg_le_one hZ
    (by dsimp only [signedSeedStageAJacobian] at hMargin; linarith [hMargin])

/-- Concrete positive-width cell exclusion (`Rs = 1/32, h = π/256`) for any
off-diagonal mixing index `j : Fin 64` with `40 ≤ j.val` (such as `j = ⟨63, by decide⟩`)
via the 20×13 Stage-A Jacobian certificate. -/
theorem signed_seed_large_cell_stage_a_excluded
    (j : Fin 64) (hj : 40 ≤ j.val)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  intro hFlat
  have hFlat16 : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 Dactual i) = 1 :=
    flattenMatrix4_normSq_eq_one Dactual hFlat
  have hZ16 :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 Dactual i -
          signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i =
        flattenMatrix4
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i :=
      flattenMatrix4_sub Dactual
        (SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hZ
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  exact signed_seed_large_mixing_stage_a_excluded
    A0 (SignedSeed.mixAngle j) B0 G0 (flattenMatrix4 Dactual) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) ((1 / 8) ^ 2)
    (SignedSeed.mixing_right j hj) (by norm_num) hSeed hh0 (le_refl _)
    hTheta hExactX hExactY (by norm_num) (le_refl _) hRem (le_refl _) hZ16 hFlat16

/-- Unified dual flat weights in `Fin 16 → ℝ` for any mixing bin `j : Fin 64`:
selects `signedSeedSmallFlatWeights` on `j.val ≤ 23` and
`signedSeedLargeFlatWeights` otherwise (`40 ≤ j.val`). -/
def signedSeedBinFlatWeights (j : Fin 64) : Fin 16 → ℝ :=
  if j.val ≤ 23 then signedSeedSmallFlatWeights else signedSeedLargeFlatWeights

lemma signedSeedBinFlatWeights_neg_le_one (j : Fin 64) (i : Fin 16) :
    -signedSeedBinFlatWeights j i ≤ 1 := by
  by_cases hj : j.val ≤ 23
  · simp only [signedSeedBinFlatWeights, if_pos hj]
    exact signedSeedSmallFlatWeights_neg_le_one i
  · simp only [signedSeedBinFlatWeights, if_neg hj]
    exact signedSeedLargeFlatWeights_neg_le_one i

/-- For every rejected mixing slice `j : Fin 64` with `SignedSeed.rejectMixing j = true`
(all 48 bins with `j.val ≤ 23` or `40 ≤ j.val`), the concrete 20×13 Stage-A Jacobian
certificate under `signedSeedBinFlatWeights j` has a uniform strict rational margin
`≥ 37 / 768 > 0`. -/
theorem signedSeedStageAJacobian_rejected_margin_positive
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 Rs h Er z2 : ℝ)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport
        (signedSeedStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) Rs h +
      stageARemainderSupport
        (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) Rs Er +
      1 * z2 / 2 + 37 / 768 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
      (fun _ => 0) (signedSeedBinFlatWeights j) := by
  rcases of_decide_eq_true hj with hl | hr
  · simp only [signedSeedBinFlatWeights, if_pos hl]
    exact signedSeedStageAJacobian_small_margin_positive
      A0 (SignedSeed.mixAngle j) B0 G0 Rs h Er z2
      (SignedSeed.mixing_left j hl) hh0 hh hEr0 hEr hz2
  · have hNotLeft : ¬ j.val ≤ 23 := by omega
    simp only [signedSeedBinFlatWeights, if_neg hNotLeft]
    exact signedSeedStageAJacobian_large_margin_positive
      A0 (SignedSeed.mixAngle j) B0 G0 Rs h Er z2
      (SignedSeed.mixing_right j hr) hh0 hh hEr0 hEr hz2

/-- Unified concrete positive-width cell exclusion (`Rs = 1/32, h = π/256`) across
all 48 rejected off-diagonal mixing slices `j : Fin 64` with
`SignedSeed.rejectMixing j = true` (`j.val ≤ 23` or `40 ≤ j.val`) certified by
the 20×13 Stage-A Jacobian. -/
theorem signed_seed_rejected_cell_stage_a_excluded
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  rcases of_decide_eq_true hj with hl | hr
  · exact signed_seed_cell_stage_a_excluded j hl
      A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ
  · exact signed_seed_large_cell_stage_a_excluded j hr
      A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-! ## Coupled `--` Seed-Row Mode Certificate (`x = ![-3/2, 0, 0, 0]`) -/

/-- Nonzero first-order seed perturbation aligned with the `--` seed row
`stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs 0`. -/
noncomputable def signedSeedCoupledJSeed (k : Fin 9) (_i : Fin 16) : ℂ :=
  (((3 / 2 : ℝ) *
    stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs 0 k : ℝ) : ℂ)

/-- Nonzero dual seed multiplier `x = ![-3/2, 0, 0, 0]` cancelling the coupled
16×9 seed-to-flat Jacobian block against Row 0 of `stageASeedJacobianRow`. -/
noncomputable def signedSeedCoupledSeedWeights : Fin 4 → ℝ := ![-3 / 2, 0, 0, 0]

/-- Concrete 20×13 Stage-A Jacobian matrix at the signed seed with nonzero
coupled seed-to-flat block `signedSeedCoupledJSeed` and angular velocity
block `signedSeedJTheta`. -/
noncomputable def signedSeedCoupledStageAJacobian (A0 T0 B0 G0 : ℝ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  stageAJacobian (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0)
    signedSeedCoupledJSeed
    (signedSeedJTheta A0 T0 B0 G0)

lemma signedSeedCoupledJSeed_align (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9) :
    (star (D i) * signedSeedCoupledJSeed k i).re =
      (3 / 2 * (D i).re) *
        stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs 0 k := by
  dsimp only [signedSeedCoupledJSeed]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero]
  ring

lemma signedSeed_comparison_re_00_01 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (SignedSeed.comparison U 0 0).re + (SignedSeed.comparison U 0 1).re = -1 := by
  rw [← Complex.add_re, SignedSeed.comparison_00, SignedSeed.comparison_01]
  have hSum :
      (-1 / 2 + (Real.sqrt 6 : ℂ) / 2 * U 0 0) +
        (-1 / 2 - (Real.sqrt 6 : ℂ) / 2 * U 0 0) = (-1 : ℂ) := by ring
  rw [hSum]
  norm_num

lemma signedSeed_comparison_re_02_03 (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (SignedSeed.comparison U 0 2).re + (SignedSeed.comparison U 0 3).re = -1 := by
  rw [← Complex.add_re, SignedSeed.comparison_02, SignedSeed.comparison_03]
  have hSum :
      (-1 / 2 + (Real.sqrt 6 : ℂ) / 2 * U 0 1) +
        (-1 / 2 - (Real.sqrt 6 : ℂ) / 2 * U 0 1) = (-1 : ℂ) := by ring
  rw [hSum]
  norm_num

lemma signedSeedSmallFlatWeights_sum_re (A0 T0 B0 G0 : ℝ) :
    -∑ i : Fin 16,
        signedSeedSmallFlatWeights i *
          (3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -3 / 2 := by
  dsimp only [signedSeedSmallFlatWeights]
  rw [sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedSmallRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, zero_add]
  have hRe := signedSeed_comparison_re_02_03 (unitaryRadianMatrix A0 T0 B0 G0)
  linarith [hRe]

lemma signedSeedLargeFlatWeights_sum_re (A0 T0 B0 G0 : ℝ) :
    -∑ i : Fin 16,
        signedSeedLargeFlatWeights i *
          (3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -3 / 2 := by
  dsimp only [signedSeedLargeFlatWeights]
  rw [sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedLargeRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero]
  have hRe := signedSeed_comparison_re_00_01 (unitaryRadianMatrix A0 T0 B0 G0)
  linarith [hRe]

lemma signedSeedBinFlatWeights_sum_re (j : Fin 64) (A0 T0 B0 G0 : ℝ) :
    -∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -3 / 2 := by
  by_cases hj : j.val ≤ 23
  · simp only [signedSeedBinFlatWeights, if_pos hj]
    exact signedSeedSmallFlatWeights_sum_re A0 T0 B0 G0
  · simp only [signedSeedBinFlatWeights, if_neg hj]
    exact signedSeedLargeFlatWeights_sum_re A0 T0 B0 G0

/-- All 9 seed columns of `Fin.append signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) ᵥ* signedSeedCoupledStageAJacobian`
cancel identically to zero by `stageAJacobian_seed_row_cancellation`. -/
theorem signedSeedCoupledStageAJacobian_vecMul_seed
    (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) ᵥ*
        signedSeedCoupledStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  dsimp only [signedSeedCoupledStageAJacobian]
  have hWeights :
      signedSeedCoupledSeedWeights =
        ![-∑ i : Fin 16,
            signedSeedBinFlatWeights j i *
              (3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re),
          0, 0, 0] := by
    rw [signedSeedBinFlatWeights_sum_re j A0 T0 B0 G0]
    rfl
  rw [hWeights]
  exact stageAJacobian_seed_row_cancellation
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0)
    signedSeedCoupledJSeed
    (signedSeedJTheta A0 T0 B0 G0)
    (fun i => 3 / 2 * (signedSeedComparisonFlat A0 T0 B0 G0 i).re)
    (signedSeedBinFlatWeights j)
    (signedSeedCoupledJSeed_align (signedSeedComparisonFlat A0 T0 B0 G0))
    k

theorem signedSeedCoupledStageAJacobian_vecMul_theta_eq
    (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 4) :
    (Fin.append signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) ᵥ*
        signedSeedCoupledStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 k) =
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) (signedSeedBinFlatWeights j) ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 k) := by
  dsimp only [signedSeedCoupledStageAJacobian, signedSeedStageAJacobian]
  rw [stageAJacobian_vecMul_theta, stageAJacobian_vecMul_theta]

theorem signedSeedStageAJacobian_bin_vecMul_seed
    (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) (signedSeedBinFlatWeights j) ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  by_cases hj : j.val ≤ 23
  · simp only [signedSeedBinFlatWeights, if_pos hj]
    exact signedSeedStageAJacobian_small_vecMul_seed A0 T0 B0 G0 k
  · simp only [signedSeedBinFlatWeights, if_neg hj]
    exact signedSeedStageAJacobian_large_vecMul_seed A0 T0 B0 G0 k

theorem signedSeedCoupledStageAJacobian_linearSupport_eq
    (j : Fin 64) (A0 T0 B0 G0 Rs h : ℝ) :
    stageALinearSupport
        (signedSeedCoupledStageAJacobian A0 T0 B0 G0)
        signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) Rs h =
      stageALinearSupport
        (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) Rs h := by
  dsimp only [stageALinearSupport]
  simp only [signedSeedCoupledStageAJacobian_vecMul_seed,
    signedSeedStageAJacobian_bin_vecMul_seed,
    signedSeedCoupledStageAJacobian_vecMul_theta_eq]

theorem signedSeedCoupledStageAJacobian_constantDefect_eq
    (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) :
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      D signedSeedCoupledSeedWeights y =
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      D (fun _ => 0) y := by
  dsimp only [stageAConstantDefect]
  simp only [signedSeed_stageASeedConstant_zero, mul_zero,
    Finset.sum_const_zero, zero_add]

theorem signedSeedCoupledSeedWeights_remainder_term (Rs : ℝ) :
    (Rs ^ 2 / 2) *
      (Real.sqrt
        (signedSeedCoupledSeedWeights 0 ^ 2 + signedSeedCoupledSeedWeights 1 ^ 2) +
        Real.sqrt
          (signedSeedCoupledSeedWeights 2 ^ 2 + signedSeedCoupledSeedWeights 3 ^ 2)) =
      (3 / 4) * Rs ^ 2 := by
  dsimp only [signedSeedCoupledSeedWeights]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_sq, add_zero, Real.sqrt_zero]
  have hSq : (-3 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by ring
  rw [hSq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  ring

/-- Remainder support identity for `signedSeedCoupledSeedWeights = ![-3/2, 0, 0, 0]`:
adds the exact quadratic seed remainder term `(3 / 4) * Rs ^ 2` to the flat remainder support. -/
theorem signedSeedCoupledStageAJacobian_remainderSupport
    (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs Er : ℝ) :
    stageARemainderSupport D signedSeedCoupledSeedWeights y Rs Er =
      (3 / 4) * Rs ^ 2 + stageARemainderSupport D (fun _ => 0) y Rs Er := by
  dsimp only [stageARemainderSupport]
  rw [signedSeedCoupledSeedWeights_remainder_term]
  simp only [zero_sq, add_zero, Real.sqrt_zero, mul_zero, zero_add]

/-- Across all 48 rejected mixing bins (`SignedSeed.rejectMixing j = true`),
the coupled 20×13 Stage-A Jacobian certificate with nonzero seed multiplier
`x = ![-3/2, 0, 0, 0]` has an exact uniform positive rational margin
`37 / 768 - 3 / 4096 = 583 / 12288 > 0`. -/
theorem signedSeedCoupledStageAJacobian_rejected_margin_positive
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 Rs h Er z2 : ℝ)
    (hRs0 : 0 ≤ Rs) (hRs : Rs ≤ 1 / 32)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport
        (signedSeedCoupledStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) Rs h +
      stageARemainderSupport
        (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
        signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) Rs Er +
      1 * z2 / 2 + 583 / 12288 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
      signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) := by
  rw [signedSeedCoupledStageAJacobian_linearSupport_eq,
    signedSeedCoupledStageAJacobian_remainderSupport,
    signedSeedCoupledStageAJacobian_constantDefect_eq]
  have hRsSq : Rs ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
  have hBase := signedSeedStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 Rs h Er z2 hh0 hh hEr0 hEr hz2
  linarith

/-- Positive-width cell exclusion (`Rs = 1/32, h = π/256`) across all 48 rejected
mixing bins (`SignedSeed.rejectMixing j = true`) under the coupled `--` mode
seed perturbation `signedSeedCoupledJSeed` and nonzero seed multiplier
`x = signedSeedCoupledSeedWeights = ![-3/2, 0, 0, 0]`. -/
theorem signed_seed_coupled_rejected_cell_stage_a_excluded
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation signedSeedCoupledJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  intro hFlat
  have hFlat16 : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 Dactual i) = 1 :=
    flattenMatrix4_normSq_eq_one Dactual hFlat
  have hZ16 :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 Dactual i -
          signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i =
        flattenMatrix4
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i :=
      flattenMatrix4_sub Dactual
        (SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hZ
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  have hMargin := signedSeedCoupledStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 (1 / 32) (Real.pi / 256) (1 / 8) ((1 / 8) ^ 2)
    (by norm_num) (le_refl _) hh0 (le_refl _) (by norm_num) (le_refl _) (le_refl _)
  exact not_stage_a_cell_of_jacobian_certificate
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    (flattenMatrix4 Dactual)
    signedSeedCoupledJSeed
    (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0)
    signedSeedCoupledSeedWeights (signedSeedBinFlatWeights j) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) 1 ((1 / 8) ^ 2)
    ha SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hSeed hTheta hExactX hExactY (by norm_num) hRem
    (by norm_num) (signedSeedBinFlatWeights_neg_le_one j) hZ16
    (by dsimp only [signedSeedCoupledStageAJacobian] at hMargin; linarith [hMargin])
    hFlat16

/-! ## General 4-Mode Signed-Seed Certificate and Simultaneous 2-Mode `(b, c)` Rejection -/

/-- General 4-mode first-order seed perturbation aligned with all four rows of
`stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs` with mode weights `w : Fin 4 → ℝ`. -/
noncomputable def signedSeedFourModeJSeed (w : Fin 4 → ℝ) (k : Fin 9) (_i : Fin 16) : ℂ :=
  ((∑ r : Fin 4, w r *
    stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs r k : ℝ) : ℂ)

/-- Concrete 20×13 Stage-A Jacobian matrix at the signed seed with 4-mode
seed-to-flat perturbation `signedSeedFourModeJSeed w` and angular velocity
block `signedSeedJTheta`. -/
noncomputable def signedSeedFourModeStageAJacobian (w : Fin 4 → ℝ) (A0 T0 B0 G0 : ℝ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  stageAJacobian (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0)
    (signedSeedFourModeJSeed w)
    (signedSeedJTheta A0 T0 B0 G0)

lemma signedSeedFourModeJSeed_align
    (w : Fin 4 → ℝ) (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9) :
    (star (D i) * signedSeedFourModeJSeed w k i).re =
      ∑ r : Fin 4, (w r * (D i).re) *
        stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs r k := by
  dsimp only [signedSeedFourModeJSeed]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma signedSeedSmallFlatWeights_sum_re_one (A0 T0 B0 G0 : ℝ) :
    (∑ i : Fin 16,
        signedSeedSmallFlatWeights i *
          (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = 1 := by
  dsimp only [signedSeedSmallFlatWeights]
  rw [sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedSmallRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, zero_add]
  have hRe := signedSeed_comparison_re_02_03 (unitaryRadianMatrix A0 T0 B0 G0)
  linarith [hRe]

lemma signedSeedLargeFlatWeights_sum_re_one (A0 T0 B0 G0 : ℝ) :
    (∑ i : Fin 16,
        signedSeedLargeFlatWeights i *
          (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = 1 := by
  dsimp only [signedSeedLargeFlatWeights]
  rw [sum_row0FlatVector_mul, Fin.sum_univ_four]
  simp only [signedSeedLargeRow0Weights, signedSeedComparisonFlat, flattenMatrix4,
    Fin.append_left, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero]
  have hRe := signedSeed_comparison_re_00_01 (unitaryRadianMatrix A0 T0 B0 G0)
  linarith [hRe]

lemma signedSeedBinFlatWeights_sum_re_one (j : Fin 64) (A0 T0 B0 G0 : ℝ) :
    (∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = 1 := by
  by_cases hj : j.val ≤ 23
  · simp only [signedSeedBinFlatWeights, if_pos hj]
    exact signedSeedSmallFlatWeights_sum_re_one A0 T0 B0 G0
  · simp only [signedSeedBinFlatWeights, if_neg hj]
    exact signedSeedLargeFlatWeights_sum_re_one A0 T0 B0 G0

lemma signedSeedBinFlatWeights_sum_fourMode
    (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 : ℝ) (r : Fin 4) :
    -∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (w r * (signedSeedComparisonFlat A0 T0 B0 G0 i).re) = -w r := by
  have hFactor :
      (∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (w r * (signedSeedComparisonFlat A0 T0 B0 G0 i).re)) =
      w r * (∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (signedSeedComparisonFlat A0 T0 B0 G0 i).re) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hFactor, signedSeedBinFlatWeights_sum_re_one, mul_one]

/-- All 9 seed columns of
`Fin.append (fun r => -w r) (signedSeedBinFlatWeights j) ᵥ* signedSeedFourModeStageAJacobian w A0 T0 B0 G0`
cancel identically to zero by `stageAJacobian_four_row_cancellation`. -/
theorem signedSeedFourModeStageAJacobian_vecMul_seed
    (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) ᵥ*
        signedSeedFourModeStageAJacobian w A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  dsimp only [signedSeedFourModeStageAJacobian]
  have hWeights :
      (fun r : Fin 4 => -w r) =
        (fun r : Fin 4 =>
          -∑ i : Fin 16,
            signedSeedBinFlatWeights j i *
              (w r * (signedSeedComparisonFlat A0 T0 B0 G0 i).re)) := by
    funext r
    exact (signedSeedBinFlatWeights_sum_fourMode w j A0 T0 B0 G0 r).symm
  rw [hWeights]
  exact stageAJacobian_four_row_cancellation
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 T0 B0 G0)
    (signedSeedFourModeJSeed w)
    (signedSeedJTheta A0 T0 B0 G0)
    (fun r i => w r * (signedSeedComparisonFlat A0 T0 B0 G0 i).re)
    (signedSeedBinFlatWeights j)
    (signedSeedFourModeJSeed_align w (signedSeedComparisonFlat A0 T0 B0 G0))
    k

theorem signedSeedFourModeStageAJacobian_vecMul_theta_eq
    (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 4) :
    (Fin.append (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) ᵥ*
        signedSeedFourModeStageAJacobian w A0 T0 B0 G0)
      (Fin.natAdd 9 k) =
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) (signedSeedBinFlatWeights j) ᵥ*
        signedSeedStageAJacobian A0 T0 B0 G0)
      (Fin.natAdd 9 k) := by
  dsimp only [signedSeedFourModeStageAJacobian, signedSeedStageAJacobian]
  rw [stageAJacobian_vecMul_theta, stageAJacobian_vecMul_theta]

theorem signedSeedFourModeStageAJacobian_linearSupport_eq
    (w : Fin 4 → ℝ) (j : Fin 64) (A0 T0 B0 G0 Rs h : ℝ) :
    stageALinearSupport
        (signedSeedFourModeStageAJacobian w A0 T0 B0 G0)
        (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) Rs h =
      stageALinearSupport
        (signedSeedStageAJacobian A0 T0 B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) Rs h := by
  dsimp only [stageALinearSupport]
  simp only [signedSeedFourModeStageAJacobian_vecMul_seed,
    signedSeedStageAJacobian_bin_vecMul_seed,
    signedSeedFourModeStageAJacobian_vecMul_theta_eq]

theorem signedSeedFourModeStageAJacobian_constantDefect_eq
    (D : Fin 16 → ℂ) (x : Fin 4 → ℝ) (y : Fin 16 → ℝ) :
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs D x y =
      stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs D (fun _ => 0) y := by
  dsimp only [stageAConstantDefect]
  simp only [signedSeed_stageASeedConstant_zero, mul_zero,
    Finset.sum_const_zero, zero_add]

/-- Mode weights `w = ![3/2, 0, 3/2, 0]` coupling both the `b`-block `--` seed row
(Row 0) and the `c`-block `--` seed row (Row 2) simultaneously. -/
noncomputable def signedSeedTwoModeRowWeights : Fin 4 → ℝ := ![3 / 2, 0, 3 / 2, 0]

/-- Dual seed multiplier `x = ![-3/2, 0, -3/2, 0]` cancelling both coupled `--`
seed rows (`r = 0` and `r = 2`) simultaneously. -/
noncomputable def signedSeedTwoModeWeights : Fin 4 → ℝ := ![-3 / 2, 0, -3 / 2, 0]

/-- Simultaneous 2-mode (`b` and `c` `--` modes) first-order seed perturbation. -/
noncomputable def signedSeedTwoModeJSeed : Fin 9 → Fin 16 → ℂ :=
  signedSeedFourModeJSeed signedSeedTwoModeRowWeights

/-- Concrete 20×13 Stage-A Jacobian matrix at the signed seed with simultaneous
2-mode (`b` and `c` `--` modes) seed-to-flat coupling. -/
noncomputable def signedSeedTwoModeStageAJacobian (A0 T0 B0 G0 : ℝ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  signedSeedFourModeStageAJacobian signedSeedTwoModeRowWeights A0 T0 B0 G0

lemma signedSeedTwoModeWeights_eq_neg :
    signedSeedTwoModeWeights = (fun r : Fin 4 => -signedSeedTwoModeRowWeights r) := by
  funext r
  fin_cases r <;>
    norm_num [signedSeedTwoModeWeights, signedSeedTwoModeRowWeights]

theorem signedSeedTwoModeStageAJacobian_vecMul_seed
    (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append signedSeedTwoModeWeights (signedSeedBinFlatWeights j) ᵥ*
        signedSeedTwoModeStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  rw [signedSeedTwoModeWeights_eq_neg]
  exact signedSeedFourModeStageAJacobian_vecMul_seed
    signedSeedTwoModeRowWeights j A0 T0 B0 G0 k

theorem signedSeedTwoModeWeights_remainder_term (Rs : ℝ) :
    (Rs ^ 2 / 2) *
      (Real.sqrt
        (signedSeedTwoModeWeights 0 ^ 2 + signedSeedTwoModeWeights 1 ^ 2) +
        Real.sqrt
          (signedSeedTwoModeWeights 2 ^ 2 + signedSeedTwoModeWeights 3 ^ 2)) =
      (3 / 2) * Rs ^ 2 := by
  dsimp only [signedSeedTwoModeWeights]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_sq, add_zero]
  have hSq : (-3 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by ring
  rw [hSq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  ring

theorem signedSeedTwoModeStageAJacobian_remainderSupport
    (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs Er : ℝ) :
    stageARemainderSupport D signedSeedTwoModeWeights y Rs Er =
      (3 / 2) * Rs ^ 2 + stageARemainderSupport D (fun _ => 0) y Rs Er := by
  dsimp only [stageARemainderSupport]
  rw [signedSeedTwoModeWeights_remainder_term]
  simp only [zero_sq, add_zero, Real.sqrt_zero, mul_zero, zero_add]

/-- Across all 48 rejected mixing bins (`SignedSeed.rejectMixing j = true`),
the simultaneous 2-mode (`b` and `c` `--` modes) 20×13 Stage-A Jacobian certificate
with dual seed multiplier `signedSeedTwoModeWeights = ![-3/2, 0, -3/2, 0]` has an
exact uniform positive rational margin `37 / 768 - 3 / 2048 = 287 / 6144 > 0`. -/
theorem signedSeedTwoModeStageAJacobian_rejected_margin_positive
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 Rs h Er z2 : ℝ)
    (hRs0 : 0 ≤ Rs) (hRs : Rs ≤ 1 / 32)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport
        (signedSeedTwoModeStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        signedSeedTwoModeWeights (signedSeedBinFlatWeights j) Rs h +
      stageARemainderSupport
        (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
        signedSeedTwoModeWeights (signedSeedBinFlatWeights j) Rs Er +
      1 * z2 / 2 + 287 / 6144 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
      signedSeedTwoModeWeights (signedSeedBinFlatWeights j) := by
  have hLin :
      stageALinearSupport
        (signedSeedTwoModeStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        signedSeedTwoModeWeights (signedSeedBinFlatWeights j) Rs h =
      stageALinearSupport
        (signedSeedStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) Rs h := by
    rw [signedSeedTwoModeWeights_eq_neg]
    exact signedSeedFourModeStageAJacobian_linearSupport_eq
      signedSeedTwoModeRowWeights j A0 (SignedSeed.mixAngle j) B0 G0 Rs h
  rw [hLin,
    signedSeedTwoModeStageAJacobian_remainderSupport,
    signedSeedFourModeStageAJacobian_constantDefect_eq]
  have hRsSq : Rs ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
  have hBase := signedSeedStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 Rs h Er z2 hh0 hh hEr0 hEr hz2
  linarith

/-- Positive-width cell exclusion (`Rs = 1/32, h = π/256`) across all 48 rejected
mixing bins (`SignedSeed.rejectMixing j = true`) under simultaneous 2-mode (`b` and `c`
`--` modes) seed perturbation `signedSeedTwoModeJSeed` and dual seed multiplier
`x = signedSeedTwoModeWeights = ![-3/2, 0, -3/2, 0]`. -/
theorem signed_seed_two_mode_rejected_cell_stage_a_excluded
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation signedSeedTwoModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  intro hFlat
  have hFlat16 : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 Dactual i) = 1 :=
    flattenMatrix4_normSq_eq_one Dactual hFlat
  have hZ16 :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 Dactual i -
          signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i =
        flattenMatrix4
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i :=
      flattenMatrix4_sub Dactual
        (SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hZ
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  have hMargin := signedSeedTwoModeStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 (1 / 32) (Real.pi / 256) (1 / 8) ((1 / 8) ^ 2)
    (by norm_num) (le_refl _) hh0 (le_refl _) (by norm_num) (le_refl _) (le_refl _)
  exact not_stage_a_cell_of_jacobian_certificate
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    (flattenMatrix4 Dactual)
    signedSeedTwoModeJSeed
    (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0)
    signedSeedTwoModeWeights (signedSeedBinFlatWeights j) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) 1 ((1 / 8) ^ 2)
    ha SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hSeed hTheta hExactX hExactY (by norm_num) hRem
    (by norm_num) (signedSeedBinFlatWeights_neg_le_one j) hZ16
    (by
      dsimp only [signedSeedTwoModeStageAJacobian,
        signedSeedFourModeStageAJacobian] at hMargin
      dsimp only [signedSeedTwoModeJSeed]
      linarith [hMargin])
    hFlat16

/-! ## End-to-End Source-to-48-Bin Stage-A Rejection -/

private lemma seedBlockE_row_gram_10 (a' : ℂ) :
    (seedBlockE a' * (seedBlockE a')ᴴ) 1 0 = 1 + a' := by
  norm_num [seedBlockE, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma seedBlockB_row_gram_10 (b' : Fin 4 → ℂ) :
    (seedBlockB b' * (seedBlockB b')ᴴ) 1 0 = ∑ l : Fin 4, b' l := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, seedBlockB]
  apply Finset.sum_congr rfl
  intro l _
  norm_num

private lemma seedBlockE_col_gram_01 (a' : ℂ) :
    ((seedBlockE a')ᴴ * seedBlockE a') 0 1 = 1 + a' := by
  norm_num [seedBlockE, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma seedBlockC_col_gram_01 (c' : Fin 4 → ℂ) :
    ((seedBlockC c')ᴴ * seedBlockC c') 0 1 = ∑ l : Fin 4, c' l := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, seedBlockC]
  apply Finset.sum_congr rfl
  intro l _
  norm_num

/-- Any `6 × 6` matrix `H` satisfying the row and column Gram identities whose
top-left `2 × 2`, top-right `2 × 4`, and bottom-left `4 × 2` blocks have the
signed-seed phase form satisfies both exact 5-term shared-seed phase equations. -/
theorem shared_seed_equations_of_signed_seed_blocks
    (H : Matrix (Fin 6) (Fin 6) ℂ) (s : Fin 9 → ℝ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => SignedSeed.signs j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => SignedSeed.signs i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    (1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
      (∑ l : Fin 4, SignedSeed.signs l * Complex.exp
        (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0) ∧
    (1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
      (∑ l : Fin 4, SignedSeed.signs l * Complex.exp
        (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) := by
  have hGrams := completion_actual_block_grams H hColumn hRow
  have hEB := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hGrams.2.2.1
  have hEC := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hGrams.1
  dsimp only at hEB hEC
  rw [hE, hB, Matrix.add_apply, seedBlockE_row_gram_10, seedBlockB_row_gram_10] at hEB
  rw [hE, hC, Matrix.add_apply, seedBlockE_col_gram_01, seedBlockC_col_gram_01] at hEC
  have hRhs10 : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  have hRhs01 : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  rw [hRhs10] at hEB
  rw [hRhs01] at hEC
  exact ⟨hEB, hEC⟩

lemma stageALinearPerturbation_zero_zero
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16) :
    stageALinearPerturbation (fun _ _ => 0) Jtheta s (fun _ => 0) i = 0 := by
  dsimp only [stageALinearPerturbation]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- End-to-end Stage-A Jacobian source cover: any actual `6 × 6` complex Hadamard
matrix `H` in the closed signed-seed ball (`Rs = 1/32`) is covered by a surviving
angular cell (`24 ≤ jt.val ∧ jt.val ≤ 39`) with comparison distance `< 1/8`, where
all 48 rejected mixing bins (`SignedSeed.rejectMixing jt = true`) are ruled out
directly via `signed_seed_rejected_cell_stage_a_excluded`. -/
theorem actual_source_surviving_cells_via_stage_a_jacobian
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + 1 / 32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := SignedSeed.budget_small (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1)
    SignedSeed.signs SignedSeed.signs s (1 / 32) 2 2
    SignedSeed.K SignedSeed.K SignedSeed.G SignedSeed.G 256
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow SignedSeed.K_gram SignedSeed.K_gram
    SignedSeed.B_kernel SignedSeed.B_inverse SignedSeed.range_projection
    (by rw [SignedSeed.C_star]; exact SignedSeed.range_projection)
    (by rw [SignedSeed.G_norm]) (by rw [SignedSeed.G_norm])
  have hq : (1 / 32 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)
  let b := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256)
  let c := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256)
  let U := unitaryRadianMatrix a (SignedSeed.mixAngle jt) b c
  have heq : SignedSeed.mixAngle jt = 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 256) := by
    dsimp [SignedSeed.mixAngle]; ring
  have hz' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤
        SignedSeed.budget (1 / 32) Astar := by
    simpa only [U, a, b, c, heq, SignedSeed.comparison, SignedSeed.budget, Astar,
      min_self, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] using hz
  have hd := hz'.trans_lt hb.2
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j) = 1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_signed_seed_blocks H s hColumn hRow hE hB hC
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ Real.pi / 256 := by
    intro _
    rw [abs_zero]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
            stageALinearPerturbation (fun _ _ => 0)
              (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 (completionBlockD H) i -
          signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
          stageALinearPerturbation (fun _ _ => 0)
            (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i =
        flattenMatrix4 (completionBlockD H - SignedSeed.comparison U) i := by
      rw [stageALinearPerturbation_zero_zero, sub_zero]
      exact flattenMatrix4_sub (completionBlockD H) (SignedSeed.comparison U) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hd.le
  have hn : SignedSeed.rejectMixing jt = false := by
    cases he : SignedSeed.rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact signed_seed_rejected_cell_stage_a_excluded jt he a b c
        (completionBlockD H) s (fun _ => 0) hEnergy hTheta hExactX hExactY hRem hd.le hf
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

/-- At `theta = 0`, `stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i`
evaluates to `(3 / 2) * stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0`. -/
lemma stageALinearPerturbation_coupled_zero
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16) :
    stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i =
      (((3 / 2 : ℝ) *
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 : ℝ) : ℂ) := by
  dsimp only [stageALinearPerturbation, signedSeedCoupledJSeed, stageASeedLinear]
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- On the signed-seed ball `∑ k, s k ^ 2 ≤ (1 / 32) ^ 2`, any phase vector `s`
satisfying the exact 5-term shared-seed phase equations has first-row linear
seed form bounded in square by `(1 / 2048) ^ 2`. -/
theorem signedSeed_stageASeedLinear_zero_sq_le
    (s : Fin 9 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :
    stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2 := by
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  obtain ⟨rhoX, rhoY, hEq, hRhoX, _⟩ :=
    stage_a_seed_equations_from_shared (-1) SignedSeed.signs SignedSeed.signs
      s (1 / 32) ha SignedSeed.signs_unit SignedSeed.signs_unit hSeed hExactX hExactY
  have hEq0 := hEq 0
  rw [signedSeed_stageASeedConstant_zero 0, zero_add] at hEq0
  dsimp only [stageASeedRemainder, Matrix.cons_val_zero] at hEq0
  have hNormX : rhoX.re ^ 2 + rhoX.im ^ 2 = Complex.normSq rhoX := by
    rw [Complex.normSq_apply]
    ring
  have hNeg :
      stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 = -rhoX.re := by
    linarith [hEq0]
  rw [hNeg]
  nlinarith [hNormX, hRhoX, sq_nonneg rhoX.im]

/-- Across all 16 flat coordinates, the Frobenius energy of
`stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0)` on the
signed-seed ball `Rs = 1 / 32` is bounded by `(3 / 1024) ^ 2`. -/
theorem sum_normSq_stageALinearPerturbation_coupled_le
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i)) ≤
      (3 / 1024 : ℝ) ^ 2 := by
  have hLinSq := signedSeed_stageASeedLinear_zero_sq_le s hSeed hExactX hExactY
  have hTerm (i : Fin 16) :
      Complex.normSq
        (stageALinearPerturbation signedSeedCoupledJSeed Jtheta s (fun _ => 0) i) =
      (9 / 4 : ℝ) *
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 ^ 2 := by
    rw [stageALinearPerturbation_coupled_zero, Complex.normSq_ofReal]
    ring
  simp_rw [hTerm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [hLinSq]

/-- Tighter rational upper bound `SignedSeed.budget Rs A ≤ 61 / 512` for
`0 ≤ Rs ≤ 1 / 32` and `0 ≤ A ≤ 2`, using `Real.sqrt 6 ≤ 5 / 2`. -/
theorem signedSeed_budget_le_61_div_512
    (Rs A : ℝ) (hr : 0 ≤ Rs) (hr1 : Rs ≤ 1 / 32)
    (ha : 0 ≤ A) (ha2 : A ≤ 2) :
    SignedSeed.budget Rs A ≤ 61 / 512 := by
  let q := Rs ^ 2 * (1 + (A ^ 2 + 6) / 4)
  have hrSq : Rs ^ 2 ≤ (1 / 1024 : ℝ) := by nlinarith
  have hfactor : 1 + (A ^ 2 + 6) / 4 ≤ (7 / 2 : ℝ) := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ (7 / 2048 : ℝ) := calc
    q ≤ Rs ^ 2 * (7 / 2) := mul_le_mul_of_nonneg_left hfactor (sq_nonneg Rs)
    _ ≤ (1 / 1024) * (7 / 2) := mul_le_mul_of_nonneg_right hrSq (by norm_num)
    _ = _ := by norm_num
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs0 := Real.sqrt_nonneg (6 : ℝ)
  have hs2 : (2 : ℝ) ≤ Real.sqrt 6 := by nlinarith
  have hs25 : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by nlinarith
  have hd : (2 : ℝ) ≤ Real.sqrt 6 + Real.sqrt (6 - q) :=
    hs2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hdp : 0 < Real.sqrt 6 + Real.sqrt (6 - q) := by linarith
  have hp0 : 0 ≤ q / (Real.sqrt 6 + Real.sqrt (6 - q)) := div_nonneg hq0 hdp.le
  have hp : q / (Real.sqrt 6 + Real.sqrt (6 - q)) ≤ (1 / 512 : ℝ) := by
    apply (div_le_iff₀ hdp).mpr
    nlinarith
  have ht0 : 0 ≤ Rs * (Real.sqrt 6 + A) / 2 := by positivity
  have ht : Rs * (Real.sqrt 6 + A) / 2 ≤ (9 / 128 : ℝ) := by
    have hprod := mul_le_mul hr1 (show Real.sqrt 6 + A ≤ 9 / 2 by linarith)
      (by positivity : 0 ≤ Real.sqrt 6 + A) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    linarith
  have hu0 : 0 ≤ 6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q)) :=
    add_nonneg (by positivity) hp0
  have hu : 6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q)) ≤ (49 / 512 : ℝ) := by
    linarith [Real.pi_lt_four]
  change Real.sqrt ((Rs * (Real.sqrt 6 + A) / 2) ^ 2 +
    (6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q))) ^ 2) ≤ 61 / 512
  calc
    Real.sqrt ((Rs * (Real.sqrt 6 + A) / 2) ^ 2 +
        (6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q))) ^ 2) ≤
      Real.sqrt ((61 / 512 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    _ = 61 / 512 := Real.sqrt_sq (by norm_num)

/-- Square-root-free weighted Young inequality for `Complex.normSq (u - v)`. -/
lemma normSq_sub_le_weighted (u v : ℂ) :
    Complex.normSq (u - v) ≤
      (33 / 32 : ℝ) * Complex.normSq u + 33 * Complex.normSq v := by
  have hRe : 0 ≤ (u.re + 32 * v.re) ^ 2 := sq_nonneg _
  have hIm : 0 ≤ (u.im + 32 * v.im) ^ 2 := sq_nonneg _
  have hId :
      (33 / 32 : ℝ) * Complex.normSq u + 33 * Complex.normSq v -
        Complex.normSq (u - v) =
      (1 / 32 : ℝ) * ((u.re + 32 * v.re) ^ 2 + (u.im + 32 * v.im) ^ 2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  linarith

/-- Coupled end-to-end Stage-A Jacobian source cover: any actual `6 × 6` complex
Hadamard matrix `H` in the closed signed-seed ball (`Rs = 1/32`) is covered by a
surviving angular cell (`24 ≤ jt.val ∧ jt.val ≤ 39`) with comparison distance `< 1/8`,
where all 48 rejected mixing bins (`SignedSeed.rejectMixing jt = true`) are ruled out
directly via the coupled `--` mode certificate
`signed_seed_coupled_rejected_cell_stage_a_excluded` (`x = ![-3/2, 0, 0, 0]`). -/
theorem actual_source_surviving_cells_via_coupled_stage_a_jacobian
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + 1 / 32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := SignedSeed.budget_small (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hb61 := signedSeed_budget_le_61_div_512
    (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1)
    SignedSeed.signs SignedSeed.signs s (1 / 32) 2 2
    SignedSeed.K SignedSeed.K SignedSeed.G SignedSeed.G 256
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow SignedSeed.K_gram SignedSeed.K_gram
    SignedSeed.B_kernel SignedSeed.B_inverse SignedSeed.range_projection
    (by rw [SignedSeed.C_star]; exact SignedSeed.range_projection)
    (by rw [SignedSeed.G_norm]) (by rw [SignedSeed.G_norm])
  have hq : (1 / 32 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)
  let b := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256)
  let c := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256)
  let U := unitaryRadianMatrix a (SignedSeed.mixAngle jt) b c
  have heq : SignedSeed.mixAngle jt = 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 256) := by
    dsimp [SignedSeed.mixAngle]; ring
  have hz' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤
        SignedSeed.budget (1 / 32) Astar := by
    simpa only [U, a, b, c, heq, SignedSeed.comparison, SignedSeed.budget, Astar,
      min_self, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] using hz
  have hd := hz'.trans_lt hb.2
  have hd61 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤ 61 / 512 :=
    hz'.trans hb61
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j) = 1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_signed_seed_blocks H s hColumn hRow hE hB hC
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ Real.pi / 256 := by
    intro _
    rw [abs_zero]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  have hUSq :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) ≤
        (61 / 512 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 (completionBlockD H) i -
          signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i =
        flattenMatrix4 (completionBlockD H - SignedSeed.comparison U) i :=
      flattenMatrix4_sub (completionBlockD H) (SignedSeed.comparison U) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hd61
  have hVSq := sum_normSq_stageALinearPerturbation_coupled_le
    (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s hEnergy hExactX hExactY
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
            stageALinearPerturbation signedSeedCoupledJSeed
              (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSumWeighted :
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 (completionBlockD H) i -
              signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
              stageALinearPerturbation signedSeedCoupledJSeed
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (33 / 32 : ℝ) *
          (∑ i : Fin 16,
            Complex.normSq
              (flattenMatrix4 (completionBlockD H) i -
                signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) +
          33 *
          (∑ i : Fin 16,
            Complex.normSq
              (stageALinearPerturbation signedSeedCoupledJSeed
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact normSq_sub_le_weighted _ _
    linarith [hSumWeighted, hUSq, hVSq]
  have hn : SignedSeed.rejectMixing jt = false := by
    cases he : SignedSeed.rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact signed_seed_coupled_rejected_cell_stage_a_excluded jt he a b c
        (completionBlockD H) s (fun _ => 0) hEnergy hTheta hExactX hExactY hRem hd.le hf
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

/-- On the signed-seed ball `∑ k, s k ^ 2 ≤ (1 / 32) ^ 2`, any phase vector `s`
satisfying the exact 5-term shared-seed phase equations has all four real linear
seed forms `stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r` (`r : Fin 4`)
bounded in square by `(1 / 2048) ^ 2`. -/
theorem signedSeed_stageASeedLinear_sq_le
    (s : Fin 9 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (r : Fin 4) :
    stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2 := by
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  obtain ⟨rhoX, rhoY, hEq, hRhoX, hRhoY⟩ :=
    stage_a_seed_equations_from_shared (-1) SignedSeed.signs SignedSeed.signs
      s (1 / 32) ha SignedSeed.signs_unit SignedSeed.signs_unit hSeed hExactX hExactY
  have hNormX : rhoX.re ^ 2 + rhoX.im ^ 2 = Complex.normSq rhoX := by
    rw [Complex.normSq_apply]
    ring
  have hNormY : rhoY.re ^ 2 + rhoY.im ^ 2 = Complex.normSq rhoY := by
    rw [Complex.normSq_apply]
    ring
  fin_cases r
  · have hEq0 := hEq 0
    rw [signedSeed_stageASeedConstant_zero 0, zero_add] at hEq0
    dsimp only [stageASeedRemainder, Matrix.cons_val_zero] at hEq0
    have hNeg :
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 = -rhoX.re := by
      linarith [hEq0]
    change stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2
    rw [hNeg]
    nlinarith [hNormX, hRhoX, sq_nonneg rhoX.im]
  · have hEq1 := hEq 1
    rw [signedSeed_stageASeedConstant_zero 1, zero_add] at hEq1
    dsimp only [stageASeedRemainder] at hEq1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hEq1
    have hNeg :
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 1 = -rhoX.im := by
      linarith [hEq1]
    change stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 1 ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2
    rw [hNeg]
    nlinarith [hNormX, hRhoX, sq_nonneg rhoX.re]
  · have hEq2 := hEq 2
    rw [signedSeed_stageASeedConstant_zero 2, zero_add] at hEq2
    dsimp only [stageASeedRemainder] at hEq2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hEq2
    have hNeg :
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 2 = -rhoY.re := by
      linarith [hEq2]
    change stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 2 ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2
    rw [hNeg]
    nlinarith [hNormY, hRhoY, sq_nonneg rhoY.im]
  · have hEq3 := hEq 3
    rw [signedSeed_stageASeedConstant_zero 3, zero_add] at hEq3
    dsimp only [stageASeedRemainder] at hEq3
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hEq3
    have hNeg :
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 3 = -rhoY.im := by
      linarith [hEq3]
    change stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 3 ^ 2 ≤
      (1 / 2048 : ℝ) ^ 2
    rw [hNeg]
    nlinarith [hNormY, hRhoY, sq_nonneg rhoY.re]

/-- At `theta = 0`, `stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i`
evaluates to the 4-mode linear combination `∑ r : Fin 4, w r * stageASeedLinear ... s r`. -/
lemma stageALinearPerturbation_fourMode_zero
    (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16) :
    stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i =
      ((∑ r : Fin 4, w r *
        stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r : ℝ) : ℂ) := by
  dsimp only [stageALinearPerturbation, signedSeedFourModeJSeed, stageASeedLinear]
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- At `theta = 0`, `stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i`
evaluates to `(3 / 2) * stageASeedLinear ... s 0 + (3 / 2) * stageASeedLinear ... s 2`. -/
lemma stageALinearPerturbation_twoMode_zero
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16) :
    stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i =
      (((3 / 2 : ℝ) *
          stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0 +
        (3 / 2 : ℝ) *
          stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 2 : ℝ) : ℂ) := by
  dsimp only [signedSeedTwoModeJSeed]
  rw [stageALinearPerturbation_fourMode_zero, Fin.sum_univ_four]
  dsimp only [signedSeedTwoModeRowWeights]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    zero_mul, add_zero]

/-- Across all 16 flat coordinates, the Frobenius energy of
`stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0)` on the
signed-seed ball `Rs = 1 / 32` is bounded by `(3 / 512) ^ 2`. -/
theorem sum_normSq_stageALinearPerturbation_twoMode_le
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i)) ≤
      (3 / 512 : ℝ) ^ 2 := by
  have hLin0 := signedSeed_stageASeedLinear_sq_le s hSeed hExactX hExactY 0
  have hLin2 := signedSeed_stageASeedLinear_sq_le s hSeed hExactX hExactY 2
  let L0 := stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 0
  let L2 := stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s 2
  have hDiffSq : 0 ≤ (L0 - L2) ^ 2 := sq_nonneg _
  have hTermLe (i : Fin 16) :
      Complex.normSq
        (stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i) ≤
      (9 / 2 : ℝ) * (L0 ^ 2 + L2 ^ 2) := by
    rw [stageALinearPerturbation_twoMode_zero, Complex.normSq_ofReal]
    dsimp only [L0, L2] at hDiffSq ⊢
    nlinarith
  have hSumLe :
      (∑ i : Fin 16,
        Complex.normSq
          (stageALinearPerturbation signedSeedTwoModeJSeed Jtheta s (fun _ => 0) i)) ≤
      ∑ _i : Fin 16, (9 / 2 : ℝ) * (L0 ^ 2 + L2 ^ 2) :=
    Finset.sum_le_sum (fun i _ => hTermLe i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumLe
  dsimp only [L0, L2] at hSumLe
  linarith [hSumLe, hLin0, hLin2]

/-- Sharpened rational upper bound `SignedSeed.budget Rs A ≤ 27 / 256` for
`0 ≤ Rs ≤ 1 / 32` and `0 ≤ A ≤ 2`, using `Real.sqrt 6 ≤ 5 / 2` and `Real.pi < 3.15`. -/
theorem signedSeed_budget_le_27_div_256
    (Rs A : ℝ) (hr : 0 ≤ Rs) (hr1 : Rs ≤ 1 / 32)
    (ha : 0 ≤ A) (ha2 : A ≤ 2) :
    SignedSeed.budget Rs A ≤ 27 / 256 := by
  let q := Rs ^ 2 * (1 + (A ^ 2 + 6) / 4)
  have hrSq : Rs ^ 2 ≤ (1 / 1024 : ℝ) := by nlinarith
  have hfactor : 1 + (A ^ 2 + 6) / 4 ≤ (7 / 2 : ℝ) := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ (7 / 2048 : ℝ) := calc
    q ≤ Rs ^ 2 * (7 / 2) := mul_le_mul_of_nonneg_left hfactor (sq_nonneg Rs)
    _ ≤ (1 / 1024) * (7 / 2) := mul_le_mul_of_nonneg_right hrSq (by norm_num)
    _ = _ := by norm_num
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs0 := Real.sqrt_nonneg (6 : ℝ)
  have hs2 : (2 : ℝ) ≤ Real.sqrt 6 := by nlinarith
  have hs25 : Real.sqrt 6 ≤ (5 / 2 : ℝ) := by nlinarith
  have hd : (2 : ℝ) ≤ Real.sqrt 6 + Real.sqrt (6 - q) :=
    hs2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hdp : 0 < Real.sqrt 6 + Real.sqrt (6 - q) := by linarith
  have hp0 : 0 ≤ q / (Real.sqrt 6 + Real.sqrt (6 - q)) := div_nonneg hq0 hdp.le
  have hp : q / (Real.sqrt 6 + Real.sqrt (6 - q)) ≤ (1 / 512 : ℝ) := by
    apply (div_le_iff₀ hdp).mpr
    nlinarith
  have ht0 : 0 ≤ Rs * (Real.sqrt 6 + A) / 2 := by positivity
  have ht : Rs * (Real.sqrt 6 + A) / 2 ≤ (9 / 128 : ℝ) := by
    have hprod := mul_le_mul hr1 (show Real.sqrt 6 + A ≤ 9 / 2 by linarith)
      (by positivity : 0 ≤ Real.sqrt 6 + A) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    linarith
  have hu0 : 0 ≤ 6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q)) :=
    add_nonneg (by positivity) hp0
  have hu : 6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q)) ≤ (5 / 64 : ℝ) := by
    linarith [Real.pi_lt_d2]
  change Real.sqrt ((Rs * (Real.sqrt 6 + A) / 2) ^ 2 +
    (6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q))) ^ 2) ≤ 27 / 256
  calc
    Real.sqrt ((Rs * (Real.sqrt 6 + A) / 2) ^ 2 +
        (6 * Real.pi / 256 + q / (Real.sqrt 6 + Real.sqrt (6 - q))) ^ 2) ≤
      Real.sqrt ((27 / 256 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    _ = 27 / 256 := Real.sqrt_sq (by norm_num)

/-- Simultaneous 2-mode (`b` and `c` `--` modes) end-to-end Stage-A Jacobian source
cover: any actual `6 × 6` complex Hadamard matrix `H` in the closed signed-seed ball
(`Rs = 1/32`) is covered by a surviving angular cell (`24 ≤ jt.val ∧ jt.val ≤ 39`)
with comparison distance `< 1/8`, where all 48 rejected mixing bins
(`SignedSeed.rejectMixing jt = true`) are ruled out directly via the simultaneous
2-mode certificate `signed_seed_two_mode_rejected_cell_stage_a_excluded`
(`x = ![-3/2, 0, -3/2, 0]`). -/
theorem actual_source_surviving_cells_via_two_mode_stage_a_jacobian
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + 1 / 32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := SignedSeed.budget_small (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hb27 := signedSeed_budget_le_27_div_256
    (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1)
    SignedSeed.signs SignedSeed.signs s (1 / 32) 2 2
    SignedSeed.K SignedSeed.K SignedSeed.G SignedSeed.G 256
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow SignedSeed.K_gram SignedSeed.K_gram
    SignedSeed.B_kernel SignedSeed.B_inverse SignedSeed.range_projection
    (by rw [SignedSeed.C_star]; exact SignedSeed.range_projection)
    (by rw [SignedSeed.G_norm]) (by rw [SignedSeed.G_norm])
  have hq : (1 / 32 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)
  let b := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256)
  let c := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256)
  let U := unitaryRadianMatrix a (SignedSeed.mixAngle jt) b c
  have heq : SignedSeed.mixAngle jt = 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 256) := by
    dsimp [SignedSeed.mixAngle]; ring
  have hz' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤
        SignedSeed.budget (1 / 32) Astar := by
    simpa only [U, a, b, c, heq, SignedSeed.comparison, SignedSeed.budget, Astar,
      min_self, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] using hz
  have hd := hz'.trans_lt hb.2
  have hd27 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤ 27 / 256 :=
    hz'.trans hb27
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j) = 1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_signed_seed_blocks H s hColumn hRow hE hB hC
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ Real.pi / 256 := by
    intro _
    rw [abs_zero]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  have hUSq :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) ≤
        (27 / 256 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 (completionBlockD H) i -
          signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i =
        flattenMatrix4 (completionBlockD H - SignedSeed.comparison U) i :=
      flattenMatrix4_sub (completionBlockD H) (SignedSeed.comparison U) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hd27
  have hVSq := sum_normSq_stageALinearPerturbation_twoMode_le
    (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s hEnergy hExactX hExactY
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
            stageALinearPerturbation signedSeedTwoModeJSeed
              (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSumWeighted :
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 (completionBlockD H) i -
              signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
              stageALinearPerturbation signedSeedTwoModeJSeed
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (33 / 32 : ℝ) *
          (∑ i : Fin 16,
            Complex.normSq
              (flattenMatrix4 (completionBlockD H) i -
                signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) +
          33 *
          (∑ i : Fin 16,
            Complex.normSq
              (stageALinearPerturbation signedSeedTwoModeJSeed
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact normSq_sub_le_weighted _ _
    linarith [hSumWeighted, hUSq, hVSq]
  have hn : SignedSeed.rejectMixing jt = false := by
    cases he : SignedSeed.rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact signed_seed_two_mode_rejected_cell_stage_a_excluded jt he a b c
        (completionBlockD H) s (fun _ => 0) hEnergy hTheta hExactX hExactY hRem hd.le hf
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

/-- Across all 16 flat coordinates, the Frobenius energy of the general 4-mode
perturbation `stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0)`
on the signed-seed ball `Rs = 1 / 32` is bounded by
`64 * (∑ r : Fin 4, w r ^ 2) * (1 / 2048) ^ 2`. -/
theorem sum_normSq_stageALinearPerturbation_fourMode_le
    (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i)) ≤
      64 * (∑ r : Fin 4, w r ^ 2) * (1 / 2048 : ℝ) ^ 2 := by
  let L : Fin 4 → ℝ :=
    fun r => stageASeedLinear (-1) SignedSeed.signs SignedSeed.signs s r
  have hCS :
      (∑ r : Fin 4, w r * L r) ^ 2 ≤
        (∑ r : Fin 4, w r ^ 2) * (∑ r : Fin 4, L r ^ 2) := by
    simp only [Fin.sum_univ_four]
    have hLagrange :
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) *
          (L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 + L 3 ^ 2) -
          (w 0 * L 0 + w 1 * L 1 + w 2 * L 2 + w 3 * L 3) ^ 2 =
        (w 0 * L 1 - w 1 * L 0) ^ 2 + (w 0 * L 2 - w 2 * L 0) ^ 2 +
          (w 0 * L 3 - w 3 * L 0) ^ 2 + (w 1 * L 2 - w 2 * L 1) ^ 2 +
          (w 1 * L 3 - w 3 * L 1) ^ 2 + (w 2 * L 3 - w 3 * L 2) ^ 2 := by ring
    have h01 : 0 ≤ (w 0 * L 1 - w 1 * L 0) ^ 2 := sq_nonneg _
    have h02 : 0 ≤ (w 0 * L 2 - w 2 * L 0) ^ 2 := sq_nonneg _
    have h03 : 0 ≤ (w 0 * L 3 - w 3 * L 0) ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (w 1 * L 2 - w 2 * L 1) ^ 2 := sq_nonneg _
    have h13 : 0 ≤ (w 1 * L 3 - w 3 * L 1) ^ 2 := sq_nonneg _
    have h23 : 0 ≤ (w 2 * L 3 - w 3 * L 2) ^ 2 := sq_nonneg _
    linarith
  have hLSum :
      (∑ r : Fin 4, L r ^ 2) ≤ 4 * (1 / 2048 : ℝ) ^ 2 := by
    have hLe :
        (∑ r : Fin 4, L r ^ 2) ≤ ∑ _r : Fin 4, (1 / 2048 : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun r _ =>
        signedSeed_stageASeedLinear_sq_le s hSeed hExactX hExactY r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLe
    linarith [hLe]
  have hWNonneg : 0 ≤ ∑ r : Fin 4, w r ^ 2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg (w r))
  have hProd :
      (∑ r : Fin 4, w r * L r) ^ 2 ≤
        4 * (∑ r : Fin 4, w r ^ 2) * (1 / 2048 : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hLSum hWNonneg
    linarith [hCS, h1]
  have hTerm (i : Fin 16) :
      Complex.normSq
        (stageALinearPerturbation (signedSeedFourModeJSeed w) Jtheta s (fun _ => 0) i) =
      (∑ r : Fin 4, w r * L r) ^ 2 := by
    rw [stageALinearPerturbation_fourMode_zero, Complex.normSq_ofReal]
    dsimp only [L]
    ring
  simp_rw [hTerm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [hProd]

private lemma sqrt_add_sq_le_abs_add_abs (a b : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  calc
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt ((|a| + |b|) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      have hab : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
      linarith
    _ = |a| + |b| := Real.sqrt_sq (add_nonneg (abs_nonneg a) (abs_nonneg b))

/-- Exact remainder support identity for any 4-mode dual weight vector `fun r => -w r`. -/
theorem signedSeedFourModeStageAJacobian_remainderSupport
    (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ) :
    stageARemainderSupport D (fun r : Fin 4 => -w r) y Rs Er =
      (Rs ^ 2 / 2) *
        (Real.sqrt (w 0 ^ 2 + w 1 ^ 2) + Real.sqrt (w 2 ^ 2 + w 3 ^ 2)) +
      stageARemainderSupport D (fun _ => 0) y Rs Er := by
  dsimp only [stageARemainderSupport]
  simp only [neg_sq, zero_sq, add_zero, Real.sqrt_zero, mul_zero, zero_add]

/-- Upper bound on `stageARemainderSupport` for `fun r => -w r` in terms of the L1 norm `∑ r, |w r|`. -/
theorem signedSeedFourModeStageAJacobian_remainderSupport_le_l1
    (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ) :
    stageARemainderSupport D (fun r : Fin 4 => -w r) y Rs Er ≤
      (Rs ^ 2 / 2) * (∑ r : Fin 4, |w r|) +
        stageARemainderSupport D (fun _ => 0) y Rs Er := by
  rw [signedSeedFourModeStageAJacobian_remainderSupport, Fin.sum_univ_four]
  have h01 := sqrt_add_sq_le_abs_add_abs (w 0) (w 1)
  have h23 := sqrt_add_sq_le_abs_add_abs (w 2) (w 3)
  have hSum :
      Real.sqrt (w 0 ^ 2 + w 1 ^ 2) + Real.sqrt (w 2 ^ 2 + w 3 ^ 2) ≤
        |w 0| + |w 1| + |w 2| + |w 3| := by
    linarith [h01, h23]
  have hRs2 : 0 ≤ Rs ^ 2 / 2 := div_nonneg (sq_nonneg Rs) (by norm_num)
  have hProd := mul_le_mul_of_nonneg_left hSum hRs2
  linarith [hProd]

/-- For any 4-mode weight vector `w : Fin 4 → ℝ` with `∑ r : Fin 4, |w r| ≤ 6`,
the parametric 4-mode 20×13 Stage-A Jacobian certificate across all 48 rejected
mixing bins (`SignedSeed.rejectMixing j = true`) has a uniform positive rational
margin `37 / 768 - 3 / 1024 = 139 / 3072 > 0`. -/
theorem signedSeedFourModeStageAJacobian_rejected_margin_positive
    (w : Fin 4 → ℝ) (hwL1 : (∑ r : Fin 4, |w r|) ≤ 6)
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 Rs h Er z2 : ℝ)
    (hRs0 : 0 ≤ Rs) (hRs : Rs ≤ 1 / 32)
    (hh0 : 0 ≤ h) (hh : h ≤ Real.pi / 256)
    (hEr0 : 0 ≤ Er) (hEr : Er ≤ 1 / 8)
    (hz2 : z2 ≤ (1 / 8) ^ 2) :
    stageALinearSupport
        (signedSeedFourModeStageAJacobian w A0 (SignedSeed.mixAngle j) B0 G0)
        (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) Rs h +
      stageARemainderSupport
        (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
        (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) Rs Er +
      1 * z2 / 2 + 139 / 3072 ≤
    stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
      (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
      (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) := by
  rw [signedSeedFourModeStageAJacobian_linearSupport_eq,
    signedSeedFourModeStageAJacobian_constantDefect_eq]
  have hRemLe := signedSeedFourModeStageAJacobian_remainderSupport_le_l1
    (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    w (signedSeedBinFlatWeights j) Rs Er
  have hRsSq : Rs ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
  have hRs2 : 0 ≤ Rs ^ 2 / 2 := div_nonneg (sq_nonneg Rs) (by norm_num)
  have hSeedTerm : (Rs ^ 2 / 2) * (∑ r : Fin 4, |w r|) ≤ 3 / 1024 := by
    have h1 : (Rs ^ 2 / 2) * (∑ r : Fin 4, |w r|) ≤ (Rs ^ 2 / 2) * 6 :=
      mul_le_mul_of_nonneg_left hwL1 hRs2
    linarith [h1, hRsSq]
  have hBase := signedSeedStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 Rs h Er z2 hh0 hh hEr0 hEr hz2
  linarith [hRemLe, hSeedTerm, hBase]

/-- Parametric 4-mode positive-width cell exclusion (`Rs = 1/32, h = π/256`) across
all 48 rejected mixing bins (`SignedSeed.rejectMixing j = true`) for any 4-mode
weight vector `w : Fin 4 → ℝ` with `∑ r : Fin 4, |w r| ≤ 6`. -/
theorem signed_seed_four_mode_rejected_cell_stage_a_excluded
    (w : Fin 4 → ℝ) (hwL1 : (∑ r : Fin 4, |w r|) ≤ 6)
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation (signedSeedFourModeJSeed w)
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  intro hFlat
  have hFlat16 : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 Dactual i) = 1 :=
    flattenMatrix4_normSq_eq_one Dactual hFlat
  have hZ16 :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 Dactual i -
          signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i =
        flattenMatrix4
          (Dactual - SignedSeed.comparison
            (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i :=
      flattenMatrix4_sub Dactual
        (SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hZ
  have ha : Complex.normSq (-1 : ℂ) = 1 := by norm_num
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  have hMargin := signedSeedFourModeStageAJacobian_rejected_margin_positive
    w hwL1 j hj A0 B0 G0 (1 / 32) (Real.pi / 256) (1 / 8) ((1 / 8) ^ 2)
    (by norm_num) (le_refl _) hh0 (le_refl _) (by norm_num) (le_refl _) (le_refl _)
  exact not_stage_a_cell_of_jacobian_certificate
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    (flattenMatrix4 Dactual)
    (signedSeedFourModeJSeed w)
    (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0)
    (fun r : Fin 4 => -w r) (signedSeedBinFlatWeights j) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) 1 ((1 / 8) ^ 2)
    ha SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hSeed hTheta hExactX hExactY (by norm_num) hRem
    (by norm_num) (signedSeedBinFlatWeights_neg_le_one j) hZ16
    (by dsimp only [signedSeedFourModeStageAJacobian] at hMargin; linarith [hMargin])
    hFlat16

/-- Square-root-free weighted Young inequality for `Complex.normSq (u - v)` with weight `8`. -/
lemma normSq_sub_le_weighted_eight (u v : ℂ) :
    Complex.normSq (u - v) ≤
      (9 / 8 : ℝ) * Complex.normSq u + 9 * Complex.normSq v := by
  have hRe : 0 ≤ (u.re + 8 * v.re) ^ 2 := sq_nonneg _
  have hIm : 0 ≤ (u.im + 8 * v.im) ^ 2 := sq_nonneg _
  have hId :
      (9 / 8 : ℝ) * Complex.normSq u + 9 * Complex.normSq v -
        Complex.normSq (u - v) =
      (1 / 8 : ℝ) * ((u.re + 8 * v.re) ^ 2 + (u.im + 8 * v.im) ^ 2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  linarith

/-- Parametric 4-mode end-to-end Stage-A Jacobian source cover: for any 4-mode
weight vector `w : Fin 4 → ℝ` with `∑ r : Fin 4, |w r| ≤ 6` and
`∑ r : Fin 4, w r ^ 2 ≤ 9` (which simultaneously covers the single-mode
`![3/2, 0, 0, 0]`, simultaneous 2-mode `![3/2, 0, 3/2, 0]`, and full 4-mode
`![3/2, 3/2, 3/2, 3/2]` couplings), any actual `6 × 6` complex Hadamard matrix `H`
in the closed signed-seed ball (`Rs = 1/32`) is covered by a surviving angular cell
(`24 ≤ jt.val ∧ jt.val ≤ 39`) with comparison distance `< 1/8`, where all 48
rejected mixing bins (`SignedSeed.rejectMixing jt = true`) are ruled out directly
via `signed_seed_four_mode_rejected_cell_stage_a_excluded w hwL1`. -/
theorem actual_source_surviving_cells_via_four_mode_stage_a_jacobian
    (w : Fin 4 → ℝ)
    (hwL1 : (∑ r : Fin 4, |w r|) ≤ 6)
    (hwL2 : (∑ r : Fin 4, w r ^ 2) ≤ 9)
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + 1 / 32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := SignedSeed.budget_small (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hb27 := signedSeed_budget_le_27_div_256
    (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1)
    SignedSeed.signs SignedSeed.signs s (1 / 32) 2 2
    SignedSeed.K SignedSeed.K SignedSeed.G SignedSeed.G 256
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow SignedSeed.K_gram SignedSeed.K_gram
    SignedSeed.B_kernel SignedSeed.B_inverse SignedSeed.range_projection
    (by rw [SignedSeed.C_star]; exact SignedSeed.range_projection)
    (by rw [SignedSeed.G_norm]) (by rw [SignedSeed.G_norm])
  have hq : (1 / 32 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)
  let b := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256)
  let c := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256)
  let U := unitaryRadianMatrix a (SignedSeed.mixAngle jt) b c
  have heq : SignedSeed.mixAngle jt = 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 256) := by
    dsimp [SignedSeed.mixAngle]; ring
  have hz' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤
        SignedSeed.budget (1 / 32) Astar := by
    simpa only [U, a, b, c, heq, SignedSeed.comparison, SignedSeed.budget, Astar,
      min_self, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] using hz
  have hd := hz'.trans_lt hb.2
  have hd27 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤ 27 / 256 :=
    hz'.trans hb27
  have hf : ∀ i j, Complex.normSq (completionBlockD H i j) = 1 :=
    fun i j => hFlat (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_signed_seed_blocks H s hColumn hRow hE hB hC
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ Real.pi / 256 := by
    intro _
    rw [abs_zero]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  have hUSq :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) ≤
        (27 / 256 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 (completionBlockD H) i -
          signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i =
        flattenMatrix4 (completionBlockD H - SignedSeed.comparison U) i :=
      flattenMatrix4_sub (completionBlockD H) (SignedSeed.comparison U) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hd27
  have hVSq0 := sum_normSq_stageALinearPerturbation_fourMode_le
    w (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s hEnergy hExactX hExactY
  have hVSq :
      (∑ i : Fin 16,
        Complex.normSq
          (stageALinearPerturbation (signedSeedFourModeJSeed w)
            (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (3 / 256 : ℝ) ^ 2 := by
    linarith [hVSq0, hwL2]
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
            stageALinearPerturbation (signedSeedFourModeJSeed w)
              (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (1 / 8 : ℝ) ^ 2 := by
    have hSumWeighted :
        (∑ i : Fin 16,
          Complex.normSq
            (flattenMatrix4 (completionBlockD H) i -
              signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i -
              stageALinearPerturbation (signedSeedFourModeJSeed w)
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) ≤
        (9 / 8 : ℝ) *
          (∑ i : Fin 16,
            Complex.normSq
              (flattenMatrix4 (completionBlockD H) i -
                signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) +
          9 *
          (∑ i : Fin 16,
            Complex.normSq
              (stageALinearPerturbation (signedSeedFourModeJSeed w)
                (signedSeedJTheta a (SignedSeed.mixAngle jt) b c) s (fun _ => 0) i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      exact normSq_sub_le_weighted_eight _ _
    linarith [hSumWeighted, hUSq, hVSq]
  have hn : SignedSeed.rejectMixing jt = false := by
    cases he : SignedSeed.rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact signed_seed_four_mode_rejected_cell_stage_a_excluded w hwL1 jt he a b c
        (completionBlockD H) s (fun _ => 0) hEnergy hTheta hExactX hExactY hRem hd.le hf
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

/-! ## Full 4-Mode Concrete Specialization and General-Center Seed Cancellation -/

/-- Full 4-mode row weights `w = ![3/2, 3/2, 3/2, 3/2]` activating all four rows
of `stageASeedJacobianRow (-1) SignedSeed.signs SignedSeed.signs` simultaneously. -/
noncomputable def signedSeedFullFourModeRowWeights : Fin 4 → ℝ :=
  ![3 / 2, 3 / 2, 3 / 2, 3 / 2]

/-- Dual seed multiplier `x = ![-3/2, -3/2, -3/2, -3/2]` cancelling all four coupled
seed rows simultaneously across all 9 seed columns. -/
noncomputable def signedSeedFullFourModeSeedWeights : Fin 4 → ℝ :=
  ![-3 / 2, -3 / 2, -3 / 2, -3 / 2]

/-- Concrete full 4-mode seed perturbation `signedSeedFourModeJSeed signedSeedFullFourModeRowWeights`. -/
noncomputable def signedSeedFullFourModeJSeed : Fin 9 → Fin 16 → ℂ :=
  signedSeedFourModeJSeed signedSeedFullFourModeRowWeights

/-- Concrete 20×13 Stage-A Jacobian matrix at the signed seed with full 4-mode
(`![3/2, 3/2, 3/2, 3/2]`) seed-to-flat coupling. -/
noncomputable def signedSeedFullFourModeStageAJacobian (A0 T0 B0 G0 : ℝ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  signedSeedFourModeStageAJacobian signedSeedFullFourModeRowWeights A0 T0 B0 G0

lemma signedSeedFullFourModeSeedWeights_eq_neg :
    signedSeedFullFourModeSeedWeights =
      (fun r : Fin 4 => -signedSeedFullFourModeRowWeights r) := by
  funext r
  fin_cases r <;>
    norm_num [signedSeedFullFourModeSeedWeights, signedSeedFullFourModeRowWeights]

lemma signedSeedFullFourModeRowWeights_l1_eq :
    (∑ r : Fin 4, |signedSeedFullFourModeRowWeights r|) = 6 := by
  rw [Fin.sum_univ_four]
  norm_num [signedSeedFullFourModeRowWeights]

lemma signedSeedFullFourModeRowWeights_l2_eq :
    (∑ r : Fin 4, signedSeedFullFourModeRowWeights r ^ 2) = 9 := by
  rw [Fin.sum_univ_four]
  norm_num [signedSeedFullFourModeRowWeights]

/-- All 9 seed columns of `Fin.append signedSeedFullFourModeSeedWeights (signedSeedBinFlatWeights j) ᵥ* signedSeedFullFourModeStageAJacobian`
vanish identically across all 64 bins. -/
theorem signedSeedFullFourModeStageAJacobian_vecMul_seed
    (j : Fin 64) (A0 T0 B0 G0 : ℝ) (k : Fin 9) :
    (Fin.append signedSeedFullFourModeSeedWeights (signedSeedBinFlatWeights j) ᵥ*
        signedSeedFullFourModeStageAJacobian A0 T0 B0 G0)
      (Fin.castAdd 4 k) = 0 := by
  rw [signedSeedFullFourModeSeedWeights_eq_neg]
  exact signedSeedFourModeStageAJacobian_vecMul_seed
    signedSeedFullFourModeRowWeights j A0 T0 B0 G0 k

/-- Concrete full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`) positive-width cell exclusion
(`Rs = 1/32, h = π/256`) across all 48 rejected mixing bins (`SignedSeed.rejectMixing j = true`). -/
theorem signed_seed_full_four_mode_rejected_cell_stage_a_excluded
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ) (Dactual : Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hExactX :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0)
    (hExactY :
      1 + (-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ l, SignedSeed.signs l * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 Dactual i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i -
            stageALinearPerturbation signedSeedFullFourModeJSeed
              (signedSeedJTheta A0 (SignedSeed.mixAngle j) B0 G0) s theta i)) ≤
        (1 / 8 : ℝ) ^ 2)
    (hZ :
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) :=
  signed_seed_four_mode_rejected_cell_stage_a_excluded
    signedSeedFullFourModeRowWeights
    (by rw [signedSeedFullFourModeRowWeights_l1_eq])
    j hj A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

/-- Concrete full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`) end-to-end Stage-A Jacobian
source cover: every actual `6 × 6` complex Hadamard matrix `H` in the closed
signed-seed ball (`Rs = 1/32`) is covered by a surviving angular cell
(`24 ≤ jt.val ∧ jt.val ≤ 39`) with comparison distance `< 1/8`. -/
theorem actual_source_surviving_cells_via_full_four_mode_stage_a_jacobian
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  actual_source_surviving_cells_via_four_mode_stage_a_jacobian
    signedSeedFullFourModeRowWeights
    (by rw [signedSeedFullFourModeRowWeights_l1_eq])
    (by rw [signedSeedFullFourModeRowWeights_l2_eq])
    H s hFlat hColumn hRow hEnergy hE hB hC

/-- General 4-mode seed perturbation at an arbitrary seed center `(a, b, c)`,
aligned with a linear combination `w : Fin 4 → ℝ` of all four rows of
`stageASeedJacobianRow a b c`. -/
noncomputable def generalFourModeJSeed
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ) (k : Fin 9) (_i : Fin 16) : ℂ :=
  ((∑ r : Fin 4, w r * stageASeedJacobianRow a b c r k : ℝ) : ℂ)

lemma generalFourModeJSeed_align
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ) (i : Fin 16) (k : Fin 9) :
    (star (D i) * generalFourModeJSeed a b c w k i).re =
      ∑ r : Fin 4, (w r * (D i).re) * stageASeedJacobianRow a b c r k := by
  dsimp only [generalFourModeJSeed]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- At an arbitrary seed center `(a, b, c)` and comparison center `D : Fin 16 → ℂ`,
for any 4-mode weight vector `w : Fin 4 → ℝ` and flat dual weights `y : Fin 16 → ℝ`,
choosing `x r = -(∑ i : Fin 16, y i * (D i).re) * w r` cancels all 9 seed columns
of `stageAJacobian a b c D (generalFourModeJSeed a b c w) Jtheta` identically to zero. -/
theorem generalFourModeStageAJacobian_vecMul_seed
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ) (k : Fin 9) :
    (Fin.append
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y ᵥ*
      stageAJacobian a b c D (generalFourModeJSeed a b c w) Jtheta)
      (Fin.castAdd 4 k) = 0 := by
  have hWeights :
      (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) =
        (fun r : Fin 4 => -∑ i : Fin 16, y i * (w r * (D i).re)) := by
    funext r
    have hFactor :
        (∑ i : Fin 16, y i * (w r * (D i).re)) =
          (∑ i : Fin 16, y i * (D i).re) * w r := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith [hFactor]
  rw [hWeights]
  exact stageAJacobian_four_row_cancellation a b c D
    (generalFourModeJSeed a b c w) Jtheta
    (fun r i => w r * (D i).re) y
    (generalFourModeJSeed_align a b c w D) k

/-- Concrete `20 × 13` Stage-A Jacobian matrix at an arbitrary seed center `(a, b, c)`
and comparison center `D` with 4-mode seed-comparison coupling `generalFourModeJSeed a b c w`. -/
noncomputable def generalFourModeStageAJacobian
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ) :
    Matrix (Fin 20) (Fin 13) ℝ :=
  stageAJacobian a b c D (generalFourModeJSeed a b c w) Jtheta

/-- At `Jseed = 0` and dual seed multiplier `x = 0`, all 9 seed columns of
`stageAJacobian` vanish identically. -/
theorem stageAJacobian_zero_vecMul_seed
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ) (y : Fin 16 → ℝ) (k : Fin 9) :
    (Fin.append (fun _ : Fin 4 => (0 : ℝ)) y ᵥ*
        stageAJacobian a b c D (fun _ _ => 0) Jtheta)
      (Fin.castAdd 4 k) = 0 := by
  rw [stageAJacobian_vecMul_seed]
  simp only [zero_mul, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero]

/-- Choosing the dual seed multiplier `x r = -(∑ i, y i * (D i).re) * w r` reduces
`stageALinearSupport` of `generalFourModeStageAJacobian` to the uncoupled `Jseed = 0, x = 0`
linear support at any center `(a, b, c)` and comparison center `D`. -/
theorem generalFourModeStageAJacobian_linearSupport_eq
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ) (Rs h : ℝ) :
    stageALinearSupport
        (generalFourModeStageAJacobian a b c w D Jtheta)
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs h =
      stageALinearSupport
        (stageAJacobian a b c D (fun _ _ => 0) Jtheta)
        (fun _ => 0) y Rs h := by
  dsimp only [stageALinearSupport, generalFourModeStageAJacobian]
  simp only [generalFourModeStageAJacobian_vecMul_seed,
    stageAJacobian_zero_vecMul_seed,
    stageAJacobian_vecMul_theta]

/-- Explicit `ℓ₁`-weighted upper bound on `stageARemainderSupport` for the general-center
4-mode dual seed multiplier `x r = -(∑ i, y i * (D i).re) * w r`. -/
theorem generalFourModeStageAJacobian_remainderSupport_le_l1
    (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) (Rs Er : ℝ) :
    stageARemainderSupport D
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs Er ≤
      (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
        stageARemainderSupport D (fun _ => 0) y Rs Er := by
  let c : ℝ := ∑ i : Fin 16, y i * (D i).re
  have hNeg :
      (fun r : Fin 4 => -c * w r) = (fun r : Fin 4 => -(c * w r)) := by
    funext r
    ring
  have hAbs :
      (∑ r : Fin 4, |c * w r|) = |c| * (∑ r : Fin 4, |w r|) := by
    simp_rw [abs_mul]
    rw [← Finset.mul_sum]
  have hBase := signedSeedFourModeStageAJacobian_remainderSupport_le_l1
    D (fun r : Fin 4 => c * w r) y Rs Er
  change stageARemainderSupport D (fun r : Fin 4 => -c * w r) y Rs Er ≤
    (Rs ^ 2 / 2) * |c| * (∑ r : Fin 4, |w r|) +
      stageARemainderSupport D (fun _ => 0) y Rs Er
  rw [hNeg]
  rw [hAbs, ← mul_assoc] at hBase
  exact hBase

/-- At any exact vanishing-constant seed center (`∀ r, stageASeedConstant a b c r = 0`),
the dual seed multiplier `x` does not change `stageAConstantDefect`. -/
theorem generalFourModeStageAJacobian_constantDefect_eq
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (D : Fin 16 → ℂ) (w : Fin 4 → ℝ) (y : Fin 16 → ℝ) :
    stageAConstantDefect a b c D
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y =
      stageAConstantDefect a b c D (fun _ => 0) y := by
  dsimp only [stageAConstantDefect]
  simp only [hConst, mul_zero, Finset.sum_const_zero, zero_add]

/-- General-center 4-mode Stage-A cell exclusion reduction: at any unit seed center `(a, b, c)`
with vanishing seed constants (`∀ r, stageASeedConstant a b c r = 0`), if the uncoupled
`Jseed = 0, x = 0` certificate has positive margin exceeding the 4-mode seed remainder
overhead `(Rs ^ 2 / 2) * |∑ i, y i * (D i).re| * (∑ r, |w r|)`, then any candidate
completion `Dactual` on the coupled 4-mode `(s, theta)` cell with seed perturbation
`generalFourModeJSeed a b c w` is excluded from being entrywise unit-modulus. -/
theorem general_four_mode_stage_a_cell_excluded_of_uncoupled
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr : 0 ≤ Er)
    (hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have hLin := generalFourModeStageAJacobian_linearSupport_eq a b c w D Jtheta y Rs h
  dsimp only [generalFourModeStageAJacobian] at hLin
  have hRemLe := generalFourModeStageAJacobian_remainderSupport_le_l1 D w y Rs Er
  have hDef := generalFourModeStageAJacobian_constantDefect_eq a b c hConst D w y
  exact not_stage_a_cell_of_jacobian_certificate
    a b c D Dactual (generalFourModeJSeed a b c w) Jtheta
    (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y s theta
    Rs h Er m z2 ha hb hc hRs hSeed hTheta hExactX hExactY hEr hRem hm hy hZ
    (by linarith [hLin, hRemLe, hDef, hMargin])

/-- The signed-seed 4-mode perturbation `signedSeedFourModeJSeed w` is definitionally
the specialization of `generalFourModeJSeed` to `(-1, SignedSeed.signs, SignedSeed.signs)`. -/
theorem signedSeedFourModeJSeed_eq_generalFourModeJSeed (w : Fin 4 → ℝ) :
    signedSeedFourModeJSeed w =
      generalFourModeJSeed (-1) SignedSeed.signs SignedSeed.signs w := rfl

/-- The signed-seed 4-mode Stage-A Jacobian `signedSeedFourModeStageAJacobian w A0 T0 B0 G0`
is definitionally the specialization of `generalFourModeStageAJacobian` to
`(-1, SignedSeed.signs, SignedSeed.signs)`, `signedSeedComparisonFlat A0 T0 B0 G0`,
and `signedSeedJTheta A0 T0 B0 G0`. -/
theorem signedSeedFourModeStageAJacobian_eq_generalFourModeStageAJacobian
    (w : Fin 4 → ℝ) (A0 T0 B0 G0 : ℝ) :
    signedSeedFourModeStageAJacobian w A0 T0 B0 G0 =
      generalFourModeStageAJacobian (-1) SignedSeed.signs SignedSeed.signs w
        (signedSeedComparisonFlat A0 T0 B0 G0)
        (signedSeedJTheta A0 T0 B0 G0) := rfl

/-- At any unit seed center `(a, b, c)` with vanishing constant seed defects
(`∀ r : Fin 4, stageASeedConstant a b c r = 0`), any phase vector `s : Fin 9 → ℝ`
on the closed ball `∑ k, s k ^ 2 ≤ Rs ^ 2` satisfying the exact 5-term shared-seed
phase equations has all four real linear seed forms
`stageASeedLinear a b c s r = ∑ k : Fin 9, stageASeedJacobianRow a b c r k * s k`
bounded in square by `(Rs ^ 2 / 2) ^ 2`. -/
theorem general_stageASeedLinear_sq_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (s : Fin 9 → ℝ) (Rs : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (r : Fin 4) :
    stageASeedLinear a b c s r ^ 2 ≤ (Rs ^ 2 / 2) ^ 2 := by
  obtain ⟨rhoX, rhoY, hEq, hRhoX, hRhoY⟩ :=
    stage_a_seed_equations_from_shared a b c s Rs ha hb hc hSeed hExactX hExactY
  have hNormX : rhoX.re ^ 2 + rhoX.im ^ 2 = Complex.normSq rhoX := by
    rw [Complex.normSq_apply]
    ring
  have hNormY : rhoY.re ^ 2 + rhoY.im ^ 2 = Complex.normSq rhoY := by
    rw [Complex.normSq_apply]
    ring
  fin_cases r
  · have hEq0 := hEq 0
    rw [hConst 0, zero_add] at hEq0
    dsimp only [stageASeedRemainder, Matrix.cons_val_zero] at hEq0
    have hNeg : stageASeedLinear a b c s 0 = -rhoX.re := by linarith [hEq0]
    change stageASeedLinear a b c s 0 ^ 2 ≤ (Rs ^ 2 / 2) ^ 2
    rw [hNeg]
    nlinarith [hNormX, hRhoX, sq_nonneg rhoX.im]
  · have hEq1 := hEq 1
    rw [hConst 1, zero_add] at hEq1
    dsimp only [stageASeedRemainder] at hEq1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hEq1
    have hNeg : stageASeedLinear a b c s 1 = -rhoX.im := by linarith [hEq1]
    change stageASeedLinear a b c s 1 ^ 2 ≤ (Rs ^ 2 / 2) ^ 2
    rw [hNeg]
    nlinarith [hNormX, hRhoX, sq_nonneg rhoX.re]
  · have hEq2 := hEq 2
    rw [hConst 2, zero_add] at hEq2
    dsimp only [stageASeedRemainder] at hEq2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hEq2
    have hNeg : stageASeedLinear a b c s 2 = -rhoY.re := by linarith [hEq2]
    change stageASeedLinear a b c s 2 ^ 2 ≤ (Rs ^ 2 / 2) ^ 2
    rw [hNeg]
    nlinarith [hNormY, hRhoY, sq_nonneg rhoY.im]
  · have hEq3 := hEq 3
    rw [hConst 3, zero_add] at hEq3
    dsimp only [stageASeedRemainder] at hEq3
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hEq3
    have hNeg : stageASeedLinear a b c s 3 = -rhoY.im := by linarith [hEq3]
    change stageASeedLinear a b c s 3 ^ 2 ≤ (Rs ^ 2 / 2) ^ 2
    rw [hNeg]
    nlinarith [hNormY, hRhoY, sq_nonneg rhoY.re]

/-- At `theta = 0`, `stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i`
evaluates to the 4-mode linear combination `∑ r : Fin 4, w r * stageASeedLinear a b c s r`. -/
lemma stageALinearPerturbation_generalFourMode_zero
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (Jtheta : Fin 4 → Fin 16 → ℂ) (s : Fin 9 → ℝ) (i : Fin 16) :
    stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i =
      ((∑ r : Fin 4, w r * stageASeedLinear a b c s r : ℝ) : ℂ) := by
  dsimp only [stageALinearPerturbation, generalFourModeJSeed, stageASeedLinear]
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- At `Jtheta = 0`, `stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i`
evaluates to the 4-mode linear combination `∑ r : Fin 4, w r * stageASeedLinear a b c s r`. -/
lemma stageALinearPerturbation_generalFourMode_zero_Jtheta
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16) :
    stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i =
      ((∑ r : Fin 4, w r * stageASeedLinear a b c s r : ℝ) : ℂ) := by
  dsimp only [stageALinearPerturbation, generalFourModeJSeed, stageASeedLinear]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Across all 16 flat coordinates, at any unit seed center `(a, b, c)` with
vanishing seed constants (`∀ r : Fin 4, stageASeedConstant a b c r = 0`), the
Frobenius energy of `stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0)`
on the closed ball `∑ k, s k ^ 2 ≤ Rs ^ 2` is bounded by
`64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2`. -/
theorem sum_normSq_generalFourModeJSeed_perturbation_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (Rs : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤
      64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 := by
  let L : Fin 4 → ℝ := fun r => stageASeedLinear a b c s r
  have hCS :
      (∑ r : Fin 4, w r * L r) ^ 2 ≤
        (∑ r : Fin 4, w r ^ 2) * (∑ r : Fin 4, L r ^ 2) := by
    simp only [Fin.sum_univ_four]
    have hLagrange :
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) *
          (L 0 ^ 2 + L 1 ^ 2 + L 2 ^ 2 + L 3 ^ 2) -
          (w 0 * L 0 + w 1 * L 1 + w 2 * L 2 + w 3 * L 3) ^ 2 =
        (w 0 * L 1 - w 1 * L 0) ^ 2 + (w 0 * L 2 - w 2 * L 0) ^ 2 +
          (w 0 * L 3 - w 3 * L 0) ^ 2 + (w 1 * L 2 - w 2 * L 1) ^ 2 +
          (w 1 * L 3 - w 3 * L 1) ^ 2 + (w 2 * L 3 - w 3 * L 2) ^ 2 := by ring
    have h01 : 0 ≤ (w 0 * L 1 - w 1 * L 0) ^ 2 := sq_nonneg _
    have h02 : 0 ≤ (w 0 * L 2 - w 2 * L 0) ^ 2 := sq_nonneg _
    have h03 : 0 ≤ (w 0 * L 3 - w 3 * L 0) ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (w 1 * L 2 - w 2 * L 1) ^ 2 := sq_nonneg _
    have h13 : 0 ≤ (w 1 * L 3 - w 3 * L 1) ^ 2 := sq_nonneg _
    have h23 : 0 ≤ (w 2 * L 3 - w 3 * L 2) ^ 2 := sq_nonneg _
    linarith
  have hLSum :
      (∑ r : Fin 4, L r ^ 2) ≤ 4 * (Rs ^ 2 / 2) ^ 2 := by
    have hLe :
        (∑ r : Fin 4, L r ^ 2) ≤ ∑ _r : Fin 4, (Rs ^ 2 / 2) ^ 2 :=
      Finset.sum_le_sum (fun r _ =>
        general_stageASeedLinear_sq_le a b c ha hb hc hConst s Rs hSeed hExactX hExactY r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hLe
    linarith [hLe]
  have hWNonneg : 0 ≤ ∑ r : Fin 4, w r ^ 2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg (w r))
  have hProd :
      (∑ r : Fin 4, w r * L r) ^ 2 ≤
        4 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hLSum hWNonneg
    have hAssoc :
        (∑ r : Fin 4, w r ^ 2) * (4 * (Rs ^ 2 / 2) ^ 2) =
          4 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 := by ring
    linarith [hCS, h1, hAssoc]
  have hTerm (i : Fin 16) :
      Complex.normSq
        (stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i) =
      (∑ r : Fin 4, w r * L r) ^ 2 := by
    rw [stageALinearPerturbation_generalFourMode_zero, Complex.normSq_ofReal]
    dsimp only [L]
    ring
  simp_rw [hTerm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  have h64 :
      16 * (4 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) =
        64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 := by ring
  linarith [hProd, h64]

/-- Across all 16 flat coordinates, at `Jtheta = 0` and any angular offset `theta`,
the Frobenius energy of `stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta`
on the closed ball `∑ k, s k ^ 2 ≤ Rs ^ 2` is bounded by
`64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2`. -/
theorem sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ) (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (Rs : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0) :
    (∑ i : Fin 16,
      Complex.normSq
        (stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤
      64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2 := by
  have hEq (i : Fin 16) :
      stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i =
        stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s (fun _ => 0) i := by
    rw [stageALinearPerturbation_generalFourMode_zero_Jtheta,
      stageALinearPerturbation_generalFourMode_zero]
  simp_rw [hEq]
  exact sum_normSq_generalFourModeJSeed_perturbation_le
    a b c ha hb hc hConst w (fun _ _ => 0) s Rs hSeed hExactX hExactY

/-- When both `Jseed` and `Jtheta` vanish and `x = 0`, the Stage-A linear support vanishes. -/
theorem stageALinearSupport_zero_jseed_zero_jtheta
    (a : ℂ) (b c : Fin 4 → ℂ) (D : Fin 16 → ℂ)
    (y : Fin 16 → ℝ) (Rs h : ℝ) :
    stageALinearSupport
      (stageAJacobian a b c D (fun _ _ => 0) (fun _ _ => 0))
      (fun _ => 0) y Rs h = 0 := by
  dsimp only [stageALinearSupport]
  simp only [stageAJacobian_zero_vecMul_seed, stageAJacobian_vecMul_theta,
    zero_sq, mul_zero, Complex.zero_re, Finset.sum_const_zero,
    Real.sqrt_zero, abs_zero, add_zero]

/-- For `generalFourModeStageAJacobian` with `Jtheta = 0`, the dual multiplier
`x_r = -(∑ i, y_i Re(D_i)) w_r` makes `stageALinearSupport` identically zero. -/
theorem generalFourModeStageAJacobian_zero_jtheta_linearSupport_eq_zero
    (a : ℂ) (b c : Fin 4 → ℂ) (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ) (y : Fin 16 → ℝ) (Rs h : ℝ) :
    stageALinearSupport
        (generalFourModeStageAJacobian a b c w D (fun _ _ => 0))
        (fun r : Fin 4 => -(∑ i : Fin 16, y i * (D i).re) * w r) y Rs h = 0 := by
  rw [generalFourModeStageAJacobian_linearSupport_eq,
    stageALinearSupport_zero_jseed_zero_jtheta]

/-- Weighted `(9/8, 9)` quadratic remainder bound for `generalFourModeJSeed` when `Jtheta = 0`
at any vanishing-constant unit seed center `(a, b, c)`. -/
theorem general_four_mode_zero_jtheta_remainder_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs z2 : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2) :
    (∑ i : Fin 16,
      Complex.normSq
        (Dactual i - D i -
          stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) := by
  have hSumWeighted :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤
      (9 / 8 : ℝ) * (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) +
        9 * (∑ i : Fin 16,
          Complex.normSq
            (stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact normSq_sub_le_weighted_eight _ _
  have hPert := sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le
    a b c ha hb hc hConst w s theta Rs hSeed hExactX hExactY
  linarith [hSumWeighted, hZ, hPert]

/-- Weighted `(9/8, 9)` quadratic remainder bound for `generalFourModeJSeed` at `theta = 0`
at any vanishing-constant unit seed center `(a, b, c)`. -/
theorem general_four_mode_theta_zero_remainder_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (Rs z2 : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2) :
    (∑ i : Fin 16,
      Complex.normSq
        (Dactual i - D i -
          stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) := by
  have hSumWeighted :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤
      (9 / 8 : ℝ) * (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) +
        9 * (∑ i : Fin 16,
          Complex.normSq
            (stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact normSq_sub_le_weighted_eight _ _
  have hPert := sum_normSq_generalFourModeJSeed_perturbation_le
    a b c ha hb hc hConst w Jtheta s Rs hSeed hExactX hExactY
  linarith [hSumWeighted, hZ, hPert]

/-- Self-contained Stage-A cell exclusion theorem for `generalFourModeStageAJacobian` with
`Jtheta = 0` at any vanishing-constant unit seed center `(a, b, c)`, automatically discharging
the Taylor remainder hypothesis `hRem` from `(9/8) z2 + 576 (∑ w_r^2) (Rs^2/2)^2 ≤ Er^2`. -/
theorem general_four_mode_zero_jtheta_cell_excluded
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hMargin :
      (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
        stageARemainderSupport D (fun _ => 0) y Rs Er +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have hRem0 := general_four_mode_zero_jtheta_remainder_le
    a b c ha hb hc hConst w D Dactual s theta Rs z2 hSeed hExactX hExactY hZ
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation
              (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) ≤ Er ^ 2 :=
    hRem0.trans hErSq
  have hLin0 := stageALinearSupport_zero_jseed_zero_jtheta a b c D y Rs h
  exact general_four_mode_stage_a_cell_excluded_of_uncoupled
    a b c hConst w D Dactual (fun _ _ => 0) y s theta Rs h Er m z2
    ha hb hc hRs hSeed hTheta hExactX hExactY hEr hRem hm hy hZ
    (by linarith [hLin0, hMargin])

/-- Self-contained Stage-A cell exclusion theorem for `generalFourModeStageAJacobian` at
`theta = 0` at any vanishing-constant unit seed center `(a, b, c)`, automatically discharging
`hRem` from `(9/8) z2 + 576 (∑ w_r^2) (Rs^2/2)^2 ≤ Er^2`. -/
theorem general_four_mode_theta_zero_cell_excluded
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ)
    (Rs h Er m z2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh : 0 ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ h := by
    intro _
    rw [abs_zero]
    exact hh
  have hRem0 := general_four_mode_theta_zero_remainder_le
    a b c ha hb hc hConst w D Dactual Jtheta s Rs z2 hSeed hExactX hExactY hZ
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation
              (generalFourModeJSeed a b c w) Jtheta s (fun _ => 0) i)) ≤ Er ^ 2 :=
    hRem0.trans hErSq
  exact general_four_mode_stage_a_cell_excluded_of_uncoupled
    a b c hConst w D Dactual Jtheta y s (fun _ => 0) Rs h Er m z2
    ha hb hc hRs hSeed hTheta hExactX hExactY hEr hRem hm hy hZ hMargin

/-- At any seed center `(a, b, c)` satisfying both exact 5-term center sum equations
`1 + a + ∑ j, b j = 0` and `1 + a + ∑ j, c j = 0`, all four real constant seed defects
`stageASeedConstant a b c r` vanish identically. -/
theorem stageASeedConstant_zero_of_exact_center
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hCenterX : 1 + a + ∑ j, b j = 0)
    (hCenterY : 1 + a + ∑ j, c j = 0)
    (r : Fin 4) :
    stageASeedConstant a b c r = 0 := by
  fin_cases r
  · change stageASeedConstant a b c 0 = 0
    simp only [stageASeedConstant, hCenterX, zero_div, Complex.zero_re, Matrix.cons_val_zero]
  · change stageASeedConstant a b c 1 = 0
    simp only [stageASeedConstant, hCenterX, zero_div, Complex.zero_im,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  · change stageASeedConstant a b c 2 = 0
    simp only [stageASeedConstant, hCenterY, zero_div, Complex.zero_re,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · change stageASeedConstant a b c 3 = 0
    simp only [stageASeedConstant, hCenterY, zero_div, Complex.zero_im,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- Any `6 × 6` matrix `H` satisfying the row and column Gram identities whose
top-left `2 × 2`, top-right `2 × 4`, and bottom-left `4 × 2` blocks have the
general-center phase form around `(a, b, c)` satisfies both exact 5-term
shared-seed phase equations. -/
theorem shared_seed_equations_of_general_seed_blocks
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ) (s : Fin 9 → ℝ)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ)))) :
    (1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
      (∑ l : Fin 4, b l * Complex.exp
        (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))) = 0) ∧
    (1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
      (∑ l : Fin 4, c l * Complex.exp
        (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ))) = 0) := by
  have hGrams := completion_actual_block_grams H hColumn hRow
  have hEB := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hGrams.2.2.1
  have hEC := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hGrams.1
  dsimp only at hEB hEC
  rw [hE, hB, Matrix.add_apply, seedBlockE_row_gram_10, seedBlockB_row_gram_10] at hEB
  rw [hE, hC, Matrix.add_apply, seedBlockE_col_gram_01, seedBlockC_col_gram_01] at hEC
  have hRhs10 : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 := by
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  have hRhs01 : ((6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  rw [hRhs10] at hEB
  rw [hRhs01] at hEC
  exact ⟨hEB, hEC⟩

/-- General-center actual-Hadamard-source Stage-A cell exclusion at `Jtheta = 0`:
for any exact unit seed center `(a, b, c)` with `1 + a + ∑ j, b j = 0` and
`1 + a + ∑ j, c j = 0`, any actual `6 × 6` complex Hadamard matrix `H` in the
closed seed ball `∑ k, s k ^ 2 ≤ Rs ^ 2` around `(a, b, c)` cannot have
`completionBlockD H` within squared Frobenius distance `z2` of `D` whenever
the uncoupled `Jtheta = 0` margin exceeds the 4-mode seed remainder overhead. -/
theorem general_four_mode_actual_source_zero_jtheta_cell_excluded
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hCenterX : 1 + a + ∑ j, b j = 0)
    (hCenterY : 1 + a + ∑ j, c j = 0)
    (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 : ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))))
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hMargin :
      (Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
        stageARemainderSupport D (fun _ => 0) y Rs Er +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) := by
  intro hZ
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_general_seed_blocks H a b c s hColumn hRow hE hB hC
  have hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0 :=
    stageASeedConstant_zero_of_exact_center a b c hCenterX hCenterY
  have hFlatD : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i) = 1 :=
    flattenMatrix4_normSq_eq_one (completionBlockD H)
      (fun r col => hFlat (Fin.natAdd 2 r) (Fin.natAdd 2 col))
  exact general_four_mode_zero_jtheta_cell_excluded
    a b c hConst w D (flattenMatrix4 (completionBlockD H)) y s theta Rs h Er m z2
    ha hb hc hRs hSeed hTheta hExactX hExactY hEr hErSq hm hy hZ hMargin hFlatD

/-- General-center actual-Hadamard-source Stage-A cell exclusion at `theta = 0`:
for any exact unit seed center `(a, b, c)` with `1 + a + ∑ j, b j = 0` and
`1 + a + ∑ j, c j = 0`, any actual `6 × 6` complex Hadamard matrix `H` in the
closed seed ball `∑ k, s k ^ 2 ≤ Rs ^ 2` around `(a, b, c)` cannot have
`completionBlockD H` within squared Frobenius distance `z2` of `D` whenever
the uncoupled `theta = 0` margin exceeds the 4-mode seed remainder overhead. -/
theorem general_four_mode_actual_source_theta_zero_cell_excluded
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hCenterX : 1 + a + ∑ j, b j = 0)
    (hCenterY : 1 + a + ∑ j, c j = 0)
    (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ)
    (Rs h Er m z2 : ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh : 0 ≤ h)
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))))
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 9 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) := by
  intro hZ
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_general_seed_blocks H a b c s hColumn hRow hE hB hC
  have hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0 :=
    stageASeedConstant_zero_of_exact_center a b c hCenterX hCenterY
  have hFlatD : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i) = 1 :=
    flattenMatrix4_normSq_eq_one (completionBlockD H)
      (fun r col => hFlat (Fin.natAdd 2 r) (Fin.natAdd 2 col))
  exact general_four_mode_theta_zero_cell_excluded
    a b c hConst w D (flattenMatrix4 (completionBlockD H)) Jtheta y s Rs h Er m z2
    ha hb hc hRs hSeed hh hExactX hExactY hEr hErSq hm hy hZ hMargin hFlatD

/-- Decomposition of `stageALinearPerturbation` into its `Jtheta = 0` seed part
and its 4-mode angular perturbation `∑ k : Fin 4, (theta k : ℂ) * Jtheta k i`. -/
lemma stageALinearPerturbation_eq_add_zero_Jtheta
    (Jseed : Fin 9 → Fin 16 → ℂ) (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ) (i : Fin 16) :
    stageALinearPerturbation Jseed Jtheta s theta i =
      stageALinearPerturbation Jseed (fun _ _ => 0) s theta i +
        (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i) := by
  dsimp only [stageALinearPerturbation]
  simp only [mul_zero, Finset.sum_const_zero, add_zero]

/-- Three-term square-root-free weighted Young inequality for `Complex.normSq (u - (v + w))`
with weights `(9/8, 18, 18)`. -/
lemma normSq_sub_add_le_weighted_eight (u v w : ℂ) :
    Complex.normSq (u - (v + w)) ≤
      (9 / 8 : ℝ) * Complex.normSq u + 18 * Complex.normSq v + 18 * Complex.normSq w := by
  have hRe1 : 0 ≤ (u.re + 8 * v.re + 8 * w.re) ^ 2 := sq_nonneg _
  have hIm1 : 0 ≤ (u.im + 8 * v.im + 8 * w.im) ^ 2 := sq_nonneg _
  have hRe2 : 0 ≤ (v.re - w.re) ^ 2 := sq_nonneg _
  have hIm2 : 0 ≤ (v.im - w.im) ^ 2 := sq_nonneg _
  have hId :
      (9 / 8 : ℝ) * Complex.normSq u + 18 * Complex.normSq v + 18 * Complex.normSq w -
        Complex.normSq (u - (v + w)) =
      (1 / 8 : ℝ) * ((u.re + 8 * v.re + 8 * w.re) ^ 2 + (u.im + 8 * v.im + 8 * w.im) ^ 2) +
        9 * ((v.re - w.re) ^ 2 + (v.im - w.im) ^ 2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  linarith

/-- Full weighted `(9/8, 18, 18)` quadratic remainder bound for `generalFourModeJSeed`
with arbitrary non-zero `(Jtheta, theta)` at any vanishing-constant unit seed center `(a, b, c)`. -/
theorem general_four_mode_full_remainder_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs z2 zTheta2 : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hZTheta :
      (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2) :
    (∑ i : Fin 16,
      Complex.normSq
        (Dactual i - D i -
          stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 := by
  have hSumWeighted :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤
      (9 / 8 : ℝ) * (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) +
        18 * (∑ i : Fin 16,
          Complex.normSq
            (stageALinearPerturbation (generalFourModeJSeed a b c w) (fun _ _ => 0) s theta i)) +
        18 * (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [stageALinearPerturbation_eq_add_zero_Jtheta]
    exact normSq_sub_add_le_weighted_eight _ _ _
  have hPert := sum_normSq_generalFourModeJSeed_perturbation_zero_Jtheta_le
    a b c ha hb hc hConst w s theta Rs hSeed hExactX hExactY
  linarith [hSumWeighted, hZ, hPert, hZTheta]

/-- Full general-center 4-mode Stage-A cell exclusion theorem with arbitrary non-zero
`(Jtheta, theta)`, automatically discharging `hRem` from the 3-term weighted quadratic
envelope `(9/8) z2 + 18 * (64 * (∑ w_r^2) * (Rs^2/2)^2) + 18 * zTheta2 ≤ Er^2`. -/
theorem general_four_mode_full_cell_excluded
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 zTheta2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hZTheta :
      (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 ≤
        Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have hRem0 := general_four_mode_full_remainder_le
    a b c ha hb hc hConst w D Dactual Jtheta s theta Rs z2 zTheta2
    hSeed hExactX hExactY hZ hZTheta
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation
              (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤ Er ^ 2 :=
    hRem0.trans hErSq
  exact general_four_mode_stage_a_cell_excluded_of_uncoupled
    a b c hConst w D Dactual Jtheta y s theta Rs h Er m z2
    ha hb hc hRs hSeed hTheta hExactX hExactY hEr hRem hm hy hZ hMargin

/-- Full general-center actual-Hadamard-source Stage-A cell exclusion with arbitrary
non-zero `(Jtheta, theta)` at any exact unit seed center `(a, b, c)`. -/
theorem general_four_mode_actual_source_full_cell_excluded
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hCenterX : 1 + a + ∑ j, b j = 0)
    (hCenterY : 1 + a + ∑ j, c j = 0)
    (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 zTheta2 : ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))))
    (hZTheta :
      (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤ zTheta2)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) + 18 * zTheta2 ≤
        Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) := by
  intro hZ
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_general_seed_blocks H a b c s hColumn hRow hE hB hC
  have hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0 :=
    stageASeedConstant_zero_of_exact_center a b c hCenterX hCenterY
  have hFlatD : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i) = 1 :=
    flattenMatrix4_normSq_eq_one (completionBlockD H)
      (fun r col => hFlat (Fin.natAdd 2 r) (Fin.natAdd 2 col))
  exact general_four_mode_full_cell_excluded
    a b c hConst w D (flattenMatrix4 (completionBlockD H)) Jtheta y s theta Rs h Er m z2 zTheta2
    ha hb hc hRs hSeed hTheta hExactX hExactY hZTheta hEr hErSq hm hy hZ hMargin hFlatD

/-- Four-term complex Cauchy-Schwarz inequality `‖∑_{k=0}^3 u_k‖² ≤ 4 ∑_{k=0}^3 ‖u_k‖²`,
proved via the exact 6-pair sum-of-squares identity. -/
theorem normSq_sum_fin4_le (u : Fin 4 → ℂ) :
    Complex.normSq (∑ k : Fin 4, u k) ≤ 4 * ∑ k : Fin 4, Complex.normSq (u k) := by
  simp only [Fin.sum_univ_four]
  have hRe01 : 0 ≤ ((u 0).re - (u 1).re) ^ 2 := sq_nonneg _
  have hRe02 : 0 ≤ ((u 0).re - (u 2).re) ^ 2 := sq_nonneg _
  have hRe03 : 0 ≤ ((u 0).re - (u 3).re) ^ 2 := sq_nonneg _
  have hRe12 : 0 ≤ ((u 1).re - (u 2).re) ^ 2 := sq_nonneg _
  have hRe13 : 0 ≤ ((u 1).re - (u 3).re) ^ 2 := sq_nonneg _
  have hRe23 : 0 ≤ ((u 2).re - (u 3).re) ^ 2 := sq_nonneg _
  have hIm01 : 0 ≤ ((u 0).im - (u 1).im) ^ 2 := sq_nonneg _
  have hIm02 : 0 ≤ ((u 0).im - (u 2).im) ^ 2 := sq_nonneg _
  have hIm03 : 0 ≤ ((u 0).im - (u 3).im) ^ 2 := sq_nonneg _
  have hIm12 : 0 ≤ ((u 1).im - (u 2).im) ^ 2 := sq_nonneg _
  have hIm13 : 0 ≤ ((u 1).im - (u 3).im) ^ 2 := sq_nonneg _
  have hIm23 : 0 ≤ ((u 2).im - (u 3).im) ^ 2 := sq_nonneg _
  have hId :
      4 * (Complex.normSq (u 0) + Complex.normSq (u 1) +
        Complex.normSq (u 2) + Complex.normSq (u 3)) -
        Complex.normSq (u 0 + u 1 + u 2 + u 3) =
      ((u 0).re - (u 1).re) ^ 2 + ((u 0).re - (u 2).re) ^ 2 +
        ((u 0).re - (u 3).re) ^ 2 + ((u 1).re - (u 2).re) ^ 2 +
        ((u 1).re - (u 3).re) ^ 2 + ((u 2).re - (u 3).re) ^ 2 +
        (((u 0).im - (u 1).im) ^ 2 + ((u 0).im - (u 2).im) ^ 2 +
          ((u 0).im - (u 3).im) ^ 2 + ((u 1).im - (u 2).im) ^ 2 +
          ((u 1).im - (u 3).im) ^ 2 + ((u 2).im - (u 3).im) ^ 2) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  linarith

/-- Coordinatewise box bound for the 4-mode angular linear perturbation: on the box
`∀ k, |theta k| ≤ h`, `‖∑_k theta_k Jtheta_{k,i}‖² ≤ 4 h² ∑_k ‖Jtheta_{k,i}‖²`. -/
theorem normSq_sum_theta_Jtheta_le
    (Jtheta : Fin 4 → Fin 16 → ℂ) (theta : Fin 4 → ℝ) (h : ℝ)
    (_hh : 0 ≤ h) (htheta : ∀ k : Fin 4, |theta k| ≤ h) (i : Fin 16) :
    Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i) ≤
      4 * h ^ 2 * ∑ k : Fin 4, Complex.normSq (Jtheta k i) := by
  have hCS := normSq_sum_fin4_le (fun k : Fin 4 => (theta k : ℂ) * Jtheta k i)
  have hMulNormSq (k : Fin 4) :
      Complex.normSq ((theta k : ℂ) * Jtheta k i) =
        theta k ^ 2 * Complex.normSq (Jtheta k i) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hTermLe (k : Fin 4) :
      theta k ^ 2 * Complex.normSq (Jtheta k i) ≤
        h ^ 2 * Complex.normSq (Jtheta k i) := by
    have hPos : theta k ≤ h := (le_abs_self (theta k)).trans (htheta k)
    have hNeg : -theta k ≤ h := (neg_le_abs (theta k)).trans (htheta k)
    have hProd : 0 ≤ (h - theta k) * (h + theta k) :=
      mul_nonneg (by linarith [hPos]) (by linarith [hNeg])
    have hId : (h - theta k) * (h + theta k) = h ^ 2 - theta k ^ 2 := by ring
    have hSq : theta k ^ 2 ≤ h ^ 2 := by linarith [hProd, hId]
    exact mul_le_mul_of_nonneg_right hSq (Complex.normSq_nonneg (Jtheta k i))
  have hSumLe :
      (∑ k : Fin 4, Complex.normSq ((theta k : ℂ) * Jtheta k i)) ≤
        h ^ 2 * ∑ k : Fin 4, Complex.normSq (Jtheta k i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [hMulNormSq k]
    exact hTermLe k
  have hAssoc :
      4 * (h ^ 2 * ∑ k : Fin 4, Complex.normSq (Jtheta k i)) =
        4 * h ^ 2 * ∑ k : Fin 4, Complex.normSq (Jtheta k i) := by ring
  linarith [hCS, hSumLe, hAssoc]

/-- Global box-and-Frobenius bound for the 4-mode angular linear perturbation energy across
all 16 flat coordinates on the box `∀ k, |theta k| ≤ h`. -/
theorem sum_normSq_theta_Jtheta_le
    (Jtheta : Fin 4 → Fin 16 → ℂ) (theta : Fin 4 → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (htheta : ∀ k : Fin 4, |theta k| ≤ h) :
    (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤
      4 * h ^ 2 * ∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact normSq_sum_theta_Jtheta_le Jtheta theta h hh htheta i

/-- Box-and-Frobenius weighted `(9/8, 18, 72)` quadratic remainder bound for `generalFourModeJSeed`
on `|theta_k| ≤ h` with Frobenius bound `∑ i, ∑ k, ‖Jtheta k i‖² ≤ JFrob2` at any
vanishing-constant unit seed center `(a, b, c)`. -/
theorem general_four_mode_box_remainder_le
    (a : ℂ) (b c : Fin 4 → ℂ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h z2 JFrob2 : ℝ)
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh : 0 ≤ h)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hJFrob :
      (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2) :
    (∑ i : Fin 16,
      Complex.normSq
        (Dactual i - D i -
          stageALinearPerturbation (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
        72 * h ^ 2 * JFrob2 := by
  have hThetaSum := sum_normSq_theta_Jtheta_le Jtheta theta h hh hTheta
  have hFourNonneg : 0 ≤ 4 * h ^ 2 := mul_nonneg (by norm_num) (sq_nonneg h)
  have hFrobScaled :
      4 * h ^ 2 * (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤
        4 * h ^ 2 * JFrob2 :=
    mul_le_mul_of_nonneg_left hJFrob hFourNonneg
  have hZTheta :
      (∑ i : Fin 16, Complex.normSq (∑ k : Fin 4, (theta k : ℂ) * Jtheta k i)) ≤
        4 * h ^ 2 * JFrob2 :=
    hThetaSum.trans hFrobScaled
  have hFull := general_four_mode_full_remainder_le
    a b c ha hb hc hConst w D Dactual Jtheta s theta Rs z2 (4 * h ^ 2 * JFrob2)
    hSeed hExactX hExactY hZ hZTheta
  have h72 : 18 * (4 * h ^ 2 * JFrob2) = 72 * h ^ 2 * JFrob2 := by ring
  linarith [hFull, h72]

/-- Box-certified general-center 4-mode Stage-A cell exclusion theorem where the `theta`
perturbation energy is bounded purely by the box half-width `h` and the `theta`-independent
Frobenius bound `∑ i, ∑ k, ‖Jtheta k i‖² ≤ JFrob2`. -/
theorem general_four_mode_box_cell_excluded
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0)
    (w : Fin 4 → ℝ)
    (D Dactual : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 JFrob2 : ℝ)
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh : 0 ≤ h) (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hExactX :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, b j * Complex.exp
          (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))) = 0)
    (hExactY :
      1 + a * Complex.exp (Complex.I * (s 0 : ℂ)) +
        (∑ j, c j * Complex.exp
          (Complex.I * (s (Fin.natAdd 4 j).succ : ℂ))) = 0)
    (hJFrob :
      (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
        72 * h ^ 2 * JFrob2 ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hZ : (∑ i : Fin 16, Complex.normSq (Dactual i - D i)) ≤ z2)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ (∀ i : Fin 16, Complex.normSq (Dactual i) = 1) := by
  have hRem0 := general_four_mode_box_remainder_le
    a b c ha hb hc hConst w D Dactual Jtheta s theta Rs h z2 JFrob2
    hSeed hh hTheta hExactX hExactY hZ hJFrob
  have hRem :
      (∑ i : Fin 16,
        Complex.normSq
          (Dactual i - D i -
            stageALinearPerturbation
              (generalFourModeJSeed a b c w) Jtheta s theta i)) ≤ Er ^ 2 :=
    hRem0.trans hErSq
  exact general_four_mode_stage_a_cell_excluded_of_uncoupled
    a b c hConst w D Dactual Jtheta y s theta Rs h Er m z2
    ha hb hc hRs hSeed hTheta hExactX hExactY hEr hRem hm hy hZ hMargin

/-- Box-certified general-center actual-Hadamard-source Stage-A cell exclusion at any
exact unit seed center `(a, b, c)` using only the `theta`-independent Frobenius bound
`∑ i, ∑ k, ‖Jtheta k i‖² ≤ JFrob2`. -/
theorem general_four_mode_actual_source_box_cell_excluded
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (a : ℂ) (b c : Fin 4 → ℂ)
    (hCenterX : 1 + a + ∑ j, b j = 0)
    (hCenterY : 1 + a + ∑ j, c j = 0)
    (w : Fin 4 → ℝ)
    (D : Fin 16 → ℂ)
    (Jtheta : Fin 4 → Fin 16 → ℂ)
    (y : Fin 16 → ℝ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (Rs h Er m z2 JFrob2 : ℝ)
    (hFlat : ∀ i j, Complex.normSq (H i j) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (ha : Complex.normSq a = 1)
    (hb : ∀ j, Complex.normSq (b j) = 1)
    (hc : ∀ j, Complex.normSq (c j) = 1)
    (hRs : 0 ≤ Rs) (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ Rs ^ 2)
    (hh : 0 ≤ h) (hTheta : ∀ k : Fin 4, |theta k| ≤ h)
    (hE : completionBlockE H = seedBlockE
      (a * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun j : Fin 4 => b j *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 j).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun i : Fin 4 => c i *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 i).succ : ℂ))))
    (hJFrob :
      (∑ i : Fin 16, ∑ k : Fin 4, Complex.normSq (Jtheta k i)) ≤ JFrob2)
    (hEr : 0 ≤ Er)
    (hErSq :
      (9 / 8 : ℝ) * z2 + 18 * (64 * (∑ r : Fin 4, w r ^ 2) * (Rs ^ 2 / 2) ^ 2) +
        72 * h ^ 2 * JFrob2 ≤ Er ^ 2)
    (hm : 0 ≤ m) (hy : ∀ i : Fin 16, -y i ≤ m)
    (hMargin :
      stageALinearSupport (stageAJacobian a b c D (fun _ _ => 0) Jtheta) (fun _ => 0) y Rs h +
        ((Rs ^ 2 / 2) * |∑ i : Fin 16, y i * (D i).re| * (∑ r : Fin 4, |w r|) +
          stageARemainderSupport D (fun _ => 0) y Rs Er) +
        m * z2 / 2 <
        stageAConstantDefect a b c D (fun _ => 0) y) :
    ¬ ((∑ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i - D i)) ≤ z2) := by
  intro hZ
  obtain ⟨hExactX, hExactY⟩ :=
    shared_seed_equations_of_general_seed_blocks H a b c s hColumn hRow hE hB hC
  have hConst : ∀ r : Fin 4, stageASeedConstant a b c r = 0 :=
    stageASeedConstant_zero_of_exact_center a b c hCenterX hCenterY
  have hFlatD : ∀ i : Fin 16, Complex.normSq (flattenMatrix4 (completionBlockD H) i) = 1 :=
    flattenMatrix4_normSq_eq_one (completionBlockD H)
      (fun r col => hFlat (Fin.natAdd 2 r) (Fin.natAdd 2 col))
  exact general_four_mode_box_cell_excluded
    a b c hConst w D (flattenMatrix4 (completionBlockD H)) Jtheta y s theta Rs h Er m z2 JFrob2
    ha hb hc hRs hSeed hh hTheta hExactX hExactY hJFrob hEr hErSq hm hy hZ hMargin hFlatD

/-- The signed-seed `E`-block scalar center `-1` has unit modulus squared. -/
theorem signedSeed_center_normSq_a0 :
    Complex.normSq (-1 : ℂ) = 1 := by
  norm_num

/-- Every coordinate of the signed-seed `B`-block center `SignedSeed.signs` has unit modulus squared. -/
theorem signedSeed_center_normSq_b0 (j : Fin 4) :
    Complex.normSq (SignedSeed.signs j) = 1 :=
  SignedSeed.signs_unit j

/-- Every coordinate of the signed-seed `C`-block center `SignedSeed.signs` has unit modulus squared. -/
theorem signedSeed_center_normSq_c0 (j : Fin 4) :
    Complex.normSq (SignedSeed.signs j) = 1 :=
  SignedSeed.signs_unit j

/-- Exact 5-term zero-sum condition `1 + a + ∑ j, b j = 0` at the signed seed center `(-1, SignedSeed.signs)`. -/
theorem signedSeed_center_sum_x :
    (1 : ℂ) + (-1 : ℂ) + (∑ j : Fin 4, SignedSeed.signs j) = 0 := by
  rw [SignedSeed.signs_sum]
  ring

/-- Exact 5-term zero-sum condition `1 + a + ∑ j, c j = 0` at the signed seed center `(-1, SignedSeed.signs)`. -/
theorem signedSeed_center_sum_y :
    (1 : ℂ) + (-1 : ℂ) + (∑ j : Fin 4, SignedSeed.signs j) = 0 := by
  rw [SignedSeed.signs_sum]
  ring

/-- Under the 3-term `(9/8, 18, 72)` box-Frobenius remainder envelope from
`general_four_mode_box_remainder_le`, at the signed-seed parameters
`z2 = (27 / 256)^2`, `Rs = 1 / 32`, `h = π / 256`, `JFrob2 = 0`, any 4-mode
weight vector `w : Fin 4 → ℝ` with `∑ r : Fin 4, w r ^ 2 ≤ 9` satisfies
`(9/8) z2 + 18 * (64 * (∑ w_r^2) * (Rs^2/2)^2) + 72 * h^2 * 0 ≤ 7857 / 524288 ≤ (1 / 8)^2`. -/
theorem signedSeed_box_zero_jtheta_remainder_sq_le
    (w : Fin 4 → ℝ) (hwL2 : (∑ r : Fin 4, w r ^ 2) ≤ 9) :
    (9 / 8 : ℝ) * (27 / 256 : ℝ) ^ 2 +
      18 * (64 * (∑ r : Fin 4, w r ^ 2) * ((1 / 32 : ℝ) ^ 2 / 2) ^ 2) +
      72 * (Real.pi / 256) ^ 2 * 0 ≤ (1 / 8 : ℝ) ^ 2 := by
  have hZero : 72 * (Real.pi / 256) ^ 2 * 0 = (0 : ℝ) := by ring
  linarith [hwL2, hZero]

/-- Concrete instantiation of `general_four_mode_actual_source_box_cell_excluded`
at the signed seed center `(-1, SignedSeed.signs, SignedSeed.signs)` across all 48
rejected mixing bins (`SignedSeed.rejectMixing j = true`). -/
theorem signed_seed_actual_source_four_mode_box_cell_excluded
    (w : Fin 4 → ℝ)
    (hwL1 : (∑ r : Fin 4, |w r|) ≤ 6)
    (hwL2 : (∑ r : Fin 4, w r ^ 2) ≤ 9)
    (j : Fin 64) (hj : SignedSeed.rejectMixing j = true)
    (A0 B0 G0 : ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℂ)
    (s : Fin 9 → ℝ) (theta : Fin 4 → ℝ)
    (hFlat : ∀ r col, Complex.normSq (H r col) = 1)
    (hColumn : Hᴴ * H = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hRow : H * Hᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ))
    (hSeed : (∑ k : Fin 9, s k ^ 2) ≤ (1 / 32 : ℝ) ^ 2)
    (hTheta : ∀ k : Fin 4, |theta k| ≤ Real.pi / 256)
    (hE : completionBlockE H = seedBlockE
      ((-1 : ℂ) * Complex.exp (Complex.I * (s 0 : ℂ))))
    (hB : completionBlockB H = seedBlockB (fun l : Fin 4 => SignedSeed.signs l *
      Complex.exp (Complex.I * (s (Fin.castAdd 4 l).succ : ℂ))))
    (hC : completionBlockC H = seedBlockC (fun l : Fin 4 => SignedSeed.signs l *
      Complex.exp (Complex.I * (s (Fin.natAdd 4 l).succ : ℂ)))) :
    ¬ ((∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i)) ≤
        (27 / 256 : ℝ) ^ 2) := by
  have hh0 : (0 : ℝ) ≤ Real.pi / 256 :=
    div_nonneg Real.pi_pos.le (by norm_num)
  have hJFrob :
      (∑ _i : Fin 16, ∑ _k : Fin 4, Complex.normSq (0 : ℂ)) ≤ 0 := by
    simp only [Complex.normSq_zero, Finset.sum_const_zero, le_refl]
  have hErSq := signedSeed_box_zero_jtheta_remainder_sq_le w hwL2
  have hLin0 := stageALinearSupport_zero_jseed_zero_jtheta
    (-1) SignedSeed.signs SignedSeed.signs
    (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    (signedSeedBinFlatWeights j) (1 / 32) (Real.pi / 256)
  have hLinBase0 :
      stageALinearSupport
        (signedSeedStageAJacobian A0 (SignedSeed.mixAngle j) B0 G0)
        (fun _ => 0) (signedSeedBinFlatWeights j) (1 / 32) 0 = 0 := by
    dsimp only [stageALinearSupport]
    simp only [signedSeedStageAJacobian_bin_vecMul_seed, zero_sq,
      Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
  have hReSum :
      |∑ i : Fin 16,
        signedSeedBinFlatWeights j i *
          (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i).re| = 1 := by
    rw [signedSeedBinFlatWeights_sum_re_one, abs_one]
  have hSeedTerm :
      ((1 / 32 : ℝ) ^ 2 / 2) *
        |∑ i : Fin 16,
          signedSeedBinFlatWeights j i *
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i).re| *
        (∑ r : Fin 4, |w r|) ≤ 3 / 1024 := by
    rw [hReSum]
    linarith [hwL1]
  have hBase := signedSeedStageAJacobian_rejected_margin_positive
    j hj A0 B0 G0 (1 / 32) 0 (1 / 8) ((27 / 256 : ℝ) ^ 2)
    (le_refl 0) hh0 (by norm_num) (le_refl _) (by norm_num)
  have hMargin :
      stageALinearSupport
          (stageAJacobian (-1) SignedSeed.signs SignedSeed.signs
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            (fun _ _ => 0) (fun _ _ => 0))
          (fun _ => 0) (signedSeedBinFlatWeights j) (1 / 32) (Real.pi / 256) +
        (((1 / 32 : ℝ) ^ 2 / 2) *
            |∑ i : Fin 16,
              signedSeedBinFlatWeights j i *
                (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0 i).re| *
            (∑ r : Fin 4, |w r|) +
          stageARemainderSupport
            (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
            (fun _ => 0) (signedSeedBinFlatWeights j) (1 / 32) (1 / 8)) +
        1 * (27 / 256 : ℝ) ^ 2 / 2 <
        stageAConstantDefect (-1) SignedSeed.signs SignedSeed.signs
          (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
          (fun _ => 0) (signedSeedBinFlatWeights j) := by
    linarith [hLin0, hLinBase0, hSeedTerm, hBase]
  exact general_four_mode_actual_source_box_cell_excluded
    H (-1) SignedSeed.signs SignedSeed.signs
    signedSeed_center_sum_x signedSeed_center_sum_y
    w (signedSeedComparisonFlat A0 (SignedSeed.mixAngle j) B0 G0)
    (fun _ _ => 0) (signedSeedBinFlatWeights j) s theta
    (1 / 32) (Real.pi / 256) (1 / 8) 1 ((27 / 256 : ℝ) ^ 2) 0
    hFlat hColumn hRow
    signedSeed_center_normSq_a0 signedSeed_center_normSq_b0 signedSeed_center_normSq_c0
    (by norm_num) hSeed hh0 hTheta hE hB hC hJFrob (by norm_num) hErSq
    (by norm_num) (signedSeedBinFlatWeights_neg_le_one j) hMargin

/-- End-to-end surviving-cell consumer routed directly through the general-center
box-Frobenius actual-source exclusion theorem `general_four_mode_actual_source_box_cell_excluded`
(via `signed_seed_actual_source_four_mode_box_cell_excluded`). -/
theorem actual_source_surviving_cells_via_general_box_stage_a_jacobian
    (w : Fin 4 → ℝ)
    (hwL1 : (∑ r : Fin 4, |w r|) ≤ 6)
    (hwL2 : (∑ r : Fin 4, w r ^ 2) ≤ 9)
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 := by
  let Astar := min (2 : ℝ) (‖seedBlockE (-1)‖ + 1 / 32)
  have hA0 : 0 ≤ Astar := le_min (by norm_num) (by positivity)
  have hA2 : Astar ≤ 2 := min_le_left _ _
  have hb := SignedSeed.budget_small (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hb27 := signedSeed_budget_le_27_div_256
    (1 / 32) Astar (by norm_num) le_rfl hA0 hA2
  have hgen := completion_phase_cell_z_bound H (-1)
    SignedSeed.signs SignedSeed.signs s (1 / 32) 2 2
    SignedSeed.K SignedSeed.K SignedSeed.G SignedSeed.G 256
    (by norm_num) SignedSeed.signs_unit SignedSeed.signs_unit
    (by norm_num) hEnergy
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    hColumn hRow SignedSeed.K_gram SignedSeed.K_gram
    SignedSeed.B_kernel SignedSeed.B_inverse SignedSeed.range_projection
    (by rw [SignedSeed.C_star]; exact SignedSeed.range_projection)
    (by rw [SignedSeed.G_norm]) (by rw [SignedSeed.G_norm])
  have hq : (1 / 32 : ℝ) ^ 2 * (1 + (Astar ^ 2 + 6) / (2 : ℝ) ^ 2) < 6 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hb.1
  obtain ⟨V, hV, hp, ja, jt, jb, jc, hv, hz⟩ := hgen hE hB hC hq
  let a := 2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256)
  let b := 2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256)
  let c := 2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256)
  let U := unitaryRadianMatrix a (SignedSeed.mixAngle jt) b c
  have heq : SignedSeed.mixAngle jt = 2 * Real.pi * (((jt.val : ℝ) + 1 / 2) / 256) := by
    dsimp [SignedSeed.mixAngle]; ring
  have hz' : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤
        SignedSeed.budget (1 / 32) Astar := by
    simpa only [U, a, b, c, heq, SignedSeed.comparison, SignedSeed.budget, Astar,
      min_self, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc] using hz
  have hd := hz'.trans_lt hb.2
  have hd27 : QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (completionBlockD H - SignedSeed.comparison U) ≤ 27 / 256 :=
    hz'.trans hb27
  have hTheta : ∀ k : Fin 4, |(0 : ℝ)| ≤ Real.pi / 256 := by
    intro _
    rw [abs_zero]
    exact div_nonneg Real.pi_pos.le (by norm_num)
  have hUSq :
      (∑ i : Fin 16,
        Complex.normSq
          (flattenMatrix4 (completionBlockD H) i -
            signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i)) ≤
        (27 / 256 : ℝ) ^ 2 := by
    have hSub (i : Fin 16) :
        flattenMatrix4 (completionBlockD H) i -
          signedSeedComparisonFlat a (SignedSeed.mixAngle jt) b c i =
        flattenMatrix4 (completionBlockD H - SignedSeed.comparison U) i :=
      flattenMatrix4_sub (completionBlockD H) (SignedSeed.comparison U) i
    simp_rw [hSub, sum_normSq_flattenMatrix4]
    exact (sq_le_sq₀ (QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius_nonneg _)
      (by norm_num)).mpr hd27
  have hn : SignedSeed.rejectMixing jt = false := by
    cases he : SignedSeed.rejectMixing jt with
    | false => rfl
    | true =>
      exfalso
      exact signed_seed_actual_source_four_mode_box_cell_excluded
        w hwL1 hwL2 jt he a b c H s (fun _ => 0)
        hFlat hColumn hRow hEnergy hTheta hE hB hC hUSq
  have hi : ¬ (jt.val ≤ 23 ∨ 40 ≤ jt.val) := of_decide_eq_false hn
  refine ⟨ja, jt, jb, jc, by omega, by omega, ?_⟩
  exact hd

/-- Concrete full 4-mode (`w = ![3/2, 3/2, 3/2, 3/2]`) specialization of
`actual_source_surviving_cells_via_general_box_stage_a_jacobian`. -/
theorem actual_source_surviving_cells_via_general_box_full_four_mode_stage_a_jacobian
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
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2 * Real.pi * (((ja.val : ℝ) + 1 / 2) / 256))
        (SignedSeed.mixAngle jt)
        (2 * Real.pi * (((jb.val : ℝ) + 1 / 2) / 256))
        (2 * Real.pi * (((jc.val : ℝ) + 1 / 2) / 256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD H - SignedSeed.comparison U) < 1 / 8 :=
  actual_source_surviving_cells_via_general_box_stage_a_jacobian
    signedSeedFullFourModeRowWeights
    (by rw [signedSeedFullFourModeRowWeights_l1_eq])
    (by rw [signedSeedFullFourModeRowWeights_l2_eq])
    H s hFlat hColumn hRow hEnergy hE hB hC

end QuantumAlgorithm.OpenQuestions.MUB6
