import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedJacobianSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SharedSeedPhaseEquations
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedFlatDirection
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedRemainderSupport
import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedCellCover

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
   `stageAJacobian_vecMul_theta` and the seed-flat column cancellation identity
   `stageAJacobian_seed_row_cancellation`.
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
   including the concrete cell `j = 0`) with exact rational margin `37 / 768 > 0`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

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
      QuantumAlgorithm.spectralFrobenius A ^ 2 := by
  rw [sum_flattenMatrix4 A Complex.normSq, ← QuantumAlgorithm.spectralFrobenius_sq]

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
      QuantumAlgorithm.spectralFrobenius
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
    exact (sq_le_sq₀ (QuantumAlgorithm.spectralFrobenius_nonneg _)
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
      QuantumAlgorithm.spectralFrobenius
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
    exact (sq_le_sq₀ (QuantumAlgorithm.spectralFrobenius_nonneg _)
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
      QuantumAlgorithm.spectralFrobenius
        (Dactual - SignedSeed.comparison
          (unitaryRadianMatrix A0 (SignedSeed.mixAngle j) B0 G0)) ≤ 1 / 8) :
    ¬ (∀ r col : Fin 4, Complex.normSq (Dactual r col) = 1) := by
  rcases of_decide_eq_true hj with hl | hr
  · exact signed_seed_cell_stage_a_excluded j hl
      A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ
  · exact signed_seed_large_cell_stage_a_excluded j hr
      A0 B0 G0 Dactual s theta hSeed hTheta hExactX hExactY hRem hZ

end QuantumAlgorithm.OpenQuestions.MUB6
