module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.QsvtCore.QsVtMain.LengthQSVT
public import Qatlib.Concepts.MpsAdaptation.MpsTransfer.PositiveComplementSqrtDefs

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-!
Explicit central-binomial square-root polynomials and an actual even CPP consumer.
Generic candidate retained by OQ for Dev review; not an installed OQ public API.
Real phase existence and counted CPP semantics do not certify finite phase
production, oracle-independent frame synthesis, or elementary-gate costs.
-/
set_option autoImplicit false
namespace Qatlib.ComplementSquareRootCandidate
open Polynomial Finset
open scoped BigOperators
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Matrix
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder ComplexOrder

noncomputable def mass (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n
noncomputable def coeff (n : ℕ) : ℝ := mass n - mass (n + 1)
noncomputable def sqrtPoly (J : ℕ) : Polynomial ℝ :=
  1 - ∑ n ∈ Finset.range J, Polynomial.C (coeff n) * Polynomial.X ^ (2 * (n + 1))

theorem mass_zero : mass 0 = 1 := by norm_num [mass]
theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity
theorem mass_succ (n : ℕ) :
    mass (n + 1) = mass n * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
  have hr : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have he : (Nat.centralBinom (n + 1) : ℝ) / 4 =
      (Nat.centralBinom n : ℝ) * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
    field_simp
    nlinarith
  calc
    mass (n + 1) = ((Nat.centralBinom (n + 1) : ℝ) / 4) / (4 : ℝ) ^ n := by
      simp only [mass, pow_succ]
      ring
    _ = _ := by rw [he]; unfold mass; ring

theorem coeff_eq (n : ℕ) : coeff n = mass n / (2 * (n : ℝ) + 2) := by
  rw [coeff, mass_succ]
  have hn : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  rw [coeff_eq]
  exact div_nonneg (mass_nonneg n) (by positivity)

/-- Shifted index n is the draft's c_(n+1), with its literal central-binomial
formula and no truncated natural subtraction in the denominator. -/
theorem coeff_closed_form (n : ℕ) :
    coeff n = (Nat.centralBinom (n + 1) : ℝ) /
      ((4 : ℝ) ^ (n + 1) * (2 * (n : ℝ) + 1)) := by
  have h1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  calc
    coeff n = mass (n + 1) / (2 * (n : ℝ) + 1) := by
      rw [coeff_eq, mass_succ]
      field_simp
    _ = _ := by unfold mass; rw [div_div]

theorem coeff_sum (J : ℕ) : ∑ n ∈ Finset.range J, coeff n = 1 - mass J := by
  simpa only [coeff, mass_zero] using (Finset.sum_range_sub' mass J)

theorem coeff_sum_le_one (J : ℕ) : (∑ n ∈ Finset.range J, coeff n) ≤ 1 := by
  rw [coeff_sum]
  linarith [mass_nonneg J]

theorem sqrtPoly_eval (J : ℕ) (x : ℝ) :
    (sqrtPoly J).eval x = 1 - ∑ n ∈ Finset.range J, coeff n * x ^ (2 * (n + 1)) := by
  simp [sqrtPoly, Polynomial.eval_finsetSum]

theorem sqrtPoly_global (J : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (sqrtPoly J).eval x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hp (n : ℕ) : 0 ≤ x ^ (2 * (n + 1)) ∧ x ^ (2 * (n + 1)) ≤ 1 := by
    rw [pow_mul]
    exact ⟨pow_nonneg (sq_nonneg x) _, pow_le_one₀ (sq_nonneg x) hx2⟩
  have hs0 : 0 ≤ ∑ n ∈ Finset.range J, coeff n * x ^ (2 * (n + 1)) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (coeff_nonneg n) (hp n).1)
  have hs1 : (∑ n ∈ Finset.range J, coeff n * x ^ (2 * (n + 1))) ≤ 1 := by
    apply le_trans _ (coeff_sum_le_one J)
    exact Finset.sum_le_sum (fun n _ =>
      (mul_le_mul_of_nonneg_left (hp n).2 (coeff_nonneg n)).trans_eq (mul_one _))
  rw [sqrtPoly_eval]
  exact ⟨by linarith, by linarith⟩

theorem sqrtPoly_even (J : ℕ) (x : ℝ) : (sqrtPoly J).eval (-x) = (sqrtPoly J).eval x := by
  simp only [sqrtPoly_eval, pow_mul, neg_sq]

theorem coeff_zero : coeff 0 = 1 / 2 := by
  norm_num [coeff, mass, Nat.centralBinom]

theorem coeff_succ (n : ℕ) :
    coeff (n + 1) = coeff n * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 4) := by
  simp only [coeff_eq, mass_succ, Nat.cast_add, Nat.cast_one]
  have h2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  have h4 : 2 * (n : ℝ) + 4 ≠ 0 := by positivity
  have h4' : 2 * ((n : ℝ) + 1) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem choose_step (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose a (n + 1) = Ring.choose a n * (a - n) := by
  have h := Ring.choose_smul_choose a (n := n + 1) (k := n) (Nat.le_succ n)
  simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

theorem coeff_choose (n : ℕ) :
    coeff n = (-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) (n + 1) := by
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih =>
    have h := choose_step (1 / 2 : ℝ) (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [coeff_succ, ih, pow_succ]
    have h4 : 2 * (n : ℝ) + 4 ≠ 0 := by positivity
    apply (div_eq_iff h4).mpr
    linear_combination 2 * (-1 : ℝ) ^ n * h

theorem binomial_sqrt_sum (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => Ring.choose (1 / 2 : ℝ) n * (-u) ^ n) (Real.sqrt (1 - u)) := by
  have hball : (-u) ∈ Metric.eball (0 : ℝ) (1 : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hu]
    exact ENNReal.ofReal_lt_one.mpr hu1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hball
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    Real.sqrt_eq_rpow, sub_eq_add_neg, mul_comm] using h

theorem sqrtPoly_partial_sum (J : ℕ) (x : ℝ) :
    (sqrtPoly J).eval x =
      ∑ n ∈ Finset.range (J + 1), Ring.choose (1 / 2 : ℝ) n * (-(x ^ 2)) ^ n := by
  rw [Finset.sum_range_succ']
  simp only [Ring.choose_zero_right, pow_zero, mul_one]
  rw [sqrtPoly_eval]
  have hterm (n : ℕ) : Ring.choose (1 / 2 : ℝ) (n + 1) * (-(x ^ 2)) ^ (n + 1) =
      -(coeff n * x ^ (2 * (n + 1))) := by
    rw [coeff_choose, neg_pow, pow_succ (-1 : ℝ), pow_mul]
    ring
  simp only [hterm, Finset.sum_neg_distrib]
  ring

theorem sqrtPoly_tendsto (x : ℝ) (hx : |x| < 1) :
    Filter.Tendsto (fun J : ℕ => (sqrtPoly J).eval x) Filter.atTop
      (nhds (Real.sqrt (1 - x ^ 2))) := by
  have hx2 : x ^ 2 < 1 := by
    have ha := abs_lt.mp hx
    nlinarith [ha.1, ha.2]
  have h := (binomial_sqrt_sum (x ^ 2) (sq_nonneg x) hx2).tendsto_sum_nat
  simpa only [Function.comp_def, ← sqrtPoly_partial_sum] using
    h.comp (Filter.tendsto_add_atTop_nat 1)

theorem coeff_tail_sum_le_one (J N : ℕ) :
    (∑ n ∈ Finset.range N, coeff (J + n)) ≤ 1 := by
  have h := coeff_sum_le_one (J + N)
  rw [Finset.sum_range_add] at h
  have hp : 0 ≤ ∑ n ∈ Finset.range J, coeff n :=
    Finset.sum_nonneg (fun n _ => coeff_nonneg n)
  linarith

theorem sqrtPoly_finite_tail (J N : ℕ) (x r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : x ^ 2 ≤ r) :
    (sqrtPoly J).eval x - (sqrtPoly (J + N)).eval x ∈ Set.Icc 0 (r ^ (J + 1)) := by
  have hid : (sqrtPoly J).eval x - (sqrtPoly (J + N)).eval x =
      ∑ n ∈ Finset.range N, coeff (J + n) * x ^ (2 * (J + n + 1)) := by
    rw [sqrtPoly_eval, sqrtPoly_eval, Finset.sum_range_add]
    ring
  have hp (n : ℕ) :
      0 ≤ x ^ (2 * (J + n + 1)) ∧ x ^ (2 * (J + n + 1)) ≤ r ^ (J + 1) := by
    rw [pow_mul]
    refine ⟨pow_nonneg (sq_nonneg x) _, ?_⟩
    exact (pow_le_pow_left₀ (sq_nonneg x) hx _).trans
      (pow_le_pow_of_le_one hr hr1 (by omega))
  rw [hid]
  constructor
  · exact Finset.sum_nonneg (fun n _ => mul_nonneg (coeff_nonneg _) (hp n).1)
  · calc
      _ ≤ ∑ n ∈ Finset.range N, coeff (J + n) * r ^ (J + 1) :=
        Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hp n).2 (coeff_nonneg _))
      _ = (∑ n ∈ Finset.range N, coeff (J + n)) * r ^ (J + 1) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * r ^ (J + 1) :=
        mul_le_mul_of_nonneg_right (coeff_tail_sum_le_one J N) (pow_nonneg hr _)
      _ = _ := one_mul _

theorem sqrtPoly_error (J : ℕ) (x r : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hx : x ^ 2 ≤ r) :
    |(sqrtPoly J).eval x - Real.sqrt (1 - x ^ 2)| ≤ r ^ (J + 1) := by
  have hx1 : |x| < 1 := by
    have ha := sq_abs x
    nlinarith [abs_nonneg x]
  have ht : Filter.Tendsto (fun N : ℕ => (sqrtPoly (J + N)).eval x) Filter.atTop
      (nhds (Real.sqrt (1 - x ^ 2))) := by
    simpa only [Function.comp_apply, Nat.add_comm] using! (sqrtPoly_tendsto x hx1).comp
      (Filter.tendsto_add_atTop_nat J)
  have he : Filter.Tendsto
      (fun N : ℕ => (sqrtPoly J).eval x - (sqrtPoly (J + N)).eval x) Filter.atTop
      (nhds ((sqrtPoly J).eval x - Real.sqrt (1 - x ^ 2))) := tendsto_const_nhds.sub ht
  have hclosed : (sqrtPoly J).eval x - Real.sqrt (1 - x ^ 2) ∈
      Set.Icc 0 (r ^ (J + 1)) :=
    isClosed_Icc.mem_of_tendsto he (Filter.Eventually.of_forall
      (fun N => sqrtPoly_finite_tail J N x r hr hr1.le hx))
  simpa only [abs_of_nonneg hclosed.1] using hclosed.2

theorem sqrtPoly_port_window (J : ℕ) (x : ℝ) (hx : |x| ≤ 5 / 8) :
    |(sqrtPoly J).eval x - Real.sqrt (1 - x ^ 2)| ≤ (25 / 64 : ℝ) ^ (J + 1) := by
  apply sqrtPoly_error J x (25 / 64) (by norm_num) (by norm_num)
  have ha := abs_le.mp hx
  nlinarith [ha.1, ha.2]

theorem sqrtPoly_degree (J : ℕ) : (sqrtPoly J).natDegree ≤ 2 * J := by
  unfold sqrtPoly
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    have hnJ : n < J := Finset.mem_range.mp hn
    calc
      _ ≤ (Polynomial.C (coeff n)).natDegree +
          ((Polynomial.X : Polynomial ℝ) ^ (2 * (n + 1))).natDegree :=
        Polynomial.natDegree_mul_le
      _ = 2 * (n + 1) := by simp
      _ ≤ 2 * J := by omega

theorem sqrtPoly_parity (J : ℕ) : HasRealParity (2 * J) (sqrtPoly J) := by
  unfold HasRealParity
  have he : (-1 : ℝ) ^ (2 * J) = 1 := by rw [pow_mul]; norm_num
  rw [he, Polynomial.C_1, one_mul]
  apply Polynomial.funext
  intro x
  simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] using sqrtPoly_even J x

/-- An actual even CPP word is produced from the explicit polynomial and its
proved bounds. The real phases exist; no efficient finite phase producer is
claimed. All kernel modes are retained by the right singular transform. -/
theorem actual_even_sqrt_of_response
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (henc : ProjectedUnitaryEncoding A U F F) (hA : ‖A‖ ≤ 5 / 8)
    (J : ℕ) (Φ : List ℝ) (hlen : Φ.length = 2 * J)
    (hre : ∀ x : ℝ, ((sourcePhaseResponse Φ).eval (x : ℂ)).re = (sqrtPoly J).eval x) :
    BlockEncoding
        (rightSingularTransform A (fun x : ℝ => (Real.sqrt (1 - x ^ 2) : ℂ)))
        (sourceRealWord U (rangeProjector F) (rangeProjector F) Φ)
        (sourceAverageClean F) (sourceAverageClean F) 1 ((25 / 64 : ℝ) ^ (J + 1)) ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) = (2 * J, 2 * J, 2 * J, 2 * J) := by
  obtain ⟨_, heven, hcount⟩ := source_cpp_real_singular_transform_of_response
    H I I A U F F (sqrtPoly J) Φ henc hre
  have herr : ‖rightSingularTransform A (fun x : ℝ => (((sqrtPoly J).eval x : ℝ) : ℂ)) -
      rightSingularTransform A (fun x : ℝ => (Real.sqrt (1 - x ^ 2) : ℂ))‖ ≤
      (25 / 64 : ℝ) ^ (J + 1) := by
    apply rightSingularTransform_error_le A _ _ (by positivity)
    intro i
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply sqrtPoly_port_window
    rw [abs_of_nonneg (matrixSingularValues_nonneg A i)]
    exact (matrixSingularValues_le_spectralNorm A i).trans hA
  have hb := (Qatlib.Concepts.BlockEncoding.ProjectedUnitaryEncoding.toBlockEncoding
    (heven (by rw [hlen]; omega))).perturb (by positivity)
    (show ‖rightSingularTransform A (fun x : ℝ => (Real.sqrt (1 - x ^ 2) : ℂ)) -
      rightSingularTransform A (fun x : ℝ => (((sqrtPoly J).eval x : ℝ) : ℂ))‖ ≤
      (25 / 64 : ℝ) ^ (J + 1) by rwa [norm_sub_rev])
  refine ⟨by simpa only [zero_add] using hb, ?_⟩
  have hdiv : 2 * J / 2 = J := by omega
  have hdiv' : (2 * J + 1) / 2 = J := by omega
  simpa only [hlen, hdiv, hdiv'] using hcount

/-- The full right-singular formula is the actual positive Gram complement
square root, including every kernel vector. No singular basis access is given. -/
theorem singular_sqrt_complement
    (O I : Type) [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (hA : ‖A‖ ≤ 1) :
    rightSingularTransform A (fun x : ℝ => (Real.sqrt (1 - x ^ 2) : ℂ)) =
      positiveComplementSqrt (Aᴴ * A) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  let b := rightSingularBasis A
  let f : Fin (Fintype.card I) → ℂ :=
    fun i => (Real.sqrt (1 - matrixSingularValues A i ^ 2) : ℂ)
  let Q := spectralDiagonal b f
  have hp : (Matrix.diagonal f).PosSemidef := Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (Real.sqrt (1 - matrixSingularValues A i ^ (2 : ℕ)) : ℂ)
    simpa only [Complex.zero_le_real] using
      Real.sqrt_nonneg (1 - matrixSingularValues A i ^ (2 : ℕ)))
  have hQpos : Q.PosSemidef := hp.mul_mul_conjTranspose_same (basisColumns b)
  have hgram : Aᴴ * A = spectralDiagonal b
      (fun i => (matrixSingularValues A i : ℂ) ^ 2) :=
    eq_spectralDiagonal_of_action b (Aᴴ * A) _ (gram_apply_rightSingularBasis A)
  have hone : (1 : Matrix I I ℂ) = spectralDiagonal b (fun _ => (1 : ℂ)) := by
    rw [spectralDiagonal_const, one_smul]
  have hmul : Q * Q = spectralDiagonal b (fun i => f i * f i) := by
    dsimp [Q, spectralDiagonal]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (basisColumns b)ᴴ (basisColumns b),
      basisColumns_adjoint_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal f) (Matrix.diagonal f), Matrix.diagonal_mul_diagonal]
  have hQsq : Q * Q = 1 - Aᴴ * A := by
    rw [hmul, hone, hgram, spectralDiagonal_sub]
    congr 1
    funext i
    have hs0 := matrixSingularValues_nonneg A i
    have hs1 := (matrixSingularValues_le_spectralNorm A i).trans hA
    have hs : 0 ≤ 1 - matrixSingularValues A i ^ 2 := by nlinarith
    dsimp [f]
    exact_mod_cast Real.mul_self_sqrt hs
  have hh := (CFC.sqrt_unique hQsq hQpos.nonneg).symm
  simpa only [positiveComplementSqrt, Q, f, b, rightSingularTransform] using hh

/-- The even compiler's actual direction swap preserves all four paid counts. -/
theorem cpp_data_swap_counts {L : Type} (cs : List (CPPStep L)) :
    cppCounts (cs.map cppSwapData) = cppCounts cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [cppCounts, cppSwapData, ih]

/-- One phase sequence is chosen from J before the matrix, frame, unitary or
workspace dimensions are supplied. This is real-phase existence, not an
efficient finite-precision phase producer. -/
theorem uniform_complement_sqrt_consumer (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      cppCounts ((cppCompile (sourceRealFamily Φ)).map cppSwapData) =
        (2 * J, 2 * J, 2 * J, 2 * J) ∧
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ),
        ProjectedUnitaryEncoding A U F F → ‖A‖ ≤ 5 / 8 →
        BlockEncoding (positiveComplementSqrt (Aᴴ * A))
          (sourceRealWord U (rangeProjector F) (rangeProjector F) Φ)
          (sourceAverageClean F) (sourceAverageClean F) 1 ((25 / 64 : ℝ) ^ (J + 1)) := by
  have hglobal : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(sqrtPoly J).eval x| ≤ 1 := by
    intro x hx
    have hh := sqrtPoly_global J x hx
    simpa only [abs_of_nonneg hh.1] using hh.2
  obtain ⟨Φ, hlen, hre⟩ := source_length_real_phase_existence (sqrtPoly J) (2 * J)
    (by omega) (Polynomial.degree_le_of_natDegree_le (sqrtPoly_degree J))
    (sqrtPoly_parity J) hglobal
  refine ⟨Φ, hlen, ?_, ?_⟩
  · rw [cpp_data_swap_counts, cppCompile_counts]
    have hdiv : 2 * J / 2 = J := by omega
    have hdiv' : (2 * J + 1) / 2 = J := by omega
    simp only [sourceRealFamily, List.length_map, hlen, hdiv, hdiv']
  · intro H I _ _ _ _ A U F henc hA
    have hb := (actual_even_sqrt_of_response H I A U F henc hA J Φ hlen hre).1
    have ha1 : ‖A‖ ≤ 1 := hA.trans (by norm_num)
    rwa [singular_sqrt_complement I I A ha1] at hb

/-- The same uniform phase witness can be consumed by a specific actual port. -/
theorem actual_complement_sqrt_consumer
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (henc : ProjectedUnitaryEncoding A U F F) (hA : ‖A‖ ≤ 5 / 8)
    (J : ℕ) (hJ : 0 < J) :
    ∃ Φ : List ℝ, Φ.length = 2 * J ∧
      BlockEncoding (positiveComplementSqrt (Aᴴ * A))
        (sourceRealWord U (rangeProjector F) (rangeProjector F) Φ)
        (sourceAverageClean F) (sourceAverageClean F) 1 ((25 / 64 : ℝ) ^ (J + 1)) ∧
      cppCounts ((cppCompile (sourceRealFamily Φ)).map cppSwapData) =
        (2 * J, 2 * J, 2 * J, 2 * J) := by
  obtain ⟨Φ, hlen, hc, hb⟩ := uniform_complement_sqrt_consumer J hJ
  exact ⟨Φ, hlen, hb H I A U F henc hA, hc⟩

end Qatlib.ComplementSquareRootCandidate
