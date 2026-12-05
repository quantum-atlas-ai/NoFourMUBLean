module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ComplementSquareRootPolynomial
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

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
Generic source-PR candidate. Matrix CFC is proof-only; unknown spectral data
are not supplied to the circuit. The rational coefficient/PREP word is actual,
but the scale-eight attenuation, where used, is still an exact known real macro.
Finite attenuation replacement and elementary-gate compilation remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MatrixSqrtPolynomialCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral ComplementSquareRootCandidate
open scoped BigOperators ComplexOrder
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem cfc_sqrt_complement (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1) :
    cfc (fun x : ℝ => Real.sqrt (1-x^2)) A = positiveComplementSqrt (A*A) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  let f := fun x : ℝ => Real.sqrt (1-x^2)
  have hf : Continuous f := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hpos : 0 ≤ cfc f A := cfc_nonneg (fun x _ => Real.sqrt_nonneg _)
  have hsquare : cfc f A * cfc f A = 1-A*A := by
    rw [← cfc_mul f f A hf.continuousOn hf.continuousOn]
    have he : cfc (fun x => f x * f x) A = cfc (fun x : ℝ => 1-x^2) A := by
      apply cfc_congr
      intro x hx
      have hx1 : |x| ≤ 1 := by
        simpa only [Real.norm_eq_abs] using
          (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hself).trans hAn
      have hn : 0 ≤ 1-x^2 := by rcases abs_le.mp hx1 with ⟨hl,hu⟩; nlinarith
      exact Real.mul_self_sqrt hn
    rw [he, cfc_sub (fun _ : ℝ => 1) (fun x : ℝ => x^2) A,
      cfc_const_one ℝ A, cfc_pow_id (R := ℝ) A 2 hself, pow_two]
  exact (CFC.sqrt_unique hsquare hpos).symm

theorem matrix_polynomial_error (J : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 5/8) :
    ‖Polynomial.aeval A (sqrtPoly J)-positiveComplementSqrt (A*A)‖ ≤
      (25/64 : ℝ)^(J+1) := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  rw [← cfc_polynomial (sqrtPoly J) A hself,
    ← cfc_sqrt_complement I A hA (hAn.trans (by norm_num)),
    ← cfc_sub (sqrtPoly J).eval (fun x : ℝ => Real.sqrt (1-x^2)) A]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hx1 : |x| ≤ 5/8 := by
    simpa only [Real.norm_eq_abs] using
      (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hself).trans hAn
  simpa only [Real.norm_eq_abs] using sqrtPoly_port_window J x hx1

noncomputable def matrixPoly (J : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : Matrix I I ℂ :=
  1 - ∑ n : Fin J, coeff n.val • A^(2*(n.val+1))

theorem matrixPoly_eq_aeval (J : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : matrixPoly J A = Polynomial.aeval A (sqrtPoly J) := by
  simp only [matrixPoly, sqrtPoly, map_sub, map_one, map_sum, map_mul,
    Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => coeff n • A^(2*(n+1))) J]

end Qatlib.MatrixSqrtPolynomialCandidate
