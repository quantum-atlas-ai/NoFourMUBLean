module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteScaleEight
public import QatlibOpenQuestions.Concepts.ResolventCompiler.HermitianPolynomialSqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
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
Generic candidate retained in this OQ source PR. Continuous functional calculus
is proof-only; no spectral data are circuit inputs. These results do not yet
connect the finite inverse-series truncation, merged coefficient table or the
original CARE chain. Known macros retain their public-implementation costs.
-/
set_option autoImplicit false
namespace Qatlib.CubicHermitianResponseCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FiniteScaleEightCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def matrixIter (A : Matrix I I ℂ) : ℕ → Matrix I I ℂ
  | 0 => A
  | n+1 => (3 : ℝ) • matrixIter A n - (4 : ℝ) • (matrixIter A n)^3

def scalarIter : ℕ → ℝ → ℝ
  | 0,x => x
  | n+1,x => 3*scalarIter n x-4*(scalarIter n x)^3

theorem matrixIter_hermitian (A : Matrix I I ℂ) (hA : A.IsHermitian) (n : ℕ) :
    (matrixIter A n).IsHermitian := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    exact (ih.smul (show IsSelfAdjoint (3 : ℝ) from by simp)).sub
      ((ih.pow 3).smul (show IsSelfAdjoint (4 : ℝ) from by simp))

omit [Fintype I] [DecidableEq I] in
private theorem real_smul_matrix (r : ℝ) (A : Matrix I I ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]

/-- Exact compression of the recursively substituted actual cubic word. -/
theorem levels_compression (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (R : Matrix H I ℂ) (hR : IsIsometry R) (cs : List (AdjointStep H))
    (hcs : WellFormedAdjointCircuit cs) (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (hc : compress R (evaluate O cs) R = A) (n : ℕ) :
    compress R (evaluate O (scaleEightLevels R n cs)) R = matrixIter A n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have hw := levels_properties R hR cs hcs n
    have he := substitute_adjoint_evaluate_cost O (scaleEightLevels R n cs) (coherentOAAWord R)
    have ho := coherent_oaa_word_correct (evaluate O (scaleEightLevels R n cs)) R hR
      (hw.1.evaluate_unitary hO)
    rw [scaleEightLevels,he.1]
    change compress R (coherentOAAOperator (evaluate O (scaleEightLevels R n cs)) R) R = _
    rw [ho.2.2.2.2,ih,(matrixIter_hermitian A hA n).eq]
    simp only [matrixIter,real_smul_matrix]
    congr 1
    congr 1
    noncomm_ring

theorem scalarIter_continuous (n : ℕ) : Continuous (scalarIter n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_const.mul ih).sub (continuous_const.mul (ih.pow 3))

theorem scalarIter_sin (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    scalarIter n x = Real.sin ((3 : ℝ)^n*Real.arcsin x) := by
  induction n with
  | zero => simpa [scalarIter] using (Real.sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2).symm
  | succ n ih =>
    rw [scalarIter,ih,pow_succ (3 : ℝ) n]
    rw [show (3 : ℝ)^n*3*Real.arcsin x=3*((3 : ℝ)^n*Real.arcsin x) by ring,
      Real.sin_three_mul]

theorem cfc_scalarIter (A : Matrix I I ℂ) (hA : A.IsHermitian) (n : ℕ) :
    cfc (scalarIter n) A = matrixIter A n := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  induction n with
  | zero => exact cfc_id' ℝ A hself
  | succ n ih =>
    change cfc (fun x : ℝ => 3*scalarIter n x-4*(scalarIter n x)^3) A = _
    rw [cfc_sub (fun x : ℝ => 3*scalarIter n x) (fun x : ℝ => 4*(scalarIter n x)^3) A
      ((scalarIter_continuous n).const_mul 3).continuousOn
      (((scalarIter_continuous n).pow 3).const_mul 4).continuousOn,
      cfc_const_mul 3 (scalarIter n) A (scalarIter_continuous n).continuousOn,
      cfc_const_mul 4 (fun x => (scalarIter n x)^3) A
        ((scalarIter_continuous n).pow 3).continuousOn,
      cfc_pow (scalarIter n) 3 A (scalarIter_continuous n).continuousOn hself,ih]
    rfl

theorem matrixIter_sin (A : Matrix I I ℂ) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1) (n : ℕ) :
    matrixIter A n = cfc (fun x : ℝ => Real.sin ((3 : ℝ)^n*Real.arcsin x)) A := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hself : IsSelfAdjoint A := hA
  rw [← cfc_scalarIter A hA n]
  apply cfc_congr
  intro x hx
  apply scalarIter_sin
  simpa only [Real.norm_eq_abs] using
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le A hx hself).trans hAn

#print axioms levels_compression
#print axioms matrixIter_sin
end Qatlib.CubicHermitianResponseCandidate
