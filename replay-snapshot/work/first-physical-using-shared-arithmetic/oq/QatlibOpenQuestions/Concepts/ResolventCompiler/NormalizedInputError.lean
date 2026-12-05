module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RelativeApplicationError

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. Approximate preparation of a normalized input
changes the normalized image under an invertible operator by at most
twice its operator/inverse norm product times the input error. No small
error assumption is needed; density error then adds by the triangle law. -/
set_option autoImplicit false
namespace Qatlib.NormalizedInputErrorCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection RelativeApplicationErrorCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem direction (A Ainv : Matrix I I ℂ) (hAi : Ainv*A=1)
    (a r τ : ℝ) (hAn : ‖A‖ ≤ a) (hAin : ‖Ainv‖ ≤ r)
    (v w : EuclideanSpace ℂ I) (hv : ‖v‖=1) (hw : ‖w‖=1) (he : ‖v-w‖ ≤ τ) :
    ‖NormedSpace.normalize (A.toEuclideanLin v)-NormedSpace.normalize (A.toEuclideanLin w)‖ ≤ 2*(a*r*τ) := by
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  have ha : 0 ≤ a := (norm_nonneg A).trans hAn
  have ht : 0 ≤ τ := (norm_nonneg (v-w)).trans he
  have hback : Ainv.toEuclideanLin (A.toEuclideanLin w)=w := by
    change WithLp.toLp 2 (Ainv *ᵥ (A *ᵥ WithLp.ofLp w))=w
    rw [Matrix.mulVec_mulVec,hAi,Matrix.one_mulVec,WithLp.toLp_ofLp]
  have hfloor : 1 ≤ r*‖A.toEuclideanLin w‖ := by
    have h : ‖Ainv.toEuclideanLin (A.toEuclideanLin w)‖ ≤ r*‖A.toEuclideanLin w‖ := (Matrix.l2_opNorm_mulVec Ainv (A.toEuclideanLin w)).trans
      (mul_le_mul_of_nonneg_right hAin (norm_nonneg _))
    rw [hback,hw] at h
    exact h
  have hclose : ‖A.toEuclideanLin v-A.toEuclideanLin w‖ ≤ a*τ := by
    rw [← map_sub]
    exact (Matrix.l2_opNorm_mulVec A (v-w)).trans (mul_le_mul hAn he (norm_nonneg _) ha)
  have hrelative : ‖A.toEuclideanLin v-A.toEuclideanLin w‖ ≤ (a*r*τ)*‖A.toEuclideanLin w‖ := by
    have h := mul_le_mul_of_nonneg_left hfloor (mul_nonneg ha ht)
    nlinarith
  exact normalize_relative _ _ (apply_ne_zero A Ainv hAi w hw0) (apply_ne_zero A Ainv hAi v hv0) (a*r*τ) hrelative

theorem density_error (A Ainv : Matrix I I ℂ) (hAi : Ainv*A=1)
    (a r τ : ℝ) (hAn : ‖A‖ ≤ a) (hAin : ‖Ainv‖ ≤ r)
    (v w : EuclideanSpace ℂ I) (hv : ‖v‖=1) (hw : ‖w‖=1) (he : ‖v-w‖ ≤ τ) :
    Matrix.traceNorm (density (A.toEuclideanLin v)-density (A.toEuclideanLin w))/2 ≤ 2*(a*r*τ) := by
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw
  exact (density_distance _ _ (apply_ne_zero A Ainv hAi w hw0) (apply_ne_zero A Ainv hAi v hv0)).trans
    (direction A Ainv hAi a r τ hAn hAin v w hv hw he)

theorem transport (A Ainv : Matrix I I ℂ) (hAi : Ainv*A=1)
    (a r τ : ℝ) (hAn : ‖A‖ ≤ a) (hAin : ‖Ainv‖ ≤ r)
    (v w : EuclideanSpace ℂ I) (hv : ‖v‖=1) (hw : ‖w‖=1) (he : ‖v-w‖ ≤ τ)
    (σ : Matrix I I ℂ) (η : ℝ) (hσ : Matrix.traceNorm (σ-density (A.toEuclideanLin v))/2 ≤ η) :
    Matrix.traceNorm (σ-density (A.toEuclideanLin w))/2 ≤ η+2*(a*r*τ) := by
  have hi := density_error A Ainv hAi a r τ hAn hAin v w hv hw he
  have h := Matrix.traceNorm_add_le (σ-density (A.toEuclideanLin v))
    (density (A.toEuclideanLin v)-density (A.toEuclideanLin w))
  rw [sub_add_sub_cancel] at h
  linarith

#print axioms direction
#print axioms density_error
#print axioms transport
end Qatlib.NormalizedInputErrorCandidate
