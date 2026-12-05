module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RelativePostselection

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

/-! OQ local candidate. An approximate encoded corner of an operator
with a true bounded left inverse retains a uniform amount of Euclidean
mass. The estimate applies to every unnormalized vector and requires
neither normality nor a free inverse implementation. -/
set_option autoImplicit false
namespace Qatlib.ApproximateInverseCornerMassCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem norm_lower (X Xinv C : Matrix I I ℂ) (hXi : Xinv*X=1)
    (hXn : ‖Xinv‖ ≤ 3) (α ε : ℝ) (hα : 0 < α) (hε : ε ≤ 1/12)
    (herr : ‖X-α • C‖ ≤ ε) (v : QState I) :
    ‖stateVector v‖ ≤ 4*α*‖stateVector (C *ᵥ v)‖ := by
  have hi : Xinv.toEuclideanLin (X.toEuclideanLin (stateVector v))=stateVector v := by
    change WithLp.toLp 2 (Xinv *ᵥ (X *ᵥ v))=stateVector v
    rw [Matrix.mulVec_mulVec,hXi,Matrix.one_mulVec]
  have hback : ‖stateVector v‖ ≤ 3*‖stateVector (X *ᵥ v)‖ := by
    have h : ‖Xinv.toEuclideanLin (X.toEuclideanLin (stateVector v))‖ ≤
        3*‖X.toEuclideanLin (stateVector v)‖ :=
      (Matrix.l2_opNorm_mulVec Xinv (X.toEuclideanLin (stateVector v))).trans
        (mul_le_mul_of_nonneg_right hXn (norm_nonneg _))
    rw [hi] at h
    exact h
  have he : ‖stateVector (X *ᵥ v)-α • stateVector (C *ᵥ v)‖ ≤ ε*‖stateVector v‖ := by
    have h : ‖(X-α • C).toEuclideanLin (stateVector v)‖ ≤ ε*‖stateVector v‖ :=
      (Matrix.l2_opNorm_mulVec (X-α • C) (stateVector v)).trans
        (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
    change ‖WithLp.toLp 2 ((X-α • C) *ᵥ v)‖ ≤ ε*‖stateVector v‖ at h
    simpa only [Matrix.sub_mulVec,Matrix.smul_mulVec,WithLp.toLp_sub,WithLp.toLp_smul,stateVector] using h
  have ht := (norm_sub_norm_le (stateVector (X *ᵥ v)) (α • stateVector (C *ᵥ v))).trans he
  rw [norm_smul,Real.norm_of_nonneg hα.le] at ht
  have hsmall := mul_le_mul_of_nonneg_right hε (norm_nonneg (stateVector v))
  nlinarith

theorem mass_upper (X Xinv C : Matrix I I ℂ) (hXi : Xinv*X=1)
    (hXn : ‖Xinv‖ ≤ 3) (α ε : ℝ) (hα : 0 < α) (hε : ε ≤ 1/12)
    (herr : ‖X-α • C‖ ≤ ε) (v : QState I) :
    MeasureProb v Finset.univ ≤ 16*α^2*MeasureProb (C *ᵥ v) Finset.univ := by
  have h := pow_le_pow_left₀ (norm_nonneg (stateVector v)) (norm_lower X Xinv C hXi hXn α ε hα hε herr v) 2
  simp only [mul_pow,stateVector_norm_sq] at h
  norm_num at h
  exact h

theorem mass_lower (X Xinv C : Matrix I I ℂ) (hXi : Xinv*X=1)
    (hXn : ‖Xinv‖ ≤ 3) (α ε : ℝ) (hα : 0 < α) (hε : ε ≤ 1/12)
    (herr : ‖X-α • C‖ ≤ ε) (v : QState I) :
    MeasureProb v Finset.univ/(16*α^2) ≤ MeasureProb (C *ᵥ v) Finset.univ := by
  apply (div_le_iff₀ (show 0 < 16*α^2 by positivity)).mpr
  simpa only [mul_comm] using mass_upper X Xinv C hXi hXn α ε hα hε herr v

#print axioms norm_lower
#print axioms mass_upper
#print axioms mass_lower
end Qatlib.ApproximateInverseCornerMassCandidate
