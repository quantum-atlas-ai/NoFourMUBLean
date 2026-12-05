module

public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticLCHSConsumers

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

/-! OQ local candidate. A relative operator error controls the normalized
outputs on the same nonzero input. Vector norms are Euclidean throughout;
the density bound is half the trace norm, with no dimension multiplier. -/
set_option autoImplicit false
namespace Qatlib.RelativeApplicationErrorCandidate
open scoped Matrix Matrix.Norms.L2Operator

section Normalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalize_relative (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (δ : ℝ)
    (he : ‖y-x‖ ≤ δ*‖x‖) :
    ‖NormedSpace.normalize y-NormedSpace.normalize x‖ ≤ 2*δ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hd : δ < 1
  · have hg : δ*‖x‖ < ‖x‖ := by nlinarith
    have h := (Qatlib.Concepts.BlockEncoding.Postselection.normalize_error_of_gap he hg).2
    apply h.trans_eq
    field_simp
  · have h : ‖NormedSpace.normalize y-NormedSpace.normalize x‖ ≤ 2 := by
      simpa only [NormedSpace.norm_normalize hy,NormedSpace.norm_normalize hx,one_add_one_eq_two] using
        norm_sub_le (NormedSpace.normalize y) (NormedSpace.normalize x)
    exact h.trans (by linarith)
end Normalization

variable {I : Type} [Fintype I] [DecidableEq I]

theorem apply_ne_zero (A Ainv : Matrix I I ℂ) (hA : Ainv*A=1)
    (v : EuclideanSpace ℂ I) (hv : v ≠ 0) : A.toEuclideanLin v ≠ 0 := by
  intro h
  have hi : Ainv.toEuclideanLin (A.toEuclideanLin v)=v := by
    change WithLp.toLp 2 (Ainv *ᵥ (A *ᵥ WithLp.ofLp v))=v
    rw [Matrix.mulVec_mulVec,hA,Matrix.one_mulVec]
  rw [h,map_zero] at hi
  exact hv hi.symm

theorem relative_application (A B Binv : Matrix I I ℂ) (hB : Binv*B=1)
    (v : EuclideanSpace ℂ I) (δ : ℝ) (he : ‖A*Binv-1‖ ≤ δ) :
    ‖A.toEuclideanLin v-B.toEuclideanLin v‖ ≤ δ*‖B.toEuclideanLin v‖ := by
  have hm : (A*Binv-1)*B=A-B := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,hB,Matrix.mul_one,Matrix.one_mul]
  have hv : (A*Binv-1).toEuclideanLin (B.toEuclideanLin v)=
      A.toEuclideanLin v-B.toEuclideanLin v := by
    change WithLp.toLp 2 ((A*Binv-1) *ᵥ (B *ᵥ WithLp.ofLp v))=_
    rw [Matrix.mulVec_mulVec,hm,Matrix.sub_mulVec,WithLp.toLp_sub]
    rfl
  rw [← hv]
  exact (Matrix.l2_opNorm_mulVec _ (B.toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem normalized_application (A Ainv B Binv : Matrix I I ℂ) (hA : Ainv*A=1) (hB : Binv*B=1)
    (v : EuclideanSpace ℂ I) (hv : v ≠ 0) (δ : ℝ) (he : ‖A*Binv-1‖ ≤ δ) :
    ‖NormedSpace.normalize (A.toEuclideanLin v)-NormedSpace.normalize (B.toEuclideanLin v)‖ ≤ 2*δ :=
  normalize_relative _ _ (apply_ne_zero B Binv hB v hv) (apply_ne_zero A Ainv hA v hv) δ
    (relative_application A B Binv hB v δ he)

noncomputable def density (v : EuclideanSpace ℂ I) : Matrix I I ℂ :=
  outerProduct (WithLp.ofLp (NormedSpace.normalize v))

theorem density_distance (x y : EuclideanSpace ℂ I) (hx : x ≠ 0) (hy : y ≠ 0) :
    Matrix.traceNorm (density y-density x)/2 ≤
      ‖NormedSpace.normalize y-NormedSpace.normalize x‖ := by
  have h := static_lchs_pure_trace_error (WithLp.ofLp (NormedSpace.normalize y))
    (WithLp.ofLp (NormedSpace.normalize x))
  have hn : Matrix.traceNorm (density y-density x) ≤
      2*‖NormedSpace.normalize y-NormedSpace.normalize x‖ := by
    simpa only [density,toEuclidean_fromVec,WithLp.toLp_sub,WithLp.toLp_ofLp,
      NormedSpace.norm_normalize hx,NormedSpace.norm_normalize hy,one_add_one_eq_two] using h
  linarith

theorem density_application (A Ainv B Binv : Matrix I I ℂ) (hA : Ainv*A=1) (hB : Binv*B=1)
    (v : EuclideanSpace ℂ I) (hv : v ≠ 0) (δ : ℝ) (he : ‖A*Binv-1‖ ≤ δ) :
    Matrix.traceNorm (density (A.toEuclideanLin v)-density (B.toEuclideanLin v))/2 ≤ 2*δ :=
  (density_distance _ _ (apply_ne_zero B Binv hB v hv) (apply_ne_zero A Ainv hA v hv)).trans
    (normalized_application A Ainv B Binv hA hB v hv δ he)

#print axioms normalize_relative
#print axioms relative_application
#print axioms normalized_application
#print axioms density_application
end Qatlib.RelativeApplicationErrorCandidate
