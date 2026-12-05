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

/-! OQ local candidate. A relative decoded-corner estimate supplies an
actual nonzero projective branch and its normalized output. Probability
uses the full unitary and output frame, not an ideal target formula. -/
set_option autoImplicit false
namespace Qatlib.RelativePostselectionCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection RelativeApplicationErrorCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem actual_output (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (L R : Matrix H I ℂ) (hL : IsIsometry L) (hR : IsIsometry R)
    (A Ainv : Matrix I I ℂ) (hAi : Ainv*A=1) (α r δ : ℝ) (hα : 0 < α) (hr : 0 < r)
    (hAn : ‖Ainv‖ ≤ r) (hδ : δ < 1)
    (he : ‖(α • compress L U R)*Ainv-1‖ ≤ δ)
    (ψ : QState I) (hψ : Normalized ψ) :
    ((1-δ)/(α*r))^2 ≤ postselectionProbability U L R ψ ∧
      0 < postselectionProbability U L R ψ ∧ postselectionProbability U L R ψ ≤ 1 ∧
      ∃ φ : QState I, postselectionOutput U L R ψ=some φ ∧ IsNormalizedApplication A ψ φ (2*δ) := by
  let x := stateVector (A *ᵥ ψ)
  let y := stateVector (postselectionVector U L R ψ)
  have hv : stateVector ψ ≠ 0 := by
    have h := (normalized_iff_stateVector_norm ψ).mp hψ
    intro hz
    rw [hz,norm_zero] at h
    norm_num at h
  have hx : x ≠ 0 := apply_ne_zero A Ainv hAi (stateVector ψ) hv
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hclose : ‖α • y-x‖ ≤ δ*‖x‖ := by
    have h := relative_application (α • compress L U R) A Ainv hAi (stateVector ψ) δ he
    change ‖WithLp.toLp 2 ((α • compress L U R) *ᵥ ψ)-WithLp.toLp 2 (A *ᵥ ψ)‖ ≤
      δ*‖WithLp.toLp 2 (A *ᵥ ψ)‖ at h
    simpa only [x,y,postselectionVector,stateVector,Matrix.smul_mulVec,WithLp.toLp_smul] using h
  have hgap : δ*‖x‖ < ‖x‖ := by nlinarith
  obtain ⟨hy,hn⟩ := normalize_error_of_gap hclose hgap
  have hyp : postselectionVector U L R ψ ≠ 0 := by
    intro hz
    apply hy
    simp [y,hz]
  have hypnorm : 0 < ‖y‖ := by
    exact norm_pos_iff.mpr (fun hz => hyp ((stateVector_eq_zero_iff _).mp hz))
  have hnorm : ‖NormedSpace.normalize y-NormedSpace.normalize x‖ ≤ 2*δ := by
    have hs : 2*(δ*‖x‖)/‖x‖=2*δ := by field_simp
    simpa only [NormedSpace.normalize_smul_of_pos hα,hs] using hn
  have hback : Ainv.toEuclideanLin (A.toEuclideanLin (stateVector ψ))=stateVector ψ := by
    change WithLp.toLp 2 (Ainv *ᵥ (A *ᵥ ψ))=stateVector ψ
    rw [Matrix.mulVec_mulVec,hAi,Matrix.one_mulVec]
  have hf : 1 ≤ r*‖x‖ := by
    have h : ‖Ainv.toEuclideanLin (A.toEuclideanLin (stateVector ψ))‖ ≤
        r*‖A.toEuclideanLin (stateVector ψ)‖ := (Matrix.l2_opNorm_mulVec Ainv (A.toEuclideanLin (stateVector ψ))).trans
      (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
    rw [hback,(normalized_iff_stateVector_norm ψ).mp hψ] at h
    exact h
  have hfloor : 1/r ≤ ‖x‖ := (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hf)
  have hscaled : (1-δ)*‖x‖ ≤ α*‖y‖ := by
    have h := (norm_sub_norm_le x (α • y)).trans (by simpa only [norm_sub_rev] using hclose)
    rw [norm_smul,Real.norm_of_nonneg hα.le] at h
    nlinarith
  have hlow : (1-δ)/(α*r) ≤ ‖y‖ := by
    have h : (1-δ)*(1/r) ≤ α*‖y‖ :=
      (mul_le_mul_of_nonneg_left hfloor (by linarith)).trans hscaled
    apply (div_le_iff₀ (mul_pos hα hr)).mpr
    have hh := (div_le_iff₀ hr).mp (show (1-δ)/r ≤ α*‖y‖ by simpa only [mul_one_div] using h)
    nlinarith
  have hp : postselectionProbability U L R ψ=‖y‖^2 := postselectionProbability_eq_norm_sq hL U R ψ
  refine ⟨?_,?_,(postselectionProbability_mem_Icc hU hL hR hψ).2,?_⟩
  · rw [hp]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) (mul_pos hα hr).le) hlow 2
  · rw [hp]
    positivity
  · refine ⟨PostMeasure (postselectionVector U L R ψ) Finset.univ,
      conditionalState_eq_some_of_ne_zero hyp,?_,?_,?_⟩
    · exact fun hz => hx (by simp [x,hz])
    · exact normalized_of_conditionalState_eq_some (conditionalState_eq_some_of_ne_zero hyp)
    · rw [stateVector_postMeasure_univ]
      exact hnorm

#print axioms actual_output
end Qatlib.RelativePostselectionCandidate
