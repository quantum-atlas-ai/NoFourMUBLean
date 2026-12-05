import Mathlib.Tactic
import Qatlib.Concepts.MpsAdaptation.MpsTransfer.UnitaryMoments
import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossFactorStabilityGeneric
import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCareFactorsGeneric
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ source-PR candidate. Positive-factor differences bound each CARE
block using noncommutative product identities. The estimates are in
operator norm and retain the common public balance c. -/
set_option autoImplicit false
namespace Qatlib.CareFactorBlockStabilityCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation PositiveCareFactorsCandidate CrossFactorStabilityCandidate
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem upper_bound (D E : Data I) (c ξ : ℝ) (hc : 0 < c)
    (hd : FactorDifference D E c ξ) :
    ‖c⁻¹ • D.factor-c⁻¹ • E.factor‖ ≤ 2*ξ/c^2 := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (mul_le_mul_of_nonneg_left hd.factor (inv_nonneg.mpr hc.le)).trans_eq (by field_simp)

theorem lower_bound (D E : Data I) (c l h ξ : ℝ) (hc : 0 < c) (hc1 : c ≤ 1/2) (hξ : 0 ≤ ξ)
    (hD : Certificate c l h D) (hE : Certificate c l h E) (hd : FactorDifference D E c ξ) :
    ‖c • ((1+D.tail*D.tail)*D.inverse)-c • ((1+E.tail*E.tail)*E.inverse)‖ ≤ 5*ξ/c^2 := by
  have hsquare : ‖D.tail*D.tail-E.tail*E.tail‖ ≤ 3*ξ := by
    have he : D.tail*D.tail-E.tail*E.tail=D.tail*(D.tail-E.tail)+(D.tail-E.tail)*E.tail := by noncomm_ring
    rw [he]
    exact ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le hD.tail_norm hd.tail)
        (norm_mul_le_of_le hd.tail hE.tail_norm))).trans_eq (by ring)
  have hcap : ‖(1 : Matrix I I ℂ)+E.tail*E.tail‖ ≤ 2 := by
    have hI : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
    exact ((norm_add_le _ _).trans
      (add_le_add hI (norm_mul_le_of_le hE.tail_norm hE.tail_norm))).trans_eq (by norm_num)
  have he : (1+D.tail*D.tail)*D.inverse-(1+E.tail*E.tail)*E.inverse=
      (D.tail*D.tail-E.tail*E.tail)*D.inverse+(1+E.tail*E.tail)*(D.inverse-E.inverse) := by noncomm_ring
  have hp : ‖(1+D.tail*D.tail)*D.inverse-(1+E.tail*E.tail)*E.inverse‖ ≤
      3*ξ*c⁻¹+2*(2*ξ/c^3) := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le hsquare hD.inverse_norm) (norm_mul_le_of_le hcap hd.inverse))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc.le]
  calc
    _ ≤ c*(3*ξ*c⁻¹+2*(2*ξ/c^3)) := mul_le_mul_of_nonneg_left hp hc.le
    _ = 3*ξ+4*ξ/c^2 := by field_simp; ring
    _ ≤ _ := by
      have hc2 : c^2 ≤ 1/4 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hc2 hξ
      apply (le_div_iff₀ (sq_pos_of_pos hc)).2
      rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
      nlinarith

theorem crossing_bound (P Q : Matrix I I ℂ) (D E : Data I) (c t ξ : ℝ)
    (hc : 0 < c) (ht : 0 < t) (ht1 : t ≤ 1/8) (hct : c^2 ≤ 17*t/16) (hξ : 0 ≤ ξ)
    (hP : ‖P-Q‖ ≤ 12*ξ/(5*t)) (hQ : ‖Q‖ ≤ 1) (hD : ‖D.tail‖ ≤ 1)
    (hd : FactorDifference D E c ξ) :
    ‖-(P*D.tail)-(-(Q*E.tail))‖ ≤ 3*ξ/c^2 := by
  have he : -(P*D.tail)-(-(Q*E.tail))= -((P-Q)*D.tail+Q*(D.tail-E.tail)) := by noncomm_ring
  rw [he,norm_neg]
  have hbase : ‖(P-Q)*D.tail+Q*(D.tail-E.tail)‖ ≤ 12*ξ/(5*t)+3*ξ/2 := by
    exact ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of_le hP hD) (norm_mul_le_of_le hQ hd.tail))).trans_eq (by ring)
  apply hbase.trans
  have hctξ := mul_le_mul_of_nonneg_right hct hξ
  have hfirst : (12*ξ/(5*t))*c^2 ≤ 51*ξ/20 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 5*t)).2
    nlinarith
  have hc2 : c^2 ≤ 17/128 := by linarith
  have hsecond := mul_le_mul_of_nonneg_right hc2 hξ
  apply (le_div_iff₀ (sq_pos_of_pos hc)).2
  rw [add_mul]
  nlinarith

#print axioms upper_bound
#print axioms lower_bound
#print axioms crossing_bound
end Qatlib.CareFactorBlockStabilityCandidate
