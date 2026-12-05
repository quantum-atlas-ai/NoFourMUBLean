import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicFramedAmplification
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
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
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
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

/-! OQ local candidate. Exact uniform-window expectations of the actual
two-source word counters, before conditioning on quantum success. The
known attenuation and routing are inside every repeated prefix call. -/
set_option autoImplicit false
namespace Qatlib.UniformAmplificationLedgerCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

theorem odd_sum (m : ℕ) : (∑ k : Fin m, (2*(k.val : ℝ)+1))=(m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    push_cast
    ring

theorem even_sum (m : ℕ) : (∑ k : Fin m, 2*(k.val : ℝ))=(m : ℝ)^2-(m : ℝ) := by
  have h := odd_sum m
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  linarith

theorem mean_affine (m : ℕ) (hm : 0 < m) (q g : ℝ) :
    (∑ k : Fin m, ((2*(k.val : ℝ)+1)*q+2*(k.val : ℝ)*g))/(m : ℝ)=
      (m : ℝ)*q+((m : ℝ)-1)*g := by
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,odd_sum,even_sum]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem actual_counters (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (m : ℕ) (hm : 0 < m) :
    (∑ k : Fin m, (preparedDataQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ))/(m : ℝ)=
        (m : ℝ)*preparedDataQueries body ∧
      (∑ k : Fin m, (preparedInputQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ))/(m : ℝ)=
        (m : ℝ)*preparedInputQueries body ∧
      (∑ k : Fin m, (preparedFixedGates (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ))/(m : ℝ)=
        (m : ℝ)*((preparedFixedGates body : ℝ)+2)+(m : ℝ)-1 := by
  have hc (k : ℕ) := PublicFramedAmplificationCandidate.consumer F hF U B hU hB body hb j k
  have hq (k : Fin m) : (preparedDataQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ)=
      (2*(k.val : ℝ)+1)*(preparedDataQueries body : ℝ) := by exact_mod_cast (hc k.val).2.1
  have hi (k : Fin m) : (preparedInputQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ)=
      (2*(k.val : ℝ)+1)*(preparedInputQueries body : ℝ) := by exact_mod_cast (hc k.val).2.2.1
  have hg (k : Fin m) : (preparedFixedGates (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ)=
      (2*(k.val : ℝ)+1)*((preparedFixedGates body : ℝ)+2)+2*(k.val : ℝ) := by exact_mod_cast (hc k.val).2.2.2.1
  constructor
  · simp_rw [hq]
    simpa only [mul_zero,add_zero] using mean_affine m hm (preparedDataQueries body : ℝ) 0
  constructor
  · simp_rw [hi]
    simpa only [mul_zero,add_zero] using mean_affine m hm (preparedInputQueries body : ℝ) 0
  · simp_rw [hg]
    have h := mean_affine m hm ((preparedFixedGates body : ℝ)+2) 1
    simpa only [mul_one,add_sub_assoc] using h

#print axioms mean_affine
#print axioms actual_counters
end Qatlib.UniformAmplificationLedgerCandidate
