import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledPublicAmplification
import QatlibOpenQuestions.Concepts.ResolventCompiler.UniformAmplificationLedger
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.InstrumentCore.PovmBridge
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
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TensorRegisters.RegisterModel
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

/-! OQ local candidate. Transport the word-counter average to the
actual execution PMF's classical-record marginal, before conditioning
on success. The exact bit count is already retained by its joint law. -/
set_option autoImplicit false
namespace Qatlib.ExecutionLedgerTransportCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped ENNReal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem record_marginal (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ) :
    (SampledPublicAmplificationCandidate.execution F hF U B hU hB body hb j a).map Prod.fst=
      PMF.uniformOfFintype' (Reg (PublicAmplificationWindowCandidate.bits a)) := by
  unfold SampledPublicAmplificationCandidate.execution SampledBinaryRecordsCandidate.run
  rw [PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]
  have hc (q : PMF Bool) (x : Reg (PublicAmplificationWindowCandidate.bits a)) :
      q.map (fun _ => x)=PMF.pure x := PMF.map_const (p := q) (b := x)
  simp_rw [hc]
  exact fairBitsCosted_output _

omit [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] in
theorem uniform_record_mean (s : ℕ) (f : Fin (2^s) → ℝ) :
    (∑ ω : Reg s, (PMF.uniformOfFintype' (Reg s) ω).toReal*f (bitVecEquiv s ω))=
      (∑ k : Fin (2^s), f k)/(2 : ℝ)^s := by
  norm_num only [PMF.uniformOfFintype'_apply,ENNReal.toReal_inv,card_reg,Nat.cast_pow,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  rw [← Finset.mul_sum,Equiv.sum_comp (bitVecEquiv s) f]
  ring

noncomputable def recordExpectation {s : ℕ} (p : PMF (Reg s × Bool × ℕ)) (f : Reg s → ℝ) : ℝ :=
  ∑ ω, ((p.map Prod.fst) ω).toReal*f ω

theorem actual_counters (F : Matrix H I ℂ) (hF : IsIsometry F)
    (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hB : B ∈ Matrix.unitaryGroup H ℂ)
    (body : List (PreparedStep H)) (hb : PreparedCircuitValid body) (j : H) (a : ℚ) :
    let s := PublicAmplificationWindowCandidate.bits a
    let m := PublicAmplificationWindowCandidate.size a
    let run := SampledPublicAmplificationCandidate.execution F hF U B hU hB body hb j a
    recordExpectation run (fun ω => (preparedDataQueries
        (PublicFramedAmplificationCandidate.program F body j (bitVecEquiv s ω).val) : ℝ))=(m : ℝ)*preparedDataQueries body ∧
      recordExpectation run (fun ω => (preparedInputQueries
        (PublicFramedAmplificationCandidate.program F body j (bitVecEquiv s ω).val) : ℝ))=(m : ℝ)*preparedInputQueries body ∧
      recordExpectation run (fun ω => (preparedFixedGates
        (PublicFramedAmplificationCandidate.program F body j (bitVecEquiv s ω).val) : ℝ))=
        (m : ℝ)*((preparedFixedGates body : ℝ)+2)+(m : ℝ)-1 := by
  try dsimp only
  simp only [recordExpectation,record_marginal]
  rw [uniform_record_mean _ (fun k => (preparedDataQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ)),
    uniform_record_mean _ (fun k => (preparedInputQueries (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ)),
    uniform_record_mean _ (fun k => (preparedFixedGates (PublicFramedAmplificationCandidate.program F body j k.val) : ℝ))]
  have h := UniformAmplificationLedgerCandidate.actual_counters F hF U B hU hB body hb j
    (PublicAmplificationWindowCandidate.size a) (by dsimp only [PublicAmplificationWindowCandidate.size]; positivity)
  simpa only [PublicAmplificationWindowCandidate.size,Nat.cast_pow,Nat.cast_ofNat] using! h

#print axioms record_marginal
#print axioms actual_counters
end Qatlib.ExecutionLedgerTransportCandidate
