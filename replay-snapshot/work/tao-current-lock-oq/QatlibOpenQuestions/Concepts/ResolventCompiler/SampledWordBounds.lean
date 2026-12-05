import QatlibOpenQuestions.Concepts.ResolventCompiler.SampledTripleWindow
import QatlibOpenQuestions.Concepts.ResolventCompiler.WeightedReceiptPrice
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
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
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

/-! OQ local candidate. Transport exact three-window counter formulas
to public per-record bounds before instantiating the large actual work
register. The bit split is the same one used by the execution. -/
set_option autoImplicit false
namespace Qatlib.SampledWordBoundsCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
theorem bounds (s₁ s₂ s₃ q₀ g₀ : ℕ)
    (words : Fin (2^s₁) → Fin (2^s₂) → Fin (2^s₃) → List (PreparedStep H))
    (hq : ∀ i j k, preparedDataQueries (words i j k)=(2*k.val+1)*((2*j.val+1)*q₀))
    (hv : ∀ i j k, preparedInputQueries (words i j k)=(2*k.val+1)*((2*j.val+1)*(2*i.val+1)))
    (hg : ∀ i j k, preparedFixedGates (words i j k)+1=(2*k.val+1)*((2*j.val+1)*(g₀+8*i.val+3+3)+3))
    (ω : Reg (s₁+s₂+s₃)) :
    let w := SampledTripleWindowCandidate.family s₁ s₂ s₃ words (bitVecEquiv (s₁+s₂+s₃) ω)
    preparedDataQueries w ≤ 2*2^s₃*(2*2^s₂*q₀) ∧
      preparedInputQueries w ≤ 2*2^s₃*(2*2^s₂*(2*2^s₁)) ∧
      preparedFixedGates w ≤ 2*2^s₃*(2*2^s₂*(g₀+8*2^s₁+6)+3) := by
  let k := TripleWindowIndexCandidate.split s₁ s₂ s₃ (bitVecEquiv (s₁+s₂+s₃) ω)
  exact WeightedReceiptPriceCandidate.window_bounds _ _ _ q₀ g₀ k.1 k.2.1 k.2.2 _ _ _
    (hq k.1 k.2.1 k.2.2) (hv k.1 k.2.1 k.2.2) (hg k.1 k.2.1 k.2.2)

#print axioms bounds
end Qatlib.SampledWordBoundsCandidate
