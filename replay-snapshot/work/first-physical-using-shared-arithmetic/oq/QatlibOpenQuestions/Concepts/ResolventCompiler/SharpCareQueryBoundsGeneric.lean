import QatlibOpenQuestions.Concepts.ResolventCompiler.StageWindowFloors
import QatlibOpenQuestions.Concepts.ResolventCompiler.CoarsePacketSpectrumGeneric
import QatlibOpenQuestions.Concepts.ResolventCompiler.ExecutionLedgerTransport
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalBalanceData

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 100000

namespace Qatlib.SharpCareQueryBoundsCandidate
section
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
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open ExecutionLedgerTransportCandidate CoarsePacketSpectrumCandidate


theorem balance_parameters (f thi : ℚ) (hf : 0 < f) (hfthi : f ≤ thi) (hthi1 : thi ≤ 1/8) :
    0 < balance thi ∧ balance thi ≤ 1 ∧ (f : ℝ) ≤ (balance thi : ℝ)^2 := by
  have hthi : 0 < thi := hf.trans_le hfthi
  obtain ⟨hc,hhalf,_,_,hlo,_,_⟩ := RationalBalanceDataCandidate.packet_parameters thi hthi hthi1
  change 0 < balance thi at hc
  change balance thi ≤ 1/2 at hhalf
  change thi ≤ (balance thi)^2 at hlo
  refine ⟨hc,hhalf.trans (by norm_num),?_⟩
  exact_mod_cast hfthi.trans hlo



end
end Qatlib.SharpCareQueryBoundsCandidate

namespace Qatlib.SharpCareQueryBoundsCandidate
section

theorem window_products (c : ℚ) (hc : 0 < c) (hc1 : c ≤ 1)
    (J : ℕ) (hJ : 0 < J) (f : ℝ) (hf : 0 < f) (hfc : f ≤ (c : ℝ)^2) :
    (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.middleFloor J) : ℝ)*
        (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.finalFloor c) : ℝ) ≤
      2304*(J : ℝ)/(c : ℝ) ∧
    (PublicAmplificationWindowCandidate.size c : ℝ)*
        (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.middleFloor J) : ℝ)*
        (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.finalFloor c) : ℝ) ≤
      9216*(J : ℝ)/f := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have h1q := (PublicAmplificationWindowCandidate.size_bounds c hc hc1).2.2
  have h2q := (StageWindowFloorsCandidate.middle_window J hJ).2
  have h3q := (StageWindowFloorsCandidate.final_window c hc hc1).2
  have h1 : (PublicAmplificationWindowCandidate.size c : ℝ) ≤ 4/(c : ℝ) := by
    exact_mod_cast h1q.le
  have h2 : (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.middleFloor J) : ℝ) ≤
      192*(J : ℝ) := by exact_mod_cast h2q.le
  have h3 : (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.finalFloor c) : ℝ) ≤
      12/(c : ℝ) := by exact_mod_cast h3q.le
  have h23 :
      (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.middleFloor J) : ℝ)*
        (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.finalFloor c) : ℝ) ≤
      2304*(J : ℝ)/(c : ℝ) := by
    calc
      _ ≤ (192*(J : ℝ))*(12/(c : ℝ)) := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨h23,?_⟩
  calc
    _ = (PublicAmplificationWindowCandidate.size c : ℝ)*
        ((PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.middleFloor J) : ℝ)*
          (PublicAmplificationWindowCandidate.size (StageWindowFloorsCandidate.finalFloor c) : ℝ)) := by ring
    _ ≤ (4/(c : ℝ))*(2304*(J : ℝ)/(c : ℝ)) :=
      mul_le_mul h1 h23 (by positivity) (by positivity)
    _ = 9216*(J : ℝ)/(c : ℝ)^2 := by field_simp [ne_of_gt hcR]; ring
    _ ≤ 9216*(J : ℝ)/f := div_le_div_of_nonneg_left (by positivity) hf hfc


end
end Qatlib.SharpCareQueryBoundsCandidate

namespace Qatlib.SharpCareQueryBoundsCandidate
section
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
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open ExecutionLedgerTransportCandidate CoarsePacketSpectrumCandidate


theorem recordExpectation_add_mul {s : ℕ} (run : PMF (Reg s × Bool × ℕ))
    (a b : Reg s → ℝ) (q : ℝ) :
    recordExpectation run (fun ω => a ω+q*b ω)=
      recordExpectation run a+q*recordExpectation run b := by
  unfold recordExpectation
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  ring

end
end Qatlib.SharpCareQueryBoundsCandidate
