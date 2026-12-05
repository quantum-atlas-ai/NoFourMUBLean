import QatlibOpenQuestions.Concepts.ResolventCompiler.PhysicalWordRelativeError
import QatlibOpenQuestions.Concepts.ResolventCompiler.PreparedBinaryBranch
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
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

/-! OQ local candidate. Identify the exact physical two-factor corner,
not only its approximation to a CARE target. This is the narrow bridge
from an all-record D C D density to the existing one-pass error theorem. -/
set_option autoImplicit false
namespace Qatlib.PhysicalCongruenceCornerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FinitePhysicalCongruenceCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

theorem exact_corner (thi : ℚ) (hthi : 0 < thi) (hthi1 : thi ≤ 1/8) (parity : I → Bool)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (L R : Matrix H I ℂ) (hL : IsIsometry L) (hR : IsIsometry R) :
    let c := (RationalBalanceDataCandidate.packet thi).rotation.1
    let A := FiniteBalanceFactorsCandidate.diagonalFactor c (fun i => !(parity i))
    compress (frame L) (evaluate (query Q) (program thi parity L R body)) (frame R)=
      A*compress L (evaluate Q body) R*A := by
  try dsimp only
  let c := (RationalBalanceDataCandidate.packet thi).rotation.1
  have hc : 0 < c := (RationalBalanceDataCandidate.packet_parameters thi hthi hthi1).1
  have hcn : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have he := PhysicalWordRelativeErrorCandidate.decoded_identity thi hthi hthi1 parity Q hQ body hb L R hL hR 1 (by norm_num)
  have hd := decoded_corner c hc parity (compress L (evaluate Q body) R) 1
  have heq : (1/(c : ℝ)) • compress (frame L) (evaluate (query Q) (program thi parity L R body)) (frame R)=
      (1/(c : ℝ)) • (FiniteBalanceFactorsCandidate.diagonalFactor c (fun i => !(parity i))*
        compress L (evaluate Q body) R*FiniteBalanceFactorsCandidate.diagonalFactor c (fun i => !(parity i))) := by
    exact he.trans hd.symm
  have hscale : (c : ℝ)*(1/(c : ℝ))=1 := by field_simp
  have hcancel := congrArg (fun M : Matrix I I ℂ => (c : ℝ) • M) heq
  simpa only [smul_smul,hscale,one_smul] using! hcancel

omit [DecidableEq H] in
theorem postselection_density (U : Matrix H H ℂ) (L R : Matrix H I ℂ) (C : Matrix I I ℂ)
    (hC : compress L U R=C) (ψ φ : QState I) (hout : postselectionOutput U L R ψ=some φ) :
    outerProduct φ=staticLchsOutputDensity (C *ᵥ ψ) := by
  rw [postselectionOutput,postselectionVector,hC] at hout
  unfold ConditionalState at hout
  split_ifs at hout with hp
  · rw [← Option.some.inj hout,PreparedBinaryBranchCandidate.postmeasure_density]

#print axioms exact_corner
#print axioms postselection_density
end Qatlib.PhysicalCongruenceCornerCandidate
