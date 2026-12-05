import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationRay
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

/-! OQ local candidate. Full-work covariance and success-frame support
exclude leakage of old rejected branches into the next decoded output.
Only linear identities are used: no intermediate measurement, reset or
free preparation of a conditional state is inserted. -/
set_option autoImplicit false
namespace Qatlib.CoherentFrameTransportCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {W H I : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem recovered_input (E : Matrix W H ℂ) (hE : IsIsometry E)
    (P : Matrix W W ℂ) (hEP : Eᴴ*P=Eᴴ) (R : Matrix H I ℂ)
    (ψ : QState W) (d : QState I) (b : ℂ)
    (hray : ProjectiveBranch P true ψ=b • ((E*R) *ᵥ d)) :
    Eᴴ *ᵥ ψ=b • (R *ᵥ d) := by
  have hp : P *ᵥ ψ=b • ((E*R) *ᵥ d) := hray
  calc
    _ = Eᴴ *ᵥ (P *ᵥ ψ) := by rw [Matrix.mulVec_mulVec,hEP]
    _ = b • (Eᴴ *ᵥ ((E*R) *ᵥ d)) := by rw [hp,Matrix.mulVec_smul]
    _ = _ := by rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,show Eᴴ*E=1 from hE,Matrix.one_mul]

omit [DecidableEq I] in
theorem decoded_transport (E : Matrix W H ℂ) (hE : IsIsometry E)
    (P : Matrix W W ℂ) (hEP : Eᴴ*P=Eᴴ) (V : Matrix W W ℂ) (C : Matrix H H ℂ)
    (hVC : Eᴴ*V=C*Eᴴ) (L R : Matrix H I ℂ)
    (ψ : QState W) (d : QState I) (b : ℂ)
    (hray : ProjectiveBranch P true ψ=b • ((E*R) *ᵥ d)) :
    (E*L)ᴴ *ᵥ (V *ᵥ ψ)=b • (compress L C R *ᵥ d) := by
  have hi := recovered_input E hE P hEP R ψ d b hray
  rw [Matrix.conjTranspose_mul,← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec ψ Eᴴ V,hVC,← Matrix.mulVec_mulVec ψ C Eᴴ,hi]
  simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,compress,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem branch_transport (E : Matrix W H ℂ) (hE : IsIsometry E)
    (P : Matrix W W ℂ) (hEP : Eᴴ*P=Eᴴ) (V : Matrix W W ℂ) (C : Matrix H H ℂ)
    (hVC : Eᴴ*V=C*Eᴴ) (L R : Matrix H I ℂ)
    (ψ : QState W) (d : QState I) (b : ℂ)
    (hray : ProjectiveBranch P true ψ=b • ((E*R) *ᵥ d)) :
    ProjectiveBranch (rangeProjector (E*L)) true (V *ᵥ ψ)=
      b • ((E*L) *ᵥ (compress L C R *ᵥ d)) := by
  change ((E*L)*(E*L)ᴴ) *ᵥ (V *ᵥ ψ)=_
  rw [← Matrix.mulVec_mulVec,decoded_transport E hE P hEP V C hVC L R ψ d b hray,Matrix.mulVec_smul]

omit [DecidableEq H] in
theorem rejected_decodes_zero (E : Matrix W H ℂ) (P : Matrix W W ℂ) (hEP : Eᴴ*P=Eᴴ)
    (V : Matrix W W ℂ) (C : Matrix H H ℂ) (hVC : Eᴴ*V=C*Eᴴ) :
    Eᴴ*V*(1-P)=0 := by
  rw [hVC,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hEP,sub_self,Matrix.mul_zero]

#print axioms recovered_input
#print axioms decoded_transport
#print axioms branch_transport
#print axioms rejected_decodes_zero
end Qatlib.CoherentFrameTransportCandidate
