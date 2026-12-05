import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedFinitePort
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
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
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
/-!
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MergedPhysicalPortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral MergedFinitePortCandidate MergedPortBudgetCandidate
open FiniteInverseCorrectionCandidate CompletedSignalStabilityCandidate
open scoped Matrix.Norms.L2Operator

local instance slotsDecidableEq (m : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Fin m → K) := Fintype.decidablePiFintype

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- The final word still has no physical target argument. This consumes a paid
correction guarantee; the earlier actual raw-source theorem supplies that
guarantee once the final primitive expansion is connected. -/
theorem physical_port (γ : ℚ) (hγ : 1 ≤ γ) (p : ℕ)
    (B H : Matrix I I ℂ) (U : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding B U (encodingFiber seed) (encodingFiber seed))
    (hB : B.IsHermitian) (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1/2)
    (hbias : ‖correctionMatrix γ (correctionOrder p) B-H‖ ≤ (1/2 : ℝ)^p/16)
    (S : Matrix I I ℂ) (hS : S ∈ Matrix.unitaryGroup I ℂ) :
    WellFormedAdjointCircuit (program γ p seed S) ∧
      ‖evaluate (query p U) (program γ p seed S)*frame (I := I) p seed-
        frame p seed*(S*completed H)‖ ≤ (7/8 : ℝ)*(1/2)^p ∧
      ‖evaluate (query p U) (adjointCircuit (program γ p seed S))*frame (I := I) p seed-
        frame p seed*((completed H)ᴴ*Sᴴ)‖ ≤ (7/8 : ℝ)*(1/2)^p ∧
      adjointQueryCount (program γ p seed S)=27*totalDegree p ∧
      adjointGateCount (program γ p seed S)=162*totalDegree p+161 ∧
      adjointQueryCount (adjointCircuit (program γ p seed S))=27*totalDegree p ∧
      adjointGateCount (adjointCircuit (program γ p seed S))=162*totalDegree p+161 := by
  let Z := correctionMatrix γ (correctionOrder p) B
  have hZn : ‖Z‖ ≤ 5/8 := by
    have heps : (1/2 : ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hh := norm_add_le (Z-H) H
    rw [sub_add_cancel] at hh
    linarith
  have hZ : Z.IsHermitian := correctionMatrix_hermitian γ (correctionOrder p) B hB
  have h := finite_port γ hγ p B U seed henc hB hZn S hS
  try dsimp only at h
  have he := initialized_physical_bias (evaluate (query p U) (program γ p seed S))
    (frame (I := I) p seed) (frame_isometry p seed) S Z H hS hZ hH hZn
    (hHn.trans (by norm_num)) ((3/4 : ℝ)*(1/2)^p) h.2.1
  have hf : ‖evaluate (query p U) (program γ p seed S)*frame (I := I) p seed-
      frame p seed*(S*completed H)‖ ≤ (7/8 : ℝ)*(1/2)^p := by
    have hpaid : ‖Z-H‖ ≤ (1/2 : ℝ)^p/16 := hbias
    apply he.trans
    linarith only [hpaid]
  have hquery : query p U ∈ Matrix.unitaryGroup (Port p K I) ℂ :=
    tensorGate_unitary (Submonoid.one_mem _)
      (FreshPrefixCandidate.sourceOracle_unitary (anchor p) henc.unitary)
  have htarget : S*completed H ∈ Matrix.unitaryGroup I ℂ :=
    (Matrix.unitaryGroup I ℂ).mul_mem hS
      (CompletedSignalCandidate.completed_signal_unitary I H hH (hHn.trans (by norm_num)))
  have hi := InitializedAdjointCandidate.adjoint_frame_error
    (evaluate (query p U) (program γ p seed S)) (S*completed H) (frame (I := I) p seed)
    (h.1.evaluate_unitary hquery) htarget _ hf
  rw [← evaluate_adjointCircuit,Matrix.conjTranspose_mul] at hi
  exact ⟨h.1,hf,hi,h.2.2.2⟩

#print axioms physical_port
end Qatlib.MergedPhysicalPortCandidate
