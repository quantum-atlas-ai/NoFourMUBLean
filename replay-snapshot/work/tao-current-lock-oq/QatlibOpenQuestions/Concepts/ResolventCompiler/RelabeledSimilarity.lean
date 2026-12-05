import QatlibOpenQuestions.Concepts.ResolventCompiler.DiagonalSimilarity
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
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
/-! OQ source-PR candidate. Transport a bounded spectral certificate
along a public coordinate equivalence, preserving both inverse identities,
the operator norm bound and the inside mask. -/
set_option autoImplicit false
namespace Qatlib.RelabeledSimilarityCandidate
open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open scoped Matrix.Norms.L2Operator

omit [Fintype I] [Fintype J] in
theorem relabel_diagonal (e : I ≃ J) (d : I → ℂ) :
    relabelGate e (Matrix.diagonal d)=Matrix.diagonal (fun j => d (e.symm j)) := by
  ext i j
  simp [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.diagonal_apply]

theorem relabel_lift (e : I ≃ J) (V W : Matrix I I ℂ) (d : I → ℂ) :
    relabelGate e (DiagonalSimilarityCandidate.lift V W d)=
      DiagonalSimilarityCandidate.lift (relabelGate e V) (relabelGate e W) (fun j => d (e.symm j)) := by
  simp only [DiagonalSimilarityCandidate.lift,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,relabel_diagonal]

theorem certificate (e : I ≃ J) (M V W : Matrix I I ℂ) (d : I → ℂ)
    (inside : I → Bool) (δ κ : ℝ) (hM : M=DiagonalSimilarityCandidate.lift V W d)
    (hVW : V*W=1) (hWV : W*V=1) (hκ : ‖V‖*‖W‖ ≤ κ)
    (hsep : ∀ i, SeparatedScalarCertificateCandidate.Separated δ (inside i) (d i)) :
    relabelGate e V*relabelGate e W=1 ∧ relabelGate e W*relabelGate e V=1 ∧
      relabelGate e M=DiagonalSimilarityCandidate.lift
        (relabelGate e V) (relabelGate e W) (fun j => d (e.symm j)) ∧
      ‖relabelGate e V‖*‖relabelGate e W‖ ≤ κ ∧
      ∀ j, SeparatedScalarCertificateCandidate.Separated δ (inside (e.symm j)) (d (e.symm j)) := by
  refine ⟨?_,?_,?_,?_,fun j => hsep (e.symm j)⟩
  · rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,hVW,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  · rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,hWV,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  · rw [hM,relabel_lift]
  · simpa only [l2_norm_relabelGate] using! hκ

#print axioms certificate
end Qatlib.RelabeledSimilarityCandidate
