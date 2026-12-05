import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedTensorLayout
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
/-!
OQ source-PR candidate. Public coordinate layouts preserve all work; counted
source words remain explicit. Known-factor production, controlled implementation
and finite synthesis are paid input obligations, distinct from macro counts.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.CoordinateGuardGateCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate CalibratedSourceLayoutCandidate
open GuardedTensorLayoutCandidate GuardedSourceCompilerCandidate SkewQueryLayoutCandidate

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype
local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance

variable {H G I : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I]

omit [Fintype G] in
theorem coordinate_conjugate (e : H ≃ G) (M : Matrix H H ℂ) :
    coordinateFrame e*M*(coordinateFrame e)ᴴ=relabelGate e M := by
  have he (g : G) (h : H) : g=e h ↔ h=e.symm g := by
    constructor
    · intro hh; rw [hh]; simp
    · intro hh; rw [hh]; simp
  ext g h
  simp [Matrix.mul_apply,coordinateFrame,Matrix.conjTranspose_apply,he,
    relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]

omit [DecidableEq I] in
theorem frameUnitary_relabel (e : H ≃ G) (F : Matrix H I ℂ) (Z : Matrix I I ℂ) :
    relabelGate e (frameUnitary F Z)=frameUnitary (coordinateFrame e*F) Z := by
  have hEE : coordinateFrame e*(coordinateFrame e)ᴴ=1 := by
    have hh := coordinate_conjugate e (1 : Matrix H H ℂ)
    simpa only [Matrix.mul_one,Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one] using! hh
  rw [← coordinate_conjugate]
  simp only [frameUnitary,rangeProjector,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,Matrix.conjTranspose_mul]
  rw [hEE]
  simp only [Matrix.mul_assoc]

theorem frameUnitary_fiber {K : Type} [Fintype K] [DecidableEq K]
    (seed : K) (Z : Matrix I I ℂ) :
    frameUnitary (encodingFiber seed) Z=select (fun k : K => if k=seed then Z else 1) := by
  ext ⟨k,i⟩ ⟨l,j⟩
  by_cases hk : k=seed
  · subst k
    by_cases hl : l=seed
    · subst l
      simp [frameUnitary,rangeProjector,encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.one_apply,select]
    · simp [frameUnitary,rangeProjector,encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,
        select,hl,Ne.symm hl]
  · by_cases hl : l=seed
    · subst l
      simp [frameUnitary,rangeProjector,encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,
        select,hk]
    · simp [frameUnitary,rangeProjector,encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Matrix.one_apply,select,hk,hl,← ite_and]

/-- Full-matrix identification of this program's actual guard, including every
dirty row. It is a known seed-equality condition, not a generic frame oracle. -/
theorem specific_guard {K : Type} [Fintype K] [DecidableEq K] (p : ℕ) (seed : K)
    (Z : Matrix I I ℂ) :
    relabelGate (skewTensorEquiv p K I)
      (frameUnitary (skewFrame (sourceEquiv p K I) (GuardedSkewPortCandidate.inputFrame p seed)) Z)=
      select (fun w : SkewAncilla p K => if w=skewAncillaSeed p seed then Z else 1) := by
  rw [frameUnitary_relabel,skew_tensor_frame,frameUnitary_fiber]

#print axioms frameUnitary_relabel
#print axioms frameUnitary_fiber
#print axioms specific_guard
end Qatlib.CoordinateGuardGateCandidate
