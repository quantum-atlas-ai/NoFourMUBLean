import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalFrameCoordinates
import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Mathlib.Tactic.IrreducibleDef
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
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
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ local candidate. Discard the auxiliary register after an explicit
public coordinate packing. The finite slice Kraus family proves a CPTP
channel on every work-space operator; its map is exactly partial trace,
not an extra observed measurement or a postselected inverse frame. -/
set_option autoImplicit false
namespace Qatlib.TensorSeedDiscardCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation SharedSourceLayoutCandidate
open GuardedTensorLayoutCandidate ReciprocalFrameCoordinatesCandidate

variable {S : Type} [Fintype S] [DecidableEq S] {N D : ℕ}

theorem seed_complete (e : S × Fin D ≃ Fin N) :
    ∑ s : S, seedFrame e s*(seedFrame e s)ᴴ=(1 : Operator N) := by
  simp_rw [seed_basis]
  ext x y
  obtain ⟨⟨s,i⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective y
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,basisFrame,
    e.injective.eq_iff,Matrix.one_apply,ite_and,ite_mul,eq_comm]
  split_ifs <;> norm_num

/- Keep the finite Kraus sum behind its proved map interface when the
actual auxiliary type contains large symbolic cutoff indices. -/
noncomputable irreducible_def channel (e : S × Fin D ≃ Fin N) : QuantumChannel N D :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (fun s : S => (seedFrame e s)ᴴ)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using! seed_complete e)).forget

theorem channel_apply (e : S × Fin D ≃ Fin N) (ρ : Operator N) :
    (channel e).map ρ=Matrix.traceLeft (relabelGate e.symm ρ) := by
  rw [channel_def,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.forget_apply]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch,Matrix.conjTranspose_conjTranspose]
  simp_rw [seed_basis]
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,basisFrame,
    Matrix.traceLeft,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]

theorem channel_seed (e : S × Fin D ≃ Fin N) (s : S) (σ : Operator D) :
    (channel e).map (seedFrame e s*σ*(seedFrame e s)ᴴ)=σ := by
  rw [channel_apply]
  simp_rw [seed_basis]
  ext i j
  simp [Matrix.traceLeft,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
    basisFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,e.injective.eq_iff,
    ite_and,ite_mul,mul_ite,eq_comm]

def packedEquiv {H I : Type} (e : S × I ≃ H) (ew : H ≃ Fin N) (ed : I ≃ Fin D) : S × Fin D ≃ Fin N :=
  (Equiv.prodCongr (Equiv.refl S) ed.symm).trans (e.trans ew)

theorem packed_seed {H I : Type} [DecidableEq H] [Fintype I] [DecidableEq I]
    (e : S × I ≃ H) (ew : H ≃ Fin N) (ed : I ≃ Fin D) (s : S) (σ : Matrix I I ℂ) :
    (channel (packedEquiv e ew ed)).map (relabelGate ew (seedFrame e s*σ*(seedFrame e s)ᴴ))=relabelGate ed σ := by
  rw [channel_apply]
  simp_rw [seed_basis]
  ext i j
  simp [Matrix.traceLeft,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,packedEquiv,
    basisFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,e.injective.eq_iff,
    ite_and,ite_mul,mul_ite,eq_comm]

#print axioms seed_complete
theorem packed_frame {H I : Type} [DecidableEq H] [Fintype I] [DecidableEq I]
    (e : S × I ≃ H) (ew : H ≃ Fin N) (ed : I ≃ Fin D) (s : S)
    (F : Matrix H I ℂ) (hF : F=seedFrame e s) (σ : Matrix I I ℂ) :
    (channel (packedEquiv e ew ed)).map (relabelGate ew (F*σ*Fᴴ))=relabelGate ed σ := by
  rw [hF]
  exact packed_seed e ew ed s σ

#print axioms packed_frame
#print axioms channel
#print axioms channel_apply
#print axioms channel_seed
#print axioms packed_seed
end Qatlib.TensorSeedDiscardCandidate
