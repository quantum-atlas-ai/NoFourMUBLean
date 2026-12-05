import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSkewDrift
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
/-!
OQ source-PR candidate. An independent success flag realizes the known Gram
corner on the entire logical Hamiltonian branch. The relative minus sign is
part of the full unitary. The completion is a product of known unitaries, not
an incorrectly assumed involution; the inverse is its literal adjoint.
-/
set_option autoImplicit false
namespace Qatlib.KnownGramPortCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation FiniteBalanceFactorsCandidate SharedSkewDriftCandidate
open SkewSourceFrontCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def branchFlip : Matrix (Bool × I) (Bool × I) ℂ := TensorGate PauliX 1

noncomputable def block (parity : I → Bool) : Matrix (Bool × I) (Bool × I) ℂ :=
  -branchFlip*diagonalFactor 0 (fun x => !(good parity x))

/-- A single known matrix macro, factored explicitly for finite implementation.
The success flag is independent of all drift work and the logical branch. -/
noncomputable def port (parity : I → Bool) :
    Matrix (Bool × (Bool × I)) (Bool × (Bool × I)) ℂ :=
  parallelOracle (J := Bool) (-branchFlip)*factor (0,1) (fun x => !(good parity x))

theorem branchFlip_unitary : branchFlip (I := I) ∈ Matrix.unitaryGroup (Bool × I) ℂ :=
  tensorGate_unitary pauliX_unitary (Submonoid.one_mem _)

theorem minus_branchFlip_unitary : (-branchFlip (I := I)) ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  have h := branchFlip_unitary (I := I)
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] at h
  simpa using! h

theorem port_unitary (parity : I → Bool) :
    port parity ∈ Matrix.unitaryGroup (Bool × (Bool × I)) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (parallelOracle_unitary minus_branchFlip_unitary)
    (factor_unitary (0,1) (by norm_num) _)

theorem port_corner (parity : I → Bool) :
    compress (encodingFiber false) (port parity) (encodingFiber false)=block parity := by
  have he : compress (encodingFiber false) (port parity) (encodingFiber false)=
      -branchFlip*compress (encodingFiber false)
        (factor (0,1) (fun x => !(good parity x))) (encodingFiber false) := by
    simp only [port,compress,← Matrix.mul_assoc,data_gate_left_frame]
  rw [he,factor_corner]
  rfl

theorem port_encoding (parity : I → Bool) :
    ProjectedUnitaryEncoding (block parity) (port parity) (encodingFiber false) (encodingFiber false) :=
  ⟨port_unitary parity,encodingFiber_isIsometry _,encodingFiber_isIsometry _,port_corner parity⟩

/-- Exact entries retain the physical branch and both Gram projectors. -/
theorem block_apply (parity : I → Bool) (b d : Bool) (i j : I) :
    block parity (b,i) (d,j)=if b=(!d) ∧ i=j ∧ good parity (d,j) then -1 else 0 := by
  simp only [block,diagonalFactor,Matrix.mul_diagonal,Matrix.neg_apply]
  cases b <;> cases d <;> cases hp : parity j <;> by_cases hij : i=j <;>
    simp [branchFlip,tensorGate_apply,PauliX,permMatrix,good,hp,hij]

#print axioms port_encoding
#print axioms block_apply
end Qatlib.KnownGramPortCandidate
