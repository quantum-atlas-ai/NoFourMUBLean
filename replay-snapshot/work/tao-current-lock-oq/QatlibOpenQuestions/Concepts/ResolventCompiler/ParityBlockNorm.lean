import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossUnitaryTransport
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridBlockNorm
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

/-! OQ source-PR candidate. The four physical parity blocks reconstruct
the whole matrix through isometric fibers. Their operator-norm bounds
sum without a hidden rank or dimension factor, including empty types. -/
set_option autoImplicit false
namespace Qatlib.ParityBlockNormCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation CrossUnitaryTransportCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem block_compression (M : Matrix (Bool × I) (Bool × I) ℂ) (b d : Bool) :
    blockEntry M b d=compress (encodingFiber (I := I) b) M (encodingFiber (I := I) d) := by
  ext i j
  cases b <;> cases d <;>
    simp [blockEntry,compress,encodingFiber,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.conjTranspose_apply,ite_and,apply_ite]

theorem fiber_complete :
    encodingFiber (I := I) false*(encodingFiber (I := I) false)ᴴ+
      encodingFiber (I := I) true*(encodingFiber (I := I) true)ᴴ=1 := by
  ext ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;>
    simp [encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]

theorem decomposition (M : Matrix (Bool × I) (Bool × I) ℂ) :
    M=encodingFiber (I := I) false*blockEntry M false false*(encodingFiber (I := I) false)ᴴ+
      encodingFiber (I := I) false*blockEntry M false true*(encodingFiber (I := I) true)ᴴ+
      encodingFiber (I := I) true*blockEntry M true false*(encodingFiber (I := I) false)ᴴ+
      encodingFiber (I := I) true*blockEntry M true true*(encodingFiber (I := I) true)ᴴ := by
  ext ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;>
    simp [blockEntry,encodingFiber,Matrix.mul_apply,Matrix.conjTranspose_apply,
      ite_and,apply_ite]

theorem embedded_norm (A : Matrix I I ℂ) (b d : Bool) :
    ‖encodingFiber (I := I) b*A*(encodingFiber (I := I) d)ᴴ‖ ≤ ‖A‖ := by
  have hb : ‖encodingFiber (I := I) b‖ ≤ 1 := isometry_norm_le (encodingFiber_isIsometry b)
  have hd : ‖(encodingFiber (I := I) d)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le (encodingFiber_isIsometry d)
  have hleft : ‖encodingFiber (I := I) b*A‖ ≤ ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (by simpa only [one_mul] using! mul_le_mul_of_nonneg_right hb (norm_nonneg A))
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using! mul_le_mul hleft hd (norm_nonneg _) (norm_nonneg A))

theorem norm_le_blocks (M : Matrix (Bool × I) (Bool × I) ℂ) :
    ‖M‖ ≤ ‖blockEntry M false false‖+‖blockEntry M false true‖+
      ‖blockEntry M true false‖+‖blockEntry M true true‖ := by
  let T (b d : Bool) : Matrix (Bool × I) (Bool × I) ℂ :=
    encodingFiber (I := I) b*blockEntry M b d*(encodingFiber (I := I) d)ᴴ
  have he : M=T false false+T false true+T true false+T true true := decomposition M
  have h00 : ‖T false false‖ ≤ ‖blockEntry M false false‖ := embedded_norm (blockEntry M false false) false false
  have h01 : ‖T false true‖ ≤ ‖blockEntry M false true‖ := embedded_norm (blockEntry M false true) false true
  have h10 : ‖T true false‖ ≤ ‖blockEntry M true false‖ := embedded_norm (blockEntry M true false) true false
  have h11 : ‖T true true‖ ≤ ‖blockEntry M true true‖ := embedded_norm (blockEntry M true true) true true
  have h1 : ‖T false false+T false true‖ ≤ ‖T false false‖+‖T false true‖ := norm_add_le _ _
  have h2 : ‖T false false+T false true+T true false‖ ≤ ‖T false false+T false true‖+‖T true false‖ := norm_add_le _ _
  have h3 : ‖T false false+T false true+T true false+T true true‖ ≤
      ‖T false false+T false true+T true false‖+‖T true true‖ := norm_add_le _ _
  have hsum : ‖T false false+T false true+T true false+T true true‖ ≤
      ‖blockEntry M false false‖+‖blockEntry M false true‖+‖blockEntry M true false‖+‖blockEntry M true true‖ := by
    linarith only [h00,h01,h10,h11,h1,h2,h3]
  rwa [← he] at hsum

omit [Fintype I] [DecidableEq I] in
theorem block_sub (M N : Matrix (Bool × I) (Bool × I) ℂ) (b d : Bool) :
    blockEntry (M-N) b d=blockEntry M b d-blockEntry N b d := rfl

omit [Fintype I] [DecidableEq I] in
theorem block_adjoint (M : Matrix (Bool × I) (Bool × I) ℂ) (b d : Bool) :
    blockEntry Mᴴ b d=(blockEntry M d b)ᴴ := rfl

#print axioms decomposition
#print axioms norm_le_blocks
end Qatlib.ParityBlockNormCandidate
