import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewPortTarget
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
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
namespace Qatlib.SkewSourceFrontCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate SkewPortTargetCandidate
open RationalSqrtTableCandidate
open scoped Matrix.Norms.L2Operator

def sourceLayout (K I : Type) : (Bool × (K × I)) ≃ (K × (Bool × I)) where
  toFun | (b,(k,i)) => (k,(b,i))
  invFun | (k,(b,i)) => (b,(k,i))
  left_inv _ := rfl
  right_inv _ := rfl

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def liftWiring : Wiring (K × I) (K × (Bool × I)) :=
  (relabelWiring (sourceLayout K I)).comp (parallelWiring Bool)

noncomputable def liftControl (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Bool × (K × (Bool × I))) (Bool × (K × (Bool × I))) ℂ :=
  relabelGate (Equiv.prodCongr (Equiv.refl Bool) (sourceLayout K I))
    (relabelGate (controlSpectatorEquiv Bool (K × I)).symm (parallelOracle (J := Bool) C))

noncomputable def liftControlWiring : Wiring (Bool × (K × I)) (Bool × (K × (Bool × I))) :=
  (relabelWiring (Equiv.prodCongr (Equiv.refl Bool) (sourceLayout K I))).comp
    ((relabelWiring (controlSpectatorEquiv Bool (K × I)).symm).comp (parallelWiring Bool))

theorem liftControlWiring_apply (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    liftControlWiring.apply C=liftControl C := rfl

theorem liftControl_eq (O : Matrix (K × I) (K × I) ℂ) :
    liftControl (controlOracle O)=controlOracle ((liftWiring (K := K) (I := I)).apply O) := by
  have hc : relabelGate (controlSpectatorEquiv Bool (K × I)).symm
      (parallelOracle (J := Bool) (controlOracle O))=controlOracle (parallelOracle (J := Bool) O) :=
    (controlOracle_parallelOracle O).symm
  rw [liftControl,hc]
  ext ⟨b,k,f,i⟩ ⟨c,k',f',j⟩
  cases b <;> cases c <;>
    simp [liftWiring,Wiring.comp,relabelWiring,parallelWiring,sourceLayout,controlOracle,select,
      relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.one_apply,and_assoc,and_comm]

noncomputable def phaseGate : Matrix (K × (Bool × I)) (K × (Bool × I)) ℂ :=
  (-Complex.I) • 1

noncomputable def dataGate : Matrix (K × (Bool × I)) (K × (Bool × I)) ℂ :=
  parallelOracle (J := K) (SkewPortTargetCandidate.finish (I := I))

theorem phaseGate_unitary : phaseGate (K := K) (I := I) ∈ Matrix.unitaryGroup (K × (Bool × I)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  simp [phaseGate,Matrix.conjTranspose_smul,smul_smul]

theorem dataGate_unitary : dataGate (K := K) (I := I) ∈ Matrix.unitaryGroup (K × (Bool × I)) ℂ :=
  parallelOracle_unitary (tensorGate_unitary pauliX_unitary (Submonoid.one_mem _))

/-- Two explicitly charged known macros precede one source query. The global
-i phase is retained when this entire word is controlled. -/
noncomputable def frontWord : List (AdjointStep (K × (Bool × I))) :=
  [.gate phaseGate,.gate dataGate,.forward]

theorem frontWord_wellFormed : WellFormedAdjointCircuit (frontWord (K := K) (I := I)) := by
  simp [frontWord,phaseGate_unitary,dataGate_unitary]

omit [Fintype K] [Fintype I] in
theorem frontWord_counts : adjointQueryCount (frontWord (K := K) (I := I))=1 ∧
    adjointGateCount (frontWord (K := K) (I := I))=2 := by
  simp [frontWord,adjointQueryCount,adjointGateCount]

noncomputable def frontUnitary (O : Matrix (K × I) (K × I) ℂ) :
    Matrix (K × (Bool × I)) (K × (Bool × I)) ℂ :=
  evaluate ((liftWiring (K := K) (I := I)).apply O) frontWord

theorem frontUnitary_unitary (O : Matrix (K × I) (K × I) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) :
    frontUnitary O ∈ Matrix.unitaryGroup (K × (Bool × I)) ℂ :=
  frontWord_wellFormed.evaluate_unitary (liftWiring.unitary O hO)

theorem lift_compress (O : Matrix (K × I) (K × I) ℂ) (seed : K) :
    compress (encodingFiber seed) ((liftWiring (K := K) (I := I)).apply O) (encodingFiber seed)=
      TensorGate (1 : Matrix Bool Bool ℂ) (compress (encodingFiber seed) O (encodingFiber seed)) := by
  ext ⟨b,i⟩ ⟨c,j⟩
  simp [compress_encodingFiber_eq,liftWiring,Wiring.comp,relabelWiring,parallelWiring,
    sourceLayout,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,parallelOracle_eq_kronecker,
    tensorGate_apply]

theorem data_gate_left_frame (S : Matrix (Bool × I) (Bool × I) ℂ) (seed : K) :
    (encodingFiber (I := Bool × I) seed)ᴴ*parallelOracle (J := K) S=
      S*(encodingFiber (I := Bool × I) seed)ᴴ := by
  have he : parallelOracle (J := K) Sᴴ*encodingFiber (I := Bool × I) seed=
      encodingFiber (I := Bool × I) seed*Sᴴ := by
    rw [← tagFrame_one,tag_parallel_all,Matrix.mul_one,← tag_frame_all,Matrix.one_mul]
  have hh := congrArg Matrix.conjTranspose he
  have hpa : parallelOracle (J := K) S=(parallelOracle (J := K) Sᴴ)ᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using! (parallelWiring K).adjoint Sᴴ
  simpa only [Matrix.conjTranspose_mul,← hpa,Matrix.conjTranspose_conjTranspose] using! hh

theorem front_compress (O : Matrix (K × I) (K × I) ℂ) (seed : K) :
    compress (encodingFiber seed) (frontUnitary O) (encodingFiber seed)=
      generator (compress (encodingFiber seed) O (encodingFiber seed)) := by
  simp only [frontUnitary,frontWord,evaluate,instructionMatrix,Matrix.mul_one,phaseGate,
    Matrix.smul_mul,Matrix.one_mul,compress_smul]
  have hleft : compress (encodingFiber seed) (dataGate*liftWiring.apply O) (encodingFiber seed)=
      SkewPortTargetCandidate.finish (I := I)*
        compress (encodingFiber seed) (liftWiring.apply O) (encodingFiber seed) := by
    simp only [compress,← Matrix.mul_assoc,dataGate,data_gate_left_frame]
  rw [hleft,lift_compress,SkewPortTargetCandidate.finish,tensorGate_mul,Matrix.mul_one,Matrix.one_mul]
  rfl

noncomputable def controlledWord : List (AdjointStep (Bool × (K × (Bool × I)))) :=
  controlWiring.word (frontWord (K := K) (I := I))

theorem controlledWord_wellFormed : WellFormedAdjointCircuit (controlledWord (K := K) (I := I)) :=
  controlWiring.word_wellFormed _ frontWord_wellFormed

theorem controlledWord_counts : adjointQueryCount (controlledWord (K := K) (I := I))=1 ∧
    adjointGateCount (controlledWord (K := K) (I := I))=2 := by
  have h := controlWiring.word_counts (frontWord (K := K) (I := I))
  exact ⟨h.1.trans frontWord_counts.1,h.2.trans frontWord_counts.2⟩

theorem controlledWord_evaluate (O : Matrix (K × I) (K × I) ℂ) :
    evaluate (liftControl (controlOracle O)) (controlledWord (K := K) (I := I))=
      controlOracle (frontUnitary O) := by
  rw [liftControl_eq]
  exact controlWiring.word_evaluate _ _

#print axioms front_compress
#print axioms controlledWord_evaluate
end Qatlib.SkewSourceFrontCandidate
