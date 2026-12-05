import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualOddProjection
import QatlibOpenQuestions.Concepts.ResolventCompiler.ProjectorGuardFacts
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
OQ source-PR candidate. The scale-one raw source is skew-averaged and projected
onto the public active and odd-parity structures. There is no amplification
parameter or target-dependent gate. Each full known guard uses the public
success frame and is identity on its complement; all flags are retained.
-/
set_option autoImplicit false
namespace Qatlib.RawStructuredSourceCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral CompletedSignalCandidate WiredAdjointWordCandidate
open ActualSkewPinchCandidate ProjectorGuardFactsCandidate ParityOddProjectionCandidate
open scoped Matrix.Norms.L2Operator

abbrev First (K I : Type) := Bool × (K × I)
abbrev Second (K I : Type) := Bool × First K I
abbrev Port (K I : Type) := Bool × Second K I

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

noncomputable def firstFrame (seed : K) : Matrix (First K I) I ℂ := tagFrame false (encodingFiber seed)
noncomputable def secondFrame (seed : K) : Matrix (Second K I) I ℂ := tagFrame false (firstFrame seed)
noncomputable def frame (seed : K) : Matrix (Port K I) I ℂ := tagFrame false (secondFrame seed)

noncomputable def firstWord : List (AdjointStep (First K I)) := skewWord [.forward]

noncomputable def secondWord (seed : K) (P : Matrix I I ℂ) : List (AdjointStep (Second K I)) :=
  pinchWord (frameUnitary (firstFrame seed) (ReflectionAbout P)) firstWord

noncomputable def program (seed : K) (P Z : Matrix I I ℂ) : List (AdjointStep (Port K I)) :=
  ActualOddProjectionCandidate.word (frameUnitary (secondFrame seed) Z) (secondWord seed P)

noncomputable def query (C : Matrix (First K I) (First K I) ℂ) : Matrix (Port K I) (Port K I) ℂ :=
  parallelOracle (J := Bool) (parallelOracle (J := Bool) C)

noncomputable def actualBlock (O : Matrix (K × I) (K × I) ℂ) (seed : K) (P Z : Matrix I I ℂ) :
    Matrix I I ℂ := oddPart Z (pinch (ReflectionAbout P)
      (skewPart (compress (encodingFiber seed) O (encodingFiber seed))))

theorem raw_structured_source (O : Matrix (K × I) (K × I) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (P Z : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (hZ : Z ∈ Matrix.unitaryGroup I ℂ) (hZa : Zᴴ=Z) (hPZ : P*Z=Z*P)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hPA : P*A=A*P) (hAZ : Zᴴ*A*Z= -A)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) :
    let N := actualBlock O seed P Z
    let W := program seed P Z
    let Q := query (controlOracle O)
    let F := frame (I := I) seed
    WellFormedAdjointCircuit W ∧ ProjectedUnitaryEncoding N (evaluate Q W) F F ∧
      Nᴴ= -N ∧ P*N=N*P ∧ Z*N= -(N*Z) ∧ ‖N-A‖ ≤ ξ ∧ ‖N‖ ≤ 1 ∧
      adjointQueryCount W=2 ∧ adjointGateCount W=14 ∧
      adjointQueryCount (adjointCircuit W)=2 ∧ adjointGateCount (adjointCircuit W)=14 := by
  try dsimp only
  have hb : WellFormedAdjointCircuit ([.forward] : List (AdjointStep (K × I))) := by simp
  have hw₁ : WellFormedAdjointCircuit (firstWord (K := K) (I := I)) := skewWord_wellFormed _ hb
  have hf₁ : IsIsometry (firstFrame (I := I) seed) :=
    tagFrame_isIsometry _ _ (encodingFiber_isIsometry _)
  have hf₂ : IsIsometry (secondFrame (I := I) seed) := tagFrame_isIsometry _ _ hf₁
  have hR := reflectionAbout_unitary hP
  have hw₂ : WellFormedAdjointCircuit (secondWord seed P) :=
    pinchWord_wellFormed _ (frameUnitary_unitary _ hf₁ _ hR) _ hw₁
  have hw : WellFormedAdjointCircuit (program seed P Z) :=
    ActualOddProjectionCandidate.word_wellFormed _ (frameUnitary_unitary _ hf₂ _ hZ) _ hw₂
  have he₁ : compress (firstFrame seed) (evaluate (controlOracle O) firstWord) (firstFrame seed)=
      skewPart (compress (encodingFiber seed) O (encodingFiber seed)) := by
    exact (skewWord_compress O [.forward] (encodingFiber seed)).trans (by
      simp only [evaluate,instructionMatrix,Matrix.mul_one])
  have he₂ := actual_pinched_block (controlOracle O) (controlOracle_unitary hO)
    firstWord hw₁ (firstFrame seed) hf₁ (ReflectionAbout P) hR
  have he := ActualOddProjectionCandidate.actual_odd_block
    (parallelOracle (J := Bool) (controlOracle O)) (parallelOracle_unitary (controlOracle_unitary hO))
    (secondWord seed P) hw₂ (secondFrame seed) hf₂ Z hZ
  have he₂c : compress (secondFrame seed)
      (evaluate (parallelOracle (J := Bool) (controlOracle O)) (secondWord seed P)) (secondFrame seed)=
      pinch (ReflectionAbout P) (skewPart (compress (encodingFiber seed) O (encodingFiber seed))) := by
    exact he₂.encoded.trans (by rw [he₁])
  have henc : ProjectedUnitaryEncoding (actualBlock O seed P Z)
      (evaluate (query (controlOracle O)) (program seed P Z)) (frame seed) (frame seed) := by
    rw [he₂c] at he
    exact he
  have hn : (actualBlock O seed P Z)ᴴ= -actualBlock O seed P Z :=
    oddPart_skew _ _ (pinch_skew _ _ (skewPart_skew _))
  have hnp : P*actualBlock O seed P Z=actualBlock O seed P Z*P :=
    oddPart_commute _ _ _ hZa hPZ (pinch_commutes_projector _ _ hP)
  have hzz : Z*Z=1 := by
    have hh := Matrix.mem_unitaryGroup_iff'.mp hZ
    change Zᴴ*Z=1 at hh
    rwa [hZa] at hh
  have hnz : Z*actualBlock O seed P Z= -(actualBlock O seed P Z*Z) :=
    oddPart_anticommute _ _ hZa hzz
  have heN : ‖actualBlock O seed P Z-A‖ ≤ ξ :=
    (oddPart_error _ _ _ hZ hAZ).trans
      ((pinch_error _ _ _ hR (reflection_invariant _ _ hP hPA)).trans
        ((skewPart_error _ _ hA).trans herr))
  have hnorm : ‖actualBlock O seed P Z‖ ≤ 1 := by
    rw [← henc.encoded]
    exact l2_norm_compress_le_one henc.left_isometry henc.unitary henc.right_isometry
  have hc₁ : adjointQueryCount (firstWord (K := K) (I := I))=2 ∧
      adjointGateCount (firstWord (K := K) (I := I))=5 := by
    simpa [firstWord,adjointQueryCount,adjointGateCount] using
      (skewWord_counts ([.forward] : List (AdjointStep (K × I))))
  have hc₂ := pinchWord_counts (frameUnitary (firstFrame seed) (ReflectionAbout P)) firstWord
  have hc := ActualOddProjectionCandidate.word_counts (frameUnitary (secondFrame seed) Z) (secondWord seed P)
  have hq₂ : adjointQueryCount (secondWord seed P)=2 := hc₂.1.trans hc₁.1
  have hg₂ : adjointGateCount (secondWord seed P)=9 := hc₂.2.trans (by rw [hc₁.2])
  have hq : adjointQueryCount (program seed P Z)=2 := hc.1.trans hq₂
  have hg : adjointGateCount (program seed P Z)=14 := hc.2.trans (by rw [hg₂])
  exact ⟨hw,henc,hn,hnp,hnz,heN,hnorm,hq,hg,by simpa using hq,by simpa using hg⟩

#print axioms raw_structured_source
end Qatlib.RawStructuredSourceCandidate
