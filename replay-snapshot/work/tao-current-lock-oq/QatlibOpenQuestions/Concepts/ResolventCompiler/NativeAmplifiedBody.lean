import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSymmetrization
import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
import Qatlib.Concepts.NonNormalSpec.ResolventWord.NativeThresholdIntegralConsumer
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
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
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
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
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
OQ candidate retained for Dev review. This finite matrix-macro baseline uses
public rational gain and retains the native phase backend's expensive search.
Known S, elementary synthesis, routing and physical source guarantees remain
paid inputs; the original CARE chain and linear-gain efficiency are not proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Qatlib.NativeAmplifiedBodyCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.NativeNumerics.PhaseSynthesis CompletedSignalCandidate
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis ActualSymmetrizationCandidate WiredAdjointWordCandidate

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def rawLift (O : Matrix (K × I) (K × I) ℂ) :
    Matrix ((Bool × K) × I) ((Bool × K) × I) ℂ :=
  relabelGate (Equiv.prodAssoc Bool K I).symm (parallelOracle (J := Bool) O)

/-- The real-part spectator does not require an extra controlled black box. -/
noncomputable def rawControlLift (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Bool × ((Bool × K) × I)) (Bool × ((Bool × K) × I)) ℂ :=
  relabelGate (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodAssoc Bool K I).symm)
    (relabelGate (controlSpectatorEquiv Bool (K × I)).symm (parallelOracle (J := Bool) C))

omit [Fintype K] [Fintype I] in
theorem rawControlLift_eq (O : Matrix (K × I) (K × I) ℂ) :
    rawControlLift (controlOracle O)=controlOracle (rawLift O) := by
  have hc : relabelGate (controlSpectatorEquiv Bool (K × I)).symm
      (parallelOracle (J := Bool) (controlOracle O)) =
      controlOracle (parallelOracle (J := Bool) O) := (controlOracle_parallelOracle O).symm
  rw [rawControlLift,hc]
  ext ⟨b,⟨s,k⟩,i⟩ ⟨c,⟨t,l⟩,j⟩
  cases b <;> cases c <;>
    simp [rawLift,controlOracle,select,relabelGate,Matrix.reindex_apply,
      Matrix.submatrix_apply,Matrix.one_apply,and_assoc]

/-- A small paid discrepancy to a physical contraction already places the
actual source inside the amplification window; no ideal-source substitution. -/
theorem native_window_of_bias (γ : ℚ) (hγ : 1≤γ) (A H : Matrix I I ℂ)
    (η : ℝ) (hH : ‖H‖≤1/2) (he : ‖(γ : ℂ) • A-H‖≤η) (hη : η≤1/4) :
    ‖A‖≤(3/4 : ℝ)/(γ : ℝ) := by
  have hγr : (1 : ℝ)≤γ := by exact_mod_cast hγ
  have hγpos : (0 : ℝ)<γ := by linarith
  have hs : ‖(γ : ℂ) • A‖=(γ : ℝ)*‖A‖ := by
    rw [norm_smul,Complex.norm_ratCast,abs_of_pos hγpos]
  have hn := norm_add_le ((γ : ℂ) • A-H) H
  rw [sub_add_cancel,hs] at hn
  apply (le_div_iff₀ hγpos).mpr
  nlinarith

theorem scaled_source_bias (γ : ℚ) (hγ : 0≤γ) (A B : Matrix I I ℂ)
    (ξ : ℝ) (he : ‖A-B‖≤ξ) : ‖(γ : ℂ) • A-(γ : ℂ) • B‖≤(γ : ℝ)*ξ := by
  have hγr : (0 : ℝ)≤γ := by exact_mod_cast hγ
  rw [← smul_sub,norm_smul,Complex.norm_ratCast,abs_of_nonneg hγr]
  exact mul_le_mul_of_nonneg_left he hγr

/-- Public zero-frame bookends and tensor association. The old real-part flag
remains in the actual workspace and in every later fresh source slot. -/
noncomputable def preparedWord (cs : List (AdjointStep (Bool × (K × I)))) :
    List (AdjointStep ((Bool × K) × I)) :=
  (relabelWiring (Equiv.prodAssoc Bool K I).symm).word
    ([.gate (prepareRegister (I := K × I) labelPrepare)ᴴ] ++ cs ++
      [.gate (prepareRegister (I := K × I) labelPrepare)])

theorem preparedWord_properties (cs : List (AdjointStep (Bool × (K × I))))
    (hcs : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (preparedWord cs) ∧
      adjointQueryCount (preparedWord cs)=adjointQueryCount cs ∧
      adjointGateCount (preparedWord cs)=adjointGateCount cs+2 := by
  have hp := prepareRegister_unitary (I := K × I) labelPrepare_unitary
  have hl : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := K × I) labelPrepare)ᴴ] : List (AdjointStep (Bool × (K × I)))) := by
    simpa using! adjoint_unitary hp
  have hr : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := K × I) labelPrepare)] : List (AdjointStep (Bool × (K × I)))) := by
    simpa using! hp
  have hw := (relabelWiring (Equiv.prodAssoc Bool K I).symm).word_wellFormed _
    ((hl.append hcs).append hr)
  have hc := (relabelWiring (Equiv.prodAssoc Bool K I).symm).word_counts
    ([.gate (prepareRegister (I := K × I) labelPrepare)ᴴ] ++ cs ++
      [.gate (prepareRegister (I := K × I) labelPrepare)])
  refine ⟨hw,?_,?_⟩
  · simpa [adjointQueryCount] using! hc.1
  · have hg : adjointGateCount (preparedWord cs)=
        adjointGateCount ([.gate (prepareRegister (I := K × I) labelPrepare)ᴴ] ++ cs ++
          [.gate (prepareRegister (I := K × I) labelPrepare)]) := hc.2
    simp only [adjointGateCount_append,adjointGateCount] at hg
    omega

theorem preparedWord_compress (O : Matrix (K × I) (K × I) ℂ)
    (cs : List (AdjointStep (Bool × (K × I)))) (seed : K) :
    compress (encodingFiber (false,seed)) (evaluate (rawLift O) (preparedWord cs))
      (encodingFiber (false,seed)) =
      compress (averageFrame (encodingFiber seed)) (evaluate (parallelOracle O) cs)
        (averageFrame (encodingFiber seed)) := by
  rw [preparedWord,rawLift]
  rw [show relabelGate (Equiv.prodAssoc Bool K I).symm (parallelOracle O) =
    (relabelWiring (Equiv.prodAssoc Bool K I).symm).apply (parallelOracle O) from rfl,
    Wiring.word_evaluate]
  change compress _ (relabelGate (Equiv.prodAssoc Bool K I).symm _) _ = _
  rw [tensor_corner]
  simp only [evaluate_append,evaluate,instructionMatrix,Matrix.mul_one]
  calc
    _ = compress (prepareRegister (I := K × I) labelPrepare * tagFrame false (encodingFiber (I := I) seed))
        (evaluate (parallelOracle O) cs)
        (prepareRegister (I := K × I) labelPrepare * tagFrame false (encodingFiber (I := I) seed)) := by
      simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [label_prepare_frame (encodingFiber (I := I) seed)]

/-- Same-run finite native producer, retaining its weaker gamma^8 degree
guarantee and non-polynomial search counters; this is not the analytic linear
amplifier or a polynomial-time classical phase-production theorem. -/
theorem native_zero_frame_body
    (A : Matrix I I ℂ) (O : Matrix (K × I) (K × I) ℂ) (seed : K)
    (henc : ProjectedUnitaryEncoding A O (encodingFiber seed) (encodingFiber seed))
    (γ δ τ : ℚ) (hγ : 1≤γ) (hδ : 0<δ) (hδ1 : δ≤1/2) (hτ : 0<τ) (hτ1 : τ≤1/2)
    (hA : ‖A‖≤(1-(δ : ℝ))/(γ : ℝ)) :
    let D := nativeAmplifierDegree γ δ τ
    let result := nativeAmplifierPhaseResult γ δ τ
    let N := 2 ^ phaseGridBits D (phaseToleranceBits (τ/2))
    ∃ data : PhaseData, result.value=some data ∧
      let cs := computedPhaseWord (rangeProjector (encodingFiber (I := I) seed))
        (rangeProjector (encodingFiber (I := I) seed)) data
      let body := preparedWord cs
      WellFormedAdjointCircuit body ∧
        adjointQueryCount body=D ∧ adjointGateCount body=D+3 ∧
        BlockEncoding ((γ : ℂ) • A) (evaluate (rawLift O) body)
          (encodingFiber (false,seed)) (encodingFiber (false,seed)) 1 (τ : ℝ) ∧
        (D : ℝ)≤1+8192*(γ : ℝ)^8/(δ : ℝ)^4*(nativeAmplifierLogBudget γ δ τ : ℝ)^2 ∧
        1≤result.tested ∧ result.tested≤1+N^(D+1) ∧
        result.responseRounds=result.tested*D ∧
        result.coefficientVisits=result.tested*(D+1) ∧
        (result.backendCalls=0 ∧ result.tableMultiplications=0 ∨
          result.backendCalls=1 ∧ result.tableMultiplications=N-1) := by
  obtain ⟨data,hdata,hw,hq,hg,hblock,hdegree,htlow,htupper,hr,hv,ht⟩ :=
    nativeAmplifier_query_consumer (K × I) I I A O (encodingFiber seed) (encodingFiber seed)
      γ δ τ henc hγ hδ hδ1 hτ hτ1 hA
  have hp := preparedWord_properties _ hw
  refine ⟨data,hdata,hp.1,?_,?_,?_,hdegree,htlow,htupper,hr,hv,ht⟩
  · exact hp.2.1.trans hq
  · rw [hp.2.2,hg]
  · refine ⟨hp.1.evaluate_unitary
      (relabelGate_mem_unitary (parallelOracle_unitary henc.unitary) _),
      encodingFiber_isIsometry _,encodingFiber_isIsometry _,by norm_num,hblock.error_nonneg,?_⟩
    rw [preparedWord_compress]
    exact hblock.error_le

end Qatlib.NativeAmplifiedBodyCandidate
