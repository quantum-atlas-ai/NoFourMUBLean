import QatlibOpenQuestions.Concepts.ResolventCompiler.FourArmShiftWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.WholeWalkSourceLift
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
/-! OQ source-PR candidate. The four-arm shift compiles through the same
actual controlled-U word and public initialized frame, paying all source
queries. Its target is (I-Z0 M) at scale4; no free SELECT is assumed. -/
set_option autoImplicit false
namespace Qatlib.CompiledFourArmShiftCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open WholeWalkSourceLiftCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def program (Z : Matrix H H ℂ) (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (body : List (AdjointStep X)) :=
  InitializedWordCompilerCandidate.program (parallelFrame (Fin 4) L) (parallelFrame_isometry _ L hL)
    ((parallelWiring (Fin 4)).word body) (FourArmShiftWordCandidate.program Z)

noncomputable def successFrame (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ) :
    Matrix (Fin 4 × X) I ℂ :=
  parallelFrame (Fin 4) L * (tagFrame (0 : Fin 4) (encodingFiber (I := H) false) * F)

theorem compiled_shift (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*controlOracle U)
    (Z : Matrix H H ℂ) (hZ : Z ∈ Matrix.unitaryGroup H ℂ)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (Z₀ M : Matrix I I ℂ)
    (hZF : Fᴴ*Z=Z₀*Fᴴ) (hM : compress F U F=(9/25 : ℝ) • M) :
    let cs := program Z L hL body
    let R := successFrame L F
    let O := parallelOracle (J := Fin 4) Q
    WellFormedAdjointCircuit cs ∧ BlockEncoding (1-Z₀*M) (evaluate O cs) R R 4 0 ∧
      adjointQueryCount cs=adjointQueryCount body ∧ adjointGateCount cs=adjointGateCount body+5 ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+5 := by
  try dsimp only
  let w := parallelWiring (H := X) (Fin 4)
  let E := parallelFrame (Fin 4) L
  let R₀ := tagFrame (0 : Fin 4) (encodingFiber (I := H) false)
  let src := parallelOracle (J := Fin 4) (controlOracle U)
  let outer := FourArmShiftWordCandidate.program Z
  have hE : IsIsometry E := parallelFrame_isometry _ L hL
  have hR₀ : IsIsometry R₀ := tagFrame_isIsometry _ _ (encodingFiber_isIsometry _)
  have houter := FourArmShiftWordCandidate.program_wellFormed Z hZ
  have hsrc : src ∈ Matrix.unitaryGroup _ ℂ := parallelOracle_unitary (controlOracle_unitary hU)
  have hlift : evaluate (w.apply Q) (w.word body)*E=E*src := by
    rw [w.word_evaluate]
    exact parallelFrame_transport (Fin 4) L _ _ he
  have hfull := InitializedWordCompilerCandidate.initialized_substitution (w.apply Q) (w.unitary Q hQ)
    (w.word body) (w.word_wellFormed body hb) E hE src hsrc hlift outer houter
  try dsimp only at hfull
  have hf : prepareLift (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 4))=encodingFiber (I := H) (0 : Fin 4) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  have hideal : compress (R₀*F) (evaluate src outer) (R₀*F)=(1/4 : ℝ) • (1-Z₀*M) := by
    calc
      _ = compress F (compress R₀ (evaluate src outer) R₀) F := by
        simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = compress F ((1/4 : ℝ) • 1-(25/36 : ℝ) • (Z*U)) F := by
        rw [FourArmShiftWordCandidate.program_corner]
      _ = compress (tagFrame (0 : Fin 4) F) (FourArmShiftCandidate.ideal Z U) (tagFrame (0 : Fin 4) F) := by
        rw [compress_tagFrame,hf,FourArmShiftCandidate.fiber_corner]
        rfl
      _ = _ := FourArmShiftCandidate.ideal_corner Z U F hF Z₀ M hZF hM
  have hc := (GuardedSourceCompilerCandidate.compress_intertwining E hE (R₀*F) _ _ hfull.2.1).trans hideal
  have hr : IsIsometry (E*(R₀*F)) := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hE (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hR₀ hF)
  have hn := FourArmShiftWordCandidate.program_counts Z
  have hbcount := w.word_counts body
  have hq : adjointQueryCount (program Z L hL body)=adjointQueryCount body := by
    exact hfull.2.2.2.1.trans (by rw [hn.1,hbcount.1,one_mul])
  have hg : adjointGateCount (program Z L hL body)=adjointGateCount body+5 := by
    exact hfull.2.2.2.2.1.trans (by rw [hn.1,hn.2.1,hbcount.2,one_mul]; omega)
  refine ⟨hfull.1,⟨hfull.1.evaluate_unitary (w.unitary Q hQ),hr,hr,by norm_num,le_rfl,?_⟩,
    hq,hg,evaluate_adjointCircuit _ _,?_,?_⟩
  · change ‖(1-Z₀*M)-(4 : ℝ) •
      compress (E*(R₀*F)) (evaluate (w.apply Q)
        (InitializedWordCompilerCandidate.program E hE (w.word body) outer)) (E*(R₀*F))‖ ≤ 0
    rw [hc]
    norm_num [smul_smul]
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms compiled_shift
end Qatlib.CompiledFourArmShiftCandidate
