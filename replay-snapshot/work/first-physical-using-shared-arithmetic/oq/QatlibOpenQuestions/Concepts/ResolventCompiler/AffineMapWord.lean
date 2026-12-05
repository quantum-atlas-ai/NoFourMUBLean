import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualOddProjection
import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledPublicSourceWord
import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalAttenuation
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedSourceCompiler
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
OQ source-PR candidate. Fixed rational amplitudes produce I-(16/9)B at
scale 25/9 from one controlled-U word. The actual initialized control frame
is preserved by explicit known frame extensions; no full dirty equality of
the compiled query and ideal controlled U is assumed.
-/
set_option autoImplicit false
namespace Qatlib.AffineMapWordCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate RationalAttenuationCandidate

variable {X H I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def preparation : Matrix Bool Bool ℂ := RationalAttenuationCandidate.rotation (3/5) (4/5)
noncomputable def amplitude (b : Bool) : ℂ := if b then 4/5 else 3/5

theorem preparation_unitary : preparation ∈ Matrix.unitaryGroup Bool ℂ := rotation_unitary _ _ (by norm_num)

theorem preparation_frame : prepareRegister (I := H) preparation*encodingFiber false=prepareLift amplitude := by
  have hf : encodingFiber (I := H) false=prepareLift (Qatlib.Foundations.PureStateMath.Ket false) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> cases b <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [hf]
  erw [prepareRegister_mul_prepareLift]
  congr 1
  funext b
  cases b <;> norm_num [preparation,RationalAttenuationCandidate.rotation,amplitude,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

noncomputable def ideal (U : Matrix H H ℂ) : Matrix (Bool × H) (Bool × H) ℂ :=
  (prepareRegister preparation)ᴴ*ActualOddProjectionCandidate.labelSign*controlOracle U*prepareRegister preparation

theorem fiber_corner (U : Matrix H H ℂ) :
    compress (encodingFiber false) (ideal U) (encodingFiber false)=
      (9/25 : ℝ) • (1 : Matrix H H ℂ)-(16/25 : ℝ) • U := by
  have hs : ActualOddProjectionCandidate.labelSign*controlOracle U=
      select (fun b : Bool => if b then -U else 1) := by
    simp only [ActualOddProjectionCandidate.labelSign,controlOracle,parallel_select_mul]
    congr 1
    funext b
    cases b <;> simp
  have he : compress (encodingFiber false) (ideal U) (encodingFiber false)=
      compress (prepareLift amplitude) (select (fun b : Bool => if b then -U else 1)) (prepareLift amplitude) := by
    rw [← preparation_frame]
    simp only [compress,ideal]
    erw [Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc (prepareRegister preparation)ᴴ,hs]
    simp only [Matrix.mul_assoc]
    rfl
  rw [he,prepare_select_compress]
  ext i j
  norm_num [lcuMatrix,amplitude,Matrix.smul_apply,Complex.real_smul,map_ofNat]
  ring

theorem ideal_corner (U : Matrix H H ℂ) (F : Matrix H I ℂ) (hF : IsIsometry F) :
    compress (tagFrame false F) (ideal U) (tagFrame false F)=
      (9/25 : ℝ) • (1 : Matrix I I ℂ)-(16/25 : ℝ) • compress F U F := by
  have hf : prepareLift (Qatlib.Foundations.PureStateMath.Ket false)=(encodingFiber (I := H) false) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> cases b <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [compress_tagFrame,hf,fiber_corner]
  have hi : Fᴴ*F=1 := hF
  simp only [compress,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hi]

noncomputable def program (L : Matrix X (Bool × H) ℂ) (body : List (AdjointStep X)) :
    List (AdjointStep X) :=
  [.gate (frameUnitary L (prepareRegister (I := H) preparation)ᴴ),
    .gate (frameUnitary L ActualOddProjectionCandidate.labelSign)] ++ body ++
    [.gate (frameUnitary L (prepareRegister (I := H) preparation))]

omit [DecidableEq X] [DecidableEq H] in
private theorem product_intertwining (L : Matrix X (Bool × H) ℂ)
    (U V : Matrix X X ℂ) (u v : Matrix (Bool × H) (Bool × H) ℂ)
    (hu : U*L=L*u) (hv : V*L=L*v) : (U*V)*L=L*(u*v) := by
  rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,hu,Matrix.mul_assoc]

theorem program_frame (Q : Matrix X X ℂ) (body : List (AdjointStep X))
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) (U : Matrix H H ℂ)
    (he : evaluate Q body*L=L*controlOracle U) :
    evaluate Q (program L body)*L=L*ideal U := by
  have hp := frameUnitary_frame L hL (prepareRegister (I := H) preparation)
  have hs := frameUnitary_frame L hL (ActualOddProjectionCandidate.labelSign (H := H))
  have hpa := frameUnitary_frame L hL (prepareRegister (I := H) preparation)ᴴ
  have hh := product_intertwining L _ _ _ _
    (product_intertwining L _ _ _ _ (product_intertwining L _ _ _ _ hpa hs) he) hp
  simpa only [program,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,ideal,Matrix.mul_assoc] using! hh

theorem program_wellFormed (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (program L body) := by
  have hp := prepareRegister_unitary (I := H) preparation_unitary
  have hpa := frameUnitary_unitary L hL _ (adjoint_unitary hp)
  have hs := frameUnitary_unitary L hL _ (ActualOddProjectionCandidate.labelSign_unitary (H := H))
  have hpp := frameUnitary_unitary L hL _ hp
  have hl : WellFormedAdjointCircuit
      ([.gate (frameUnitary L (prepareRegister preparation)ᴴ),.gate (frameUnitary L ActualOddProjectionCandidate.labelSign)] :
        List (AdjointStep X)) := by simp [hpa,hs]
  have hr : WellFormedAdjointCircuit ([.gate (frameUnitary L (prepareRegister preparation))] : List (AdjointStep X)) := by
    simpa using! hpp
  exact (hl.append hb).append hr

omit [Fintype X] in
theorem program_counts (L : Matrix X (Bool × H) ℂ) (body : List (AdjointStep X)) :
    adjointQueryCount (program L body)=adjointQueryCount body ∧
      adjointGateCount (program L body)=adjointGateCount body+3 := by
  simp [program,adjointQueryCount,adjointGateCount]

theorem affine_consumer (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) (U : Matrix H H ℂ)
    (he : evaluate Q body*L=L*controlOracle U) (F : Matrix H I ℂ) (hF : IsIsometry F) :
    BlockEncoding ((1 : Matrix I I ℂ)-(16/9 : ℝ) • compress F U F)
      (evaluate Q (program L body)) (L*tagFrame false F) (L*tagFrame false F) (25/9) 0 := by
  have hw := program_wellFormed L hL body hb
  have hi := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hL (tagFrame_isIsometry false F hF)
  refine ⟨hw.evaluate_unitary hQ,hi,hi,by norm_num,le_rfl,?_⟩
  have hc := GuardedSourceCompilerCandidate.compress_intertwining L hL (tagFrame false F)
    _ _ (program_frame Q body L hL U he)
  rw [hc,ideal_corner U F hF]
  norm_num [smul_sub,smul_smul]

#print axioms program_frame
#print axioms program_counts
#print axioms affine_consumer
end Qatlib.AffineMapWordCandidate
