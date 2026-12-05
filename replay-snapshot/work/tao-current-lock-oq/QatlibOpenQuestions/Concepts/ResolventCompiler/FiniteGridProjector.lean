import QatlibOpenQuestions.Concepts.ResolventCompiler.GridInverseExtraction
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
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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
/-! OQ source-PR candidate. The same finite source word now has actual
grid-zero output frames and its returned scale S/(4n). An explicit ideal
inverse/grid-zero certificate supplies the projector target; no new
spectral fact or physical-target identification is assumed silently. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
namespace Qatlib.FiniteGridProjectorCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ReciprocalChebyshevDataCandidate DilationReciprocalErrorCandidate FiniteGridInverseCandidate

variable {S Y X H I : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def outputFrame {K : Type} (s : ℕ) (V : Matrix K (Reg s × I) ℂ) : Matrix K I ℂ :=
  V*encodingFiber (I := I) (ZeroStr s)

theorem quarter_budget (s p : ℕ) :
    ((2 : ℝ)^p)⁻¹/(4*(2 : ℝ)^s)+(((2 : ℝ)^p)⁻¹/4+((2 : ℝ)^p)⁻¹/4) ≤ ((2 : ℝ)^p)⁻¹ := by
  have hn : 1 ≤ (2 : ℝ)^s := one_le_pow₀ (by norm_num)
  have hq : ((2 : ℝ)^p)⁻¹/(4*(2 : ℝ)^s) ≤ ((2 : ℝ)^p)⁻¹/4 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hε : 0 ≤ ((2 : ℝ)^p)⁻¹ := by positivity
  linarith

theorem returned_scale_bound (s p : ℕ) (m : ℝ)
    (hm : m ≤ 4*(cutoffJ (kappa s) (p+1) : ℝ)) :
    m/(4*(2 : ℝ)^s) ≤ 2688*((p+Nat.clog 2 (kappa s)+9 : ℕ) : ℝ) := by
  calc
    _ ≤ (4*(cutoffJ (kappa s) (p+1) : ℝ))/(4*(2 : ℝ)^s) :=
      div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by
      simp only [cutoffJ,lengthParameter,kappa,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      ring

theorem actual_projector_consumer (s p : ℕ) (e : S × (Bool × Y) ≃ X)
    (O : Matrix Y Y ℂ) (hO : O ∈ Matrix.unitaryGroup Y ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate ((layout e).apply (controlOracle O)) body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M)
    (B₀ : Matrix (Reg s × I) (Reg s × I) ℂ)
    (hCB : idealMatrix s M*B₀=1) (hBC : B₀*idealMatrix s M=1)
    (hB₀ : ‖B₀‖ ≤ 42*(2 : ℝ)^s) (P : Matrix I I ℂ)
    (hP : ‖(1/(2 : ℝ)^s : ℝ) • compress (encodingFiber (I := I) (ZeroStr s)) B₀ (encodingFiber (I := I) (ZeroStr s))-P‖ ≤
      ((2 : ℝ)^p)⁻¹/4) :
    let J := cutoffJ (kappa s) (p+1)
    let cs := FiniteGridInverseCandidate.program s p p e L hL F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × (Reg s × (Reg s × (Fin 4 × (Reg s × S))))) (controlOracle O))
    let R := PrimitiveReciprocalWalkCandidate.successFrame J (GridSourceLayoutCandidate.sourceEquiv s e)
      (FiniteGridInverseCandidate.inputFrame s L F)
    let S₀ : ℝ := mass (cutoffB (kappa s) (p+1)) J
    let γ := S₀/(4*(2 : ℝ)^s)
    WellFormedAdjointCircuit cs ∧
      BlockEncoding P (evaluate Q cs) (outputFrame s (R*dilationRightᴴ))
        (outputFrame s (R*dilationLeftᴴ)) γ (((2 : ℝ)^p)⁻¹) ∧
      γ ≤ 2688*((p+Nat.clog 2 (kappa s)+9 : ℕ) : ℝ) ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) := by
  try dsimp only
  obtain ⟨B,_,_,_,hd,hw,henc,hm,hq,hg,ha,hqa,hga⟩ :=
    FiniteGridInverseCandidate.actual_inverse_consumer s p p e O hO body hb L hL U hU he F hF M hM B₀ hCB hBC hB₀
  have hf := GridInverseExtractionCandidate.projector_port B B₀ P _ _ _ _ _ ((2 : ℝ)^s)
    (((2 : ℝ)^p)⁻¹/4) (((2 : ℝ)^p)⁻¹/4) (by positivity) henc
    (encodingFiber (I := I) (ZeroStr s)) (encodingFiber_isIsometry (I := I) (ZeroStr s)) hd hP
  exact ⟨hw,hf.mono (quarter_budget s p),returned_scale_bound s p _ hm,hq,hg,ha,hqa,hga⟩

#print axioms quarter_budget
#print axioms returned_scale_bound
#print axioms actual_projector_consumer
end Qatlib.FiniteGridProjectorCandidate
