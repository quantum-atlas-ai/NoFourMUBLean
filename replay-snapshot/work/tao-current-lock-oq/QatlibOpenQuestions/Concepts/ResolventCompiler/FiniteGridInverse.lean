import QatlibOpenQuestions.Concepts.ResolventCompiler.ExpandedNativePreconditioner
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridInverseCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridSourceLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteReciprocalSource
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
/-! OQ source-PR candidate. The actual expanded finite preconditioner
word feeds the finite reciprocal compiler at public kappa=336*2^s.
The ideal inverse certificate occurs only in proof hypotheses. Both
finite grid error and reciprocal error retain their separate parameters. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
namespace Qatlib.FiniteGridInverseCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate WholeWalkSourceLiftCandidate ControlledSourceLoweringCandidate
open ReciprocalChebyshevDataCandidate DilationReciprocalErrorCandidate

variable {S Y X H I : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

def kappa (s : ℕ) : ℕ := 336*2^s

noncomputable def actualMatrix (s p : ℕ) (M : Matrix I I ℂ) : Matrix (Reg s × I) (Reg s × I) ℂ :=
  let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
  let b := GridPhasePrecisionCandidate.phaseBits s p
  let W := FramedNumericalFourierCandidate.matrix (I := I) s b
  T*(W*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.matrix s b) M)*Wᴴ)*T

noncomputable def idealMatrix (s : ℕ) (M : Matrix I I ℂ) : Matrix (Reg s × I) (Reg s × I) ℂ :=
  let T := DyadicHadamardFactorCandidate.factor s (DyadicPreconditionerWordCandidate.gridZero (I := I) s)
  let W := GridPreconditionerPerturbationCandidate.idealFourier (I := I) s
  T*(W*(1-Matrix.kroneckerMap (· * ·) (DyadicGridPhaseCandidate.ideal s) M)*Wᴴ)*T

noncomputable def inputFrame (s : ℕ) (L : Matrix X (Bool × H) ℂ) (F : Matrix H I ℂ) :=
  tagFrame (ZeroStr s) (tagFrame (ZeroStr s) (FiniteGridPreconditionerCandidate.inputFrame s L F))

noncomputable def program (s p r : ℕ) (e : S × (Bool × Y) ≃ X)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L) (F : Matrix H I ℂ)
    (body : List (AdjointStep X)) :=
  FiniteReciprocalSourceCandidate.program (kappa s) r (GridSourceLayoutCandidate.sourceEquiv s e)
    (inputFrame s L F)
    (ExpandedNativePreconditionerCandidate.program s (GridPhasePrecisionCandidate.phaseBits s p) L hL F body)

theorem actual_inverse_consumer (s p r : ℕ) (e : S × (Bool × Y) ≃ X)
    (O : Matrix Y Y ℂ) (hO : O ∈ Matrix.unitaryGroup Y ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate ((layout e).apply (controlOracle O)) body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hM : compress F U F=(9/25 : ℝ) • M)
    (B₀ : Matrix (Reg s × I) (Reg s × I) ℂ)
    (hCB : idealMatrix s M*B₀=1) (hBC : B₀*idealMatrix s M=1)
    (hB₀ : ‖B₀‖ ≤ 42*(2 : ℝ)^s) :
    let J := cutoffJ (kappa s) (r+1)
    let cs := program s p r e L hL F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × (Reg s × (Reg s × (Fin 4 × (Reg s × S))))) (controlOracle O))
    let R := PrimitiveReciprocalWalkCandidate.successFrame J (GridSourceLayoutCandidate.sourceEquiv s e) (inputFrame s L F)
    let S₀ : ℝ := mass (cutoffB (kappa s) (r+1)) J
    ∃ B : Matrix (Reg s × I) (Reg s × I) ℂ,
      actualMatrix s p M*B=1 ∧ B*actualMatrix s p M=1 ∧ ‖B‖ ≤ 84*(2 : ℝ)^s ∧
      ‖B-B₀‖/(2 : ℝ)^s ≤ ((2 : ℝ)^p)⁻¹/4 ∧
      WellFormedAdjointCircuit cs ∧
      BlockEncoding ((4 : ℝ) • B) (evaluate Q cs) (R*dilationRightᴴ) (R*dilationLeftᴴ) S₀ (((2 : ℝ)^r)⁻¹) ∧
      S₀ ≤ 4*(J : ℝ) ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) := by
  try dsimp only
  let b := GridPhasePrecisionCandidate.phaseBits s p
  let w := ExpandedNativePreconditionerCandidate.program s b L hL F body
  have hp := ExpandedNativePreconditionerCandidate.native_preconditioner s b
    ((layout e).apply (controlOracle O)) ((layout e).unitary _ (controlOracle_unitary hO))
    body hb L hL U hU he F hF M hM
  try dsimp only at hp
  have herr : ‖actualMatrix s p M-idealMatrix s M‖ ≤ ((2 : ℝ)^p)⁻¹/((2 : ℝ)^14*(2 : ℝ)^s) :=
    hp.2.2.1.trans (GridPhasePrecisionCandidate.native_budget s p)
  obtain ⟨B,hr,hl,hn,hd,hr₄,hl₄,hn₄⟩ := GridInverseCertificateCandidate.integer_grid_inverse s p
    (idealMatrix s M) B₀ (actualMatrix s p M) hCB hBC hB₀ herr
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hp.2.1.error_le)
  have hc : compress (inputFrame s L F)
      (evaluate ((layout (GridSourceLayoutCandidate.sourceEquiv s e)).apply (controlOracle O)) w)
      (inputFrame s L F)=(1/4 : ℝ) • actualMatrix s p M := by
    rw [← GridSourceLayoutCandidate.source_apply]
    dsimp only [actualMatrix,b]
    rw [heq]
    norm_num [smul_smul]
    rfl
  have hk : 2 ≤ kappa s := by
    have hs : 0 < (2 : ℕ)^s := pow_pos (by decide) _
    unfold kappa
    omega
  have hi := FiniteReciprocalSourceCandidate.finite_inverse_consumer (kappa s) r hk
    (GridSourceLayoutCandidate.sourceEquiv s e) (inputFrame s L F) hp.2.1.left_isometry O hO w hp.1
    ((1/4 : ℝ) • actualMatrix s p M) ((4 : ℝ) • B) hc hr₄ hl₄ hn₄
  try dsimp only at hi
  have hq : adjointQueryCount w=adjointQueryCount body := hp.2.2.2.2.1
  have hg : adjointGateCount w=adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s :=
    hp.2.2.2.2.2.1
  rw [hq,hg] at hi
  exact ⟨B,hr,hl,hn,hd,hi⟩

#print axioms actual_inverse_consumer
end Qatlib.FiniteGridInverseCandidate
