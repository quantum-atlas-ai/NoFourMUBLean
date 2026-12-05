import QatlibOpenQuestions.Concepts.ResolventCompiler.SeparatedMatrixCertificate
import QatlibOpenQuestions.Concepts.ResolventCompiler.GridLengthSchedule
import QatlibOpenQuestions.Concepts.ResolventCompiler.MomentBoundGridConsumer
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
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.TaylorBounds
open Qatlib.Concepts.CoherentSim.TaylorEncoding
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
/-! OQ source-PR candidate. A public integer grid schedule and separated
similarity certificate feed the actual finite original-source projector
word. No power inverse, moment, node or whole inverse-norm premise is
left to its caller. Similarity data occur only in proof/target, not the
program, known gates or output frames. Physical/CARE transport is separate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 16384
namespace Qatlib.SeparatedGridConsumerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ReciprocalChebyshevDataCandidate DilationReciprocalErrorCandidate FiniteGridInverseCandidate
open GridLengthScheduleCandidate SeparatedMatrixCertificateCandidate

variable {S Y X H I : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem actual_projector_consumer (D p : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hD : 1 ≤ δ*(D : ℝ)) (e : S × (Bool × Y) ≃ X)
    (O : Matrix Y Y ℂ) (hO : O ∈ Matrix.unitaryGroup Y ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X (Bool × H) ℂ) (hL : IsIsometry L)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate ((layout e).apply (controlOracle O)) body*L=L*controlOracle U)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (M : Matrix I I ℂ)
    (hcorner : compress F U F=(9/25 : ℝ) • M)
    (V W : Matrix I I ℂ) (lam : I → ℂ) (inside : I → Bool)
    (hdiag : M=DiagonalSimilarityCandidate.lift V W lam)
    (hVW : V*W=1) (hWV : W*V=1) (hκ : ‖V‖*‖W‖ ≤ 6)
    (hsep : ∀ i, SeparatedScalarCertificateCandidate.Separated δ (inside i) (lam i)) :
    let s := gridBits D p
    let P := projector V W inside
    let J := cutoffJ (kappa s) (p+1)
    let cs := FiniteGridInverseCandidate.program s p p e L hL F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × (Reg s × (Reg s × (Fin 4 × (Reg s × S))))) (controlOracle O))
    let R := PrimitiveReciprocalWalkCandidate.successFrame J (GridSourceLayoutCandidate.sourceEquiv s e)
      (FiniteGridInverseCandidate.inputFrame s L F)
    let S₀ : ℝ := mass (cutoffB (kappa s) (p+1)) J
    let γ := S₀/(4*(2 : ℝ)^s)
    P*P=P ∧ M*P=P*M ∧ 2^s < 2*D*(p+6) ∧ WellFormedAdjointCircuit cs ∧
      BlockEncoding P (evaluate Q cs) (FiniteGridProjectorCandidate.outputFrame s (R*dilationRightᴴ))
        (FiniteGridProjectorCandidate.outputFrame s (R*dilationLeftᴴ)) γ (((2 : ℝ)^p)⁻¹) ∧
      γ ≤ 2688*((p+Nat.clog 2 (kappa s)+9 : ℕ) : ℝ) ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*
        (2*(adjointGateCount body+5+2*FramedNumericalFourierCandidate.gateBound s+3*s)+8*adjointQueryCount body+2) := by
  try dsimp only
  let s := gridBits D p
  have hn : 0 < (2 : ℕ)^s := pow_pos (by decide) _
  have hsch := schedule δ hδ hδ1 D p hD
  have hε : ((2 : ℝ)^p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs := spectral_certificate M V W lam inside hdiag hVW hWV hκ (2^s) hn
    δ (((2 : ℝ)^p)⁻¹) hδ hδ1 hε hsch.2 hsch.1 hsep
  try dsimp only at hs
  rcases hs with ⟨hB,hm,hR,hP,hPP,hMP⟩
  have hDpos : 0 < D := by
    by_contra h
    have hzero : D=0 := by omega
    norm_num [hzero] at hD
  have hcount := count_upper D p hDpos
  refine ⟨hPP,hMP,hcount,?_⟩
  exact MomentBoundGridConsumerCandidate.actual_projector_consumer s p e O hO body hb L hL U hU he F hF M hcorner
    (powerInverse V W lam (2^s)) (projector V W inside) hB hm (by simpa using! hR) hP

#print axioms actual_projector_consumer
end Qatlib.SeparatedGridConsumerCandidate
