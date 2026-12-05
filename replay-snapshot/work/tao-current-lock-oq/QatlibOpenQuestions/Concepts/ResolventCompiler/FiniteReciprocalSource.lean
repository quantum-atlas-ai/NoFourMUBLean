import QatlibOpenQuestions.Concepts.ResolventCompiler.PrimitiveReciprocalWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.DecodedReciprocalPort
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteReciprocalPrecision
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
/-!
OQ source-PR candidate. Public integer parameters and one finite packet
produce the actual inverse encoding from the original controlled source.
The explicit inverse matrix occurs only in the correctness hypotheses;
it is not used by the word, its known gates, or its success frames.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.FiniteReciprocalSourceCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate
open ReciprocalChebyshevDataCandidate ReciprocalMatrixPolynomialCandidate
open FiniteReciprocalPrecisionCandidate DecodedReciprocalPortCandidate

variable {S H G I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

local instance secondPortDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

noncomputable def program (κ p : ℕ) (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ)
    (body : List (AdjointStep G)) :=
  PrimitiveReciprocalWalkCandidate.program (cutoffB κ (p+1)) (cutoffJ κ (p+1))
    (prepBits (cutoffJ κ (p+1)) p) e F body

theorem finite_inverse_consumer (κ p : ℕ) (hκ : 2 ≤ κ)
    (e : S × (Bool × H) ≃ G) (F : Matrix G I ℂ) (hF : IsIsometry F)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hbody : WellFormedAdjointCircuit body)
    (A B : Matrix I I ℂ) (hcorner : compress F (evaluate ((layout e).apply (controlOracle O)) body) F=A)
    (hAB : A*B=1) (hBA : B*A=1) (hB : ‖B‖ ≤ κ) :
    let J := cutoffJ κ (p+1)
    let cs := program κ p e F body
    let Q := parallelOracle (J := ExpandedReciprocalWalkCandidate.Spectators J)
      (loweredQuery (S := (Bool × Bool) × S) (controlOracle O))
    let R := PrimitiveReciprocalWalkCandidate.successFrame J e F
    let S₀ : ℝ := mass (cutoffB κ (p+1)) J
    WellFormedAdjointCircuit cs ∧
      BlockEncoding B (evaluate Q cs) (R*dilationRightᴴ) (R*dilationLeftᴴ) S₀ (((2 : ℝ)^p)⁻¹) ∧
      S₀ ≤ 4*(J : ℝ) ∧
      adjointQueryCount cs=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount cs=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(2*J+1)*(2*adjointQueryCount body) ∧
      adjointGateCount (adjointCircuit cs)=10*J+5+(2*J+1)*(2*adjointGateCount body+8*adjointQueryCount body+2) := by
  try dsimp only
  have hcuts := cutoff_basics κ (p+1) hκ
  have hx := PrimitiveReciprocalWalkCandidate.primitive_consumer (cutoffB κ (p+1))
    (cutoffJ κ (p+1)) hcuts.2.1 (prepBits (cutoffJ κ (p+1)) p) e F hF O hO body hbody
  try dsimp only at hx
  rw [hcorner] at hx
  have herr := hx.2.2.2.1
  rw [normalized_sum_real] at herr
  have hA : ‖A‖ ≤ 1 := by
    rw [← hcorner]
    exact l2_norm_compress_le_one hF (hbody.evaluate_unitary ((layout e).unitary _ (controlOracle_unitary hO))) hF
  have hinv := decoded_inverse_port A B hAB hBA κ (p+1) hκ hA hB _ hx.2.1 _ hx.2.2.1
    _ (by positivity) herr
  have hfinal := hinv.mono (total_budget κ p hκ)
  have hm : (mass (cutoffB κ (p+1)) (cutoffJ κ (p+1)) : ℝ) ≤ 4*(cutoffJ κ (p+1) : ℝ) := by
    exact_mod_cast mass_bound (cutoffB κ (p+1)) (cutoffJ κ (p+1)) hcuts.2.2.1
  exact ⟨hx.1,hfinal,hm,hx.2.2.2.2⟩

#print axioms finite_inverse_consumer
end Qatlib.FiniteReciprocalSourceCandidate
