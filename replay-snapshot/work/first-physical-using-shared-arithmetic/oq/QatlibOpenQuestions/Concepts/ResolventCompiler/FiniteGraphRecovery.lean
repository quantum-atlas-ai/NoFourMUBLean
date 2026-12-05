import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInverseLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceProduct
import QatlibOpenQuestions.Concepts.ResolventCompiler.EncodedGraphColumns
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
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ source-PR candidate. An approximate graph-kernel projector word
feeds its actual complete second column to the finite inverse compiler,
then composes with its actual first column. All queries return to the
same original controlled source, and the final negative phase is paid. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
namespace Qatlib.FiniteGraphRecoveryCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open ControlledSourceLoweringCandidate ReciprocalChebyshevDataCandidate
open SharedSourceLayoutCandidate EncodedGraphColumnsCandidate
open scoped Matrix.Norms.L2Operator

abbrev Cut (κ p : ℕ) := cutoffJ κ (p+1)
abbrev Shared (S H : Type) (κ p : ℕ) :=
  (FiniteInverseLayoutCandidate.Spectators S (Cut κ p) × S) × (Bool × H)
abbrev Work (S H : Type) (κ p : ℕ) := Shared S H κ p ⊕ Shared S H κ p

variable {S H G I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

local instance extendedDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

noncomputable def inverseFrame (κ p : ℕ) (e : S × (Bool × H) ≃ G)
    (F R : Matrix G (Bool × I) ℂ) :=
  RectangularReciprocalWalkCandidate.successFrame (Cut κ p) e F (R*encodingFiber true)

noncomputable def program (κ p : ℕ) (e : S × (Bool × H) ≃ G) (s : S)
    (F R : Matrix G (Bool × I) ℂ) (body : List (AdjointStep G)) :
    List (AdjointStep (Work S H κ p)) :=
  SharedSourceProductCandidate.program (FiniteInverseLayoutCandidate.sourceEquiv S H (Cut κ p)) e
    (FiniteInverseLayoutCandidate.seed (Cut κ p) s) s F
    (inverseFrame κ p e F R*dilationLeftᴴ)
    (FinitePseudoinverseSourceCandidate.program κ p e F (R*encodingFiber true) body) body

noncomputable def leftFrame (κ p : ℕ) (e : S × (Bool × H) ≃ G) (s : S)
    (F R : Matrix G (Bool × I) ℂ) : Matrix (Work S H κ p) I ℂ :=
  let E : Matrix (Shared S H κ p) (FiniteInverseLayoutCandidate.Work S H (Cut κ p)) ℂ :=
    seedFrame (leftEquiv (T := S) (FiniteInverseLayoutCandidate.sourceEquiv S H (Cut κ p))) s
  let L : Matrix (FiniteInverseLayoutCandidate.Work S H (Cut κ p)) I ℂ :=
    inverseFrame κ p e F R*dilationRightᴴ
  dilationRightᴴ*(E*L)

noncomputable def rightFrame (κ p : ℕ) (e : S × (Bool × H) ≃ G) (s : S)
    (R : Matrix G (Bool × I) ℂ) : Matrix (Work S H κ p) I ℂ :=
  let E : Matrix (Shared S H κ p) G ℂ :=
    seedFrame (rightEquiv (S := FiniteInverseLayoutCandidate.Spectators S (Cut κ p)) e)
      (FiniteInverseLayoutCandidate.seed (Cut κ p) s)
  let R₀ : Matrix G I ℂ := R*encodingFiber false
  dilationLeftᴴ*(E*R₀)

noncomputable def query (κ p : ℕ) (U : Matrix H H ℂ) : Matrix (Work S H κ p) (Work S H κ p) ℂ :=
  TwoFrameBridgeCandidate.doubledWiring.apply
    (parallelOracle (J := FiniteInverseLayoutCandidate.Spectators S (Cut κ p) × S) (controlOracle U))

theorem actual_graph_recovery (κ p : ℕ) (hκ : 2 ≤ κ)
    (e : S × (Bool × H) ≃ G) (s : S) (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body)
    (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*GraphColumnRecoveryCandidate.graph X=0)
    (hrow : GraphColumnRecoveryCandidate.row X*P=GraphColumnRecoveryCandidate.row X) (hX : ‖X‖ ≤ 3)
    (F R : Matrix G (Bool × I) ℂ) (γ η : ℝ)
    (henc : BlockEncoding P (evaluate ((layout e).apply (controlOracle U)) body) F R γ η)
    (hη : η ≤ 1/8) (hκγ : 8*γ ≤ κ) :
    let cs := program κ p e s F R body
    let Q := query (S := S) κ p U
    let mass₀ : ℝ := mass (cutoffB κ (p+1)) (Cut κ p)
    WellFormedAdjointCircuit cs ∧
      BlockEncoding X (evaluate Q cs) (leftFrame κ p e s F R) (rightFrame κ p e s R)
        mass₀ (((2 : ℝ)^p)⁻¹+32*η) ∧
      mass₀ ≤ 4*(Cut κ p : ℝ) ∧
      adjointQueryCount cs=(4*Cut κ p+3)*adjointQueryCount body ∧
      adjointGateCount cs=10*Cut κ p+7+
        (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(4*Cut κ p+3)*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=10*Cut κ p+7+
        (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body := by
  try dsimp only
  let V := evaluate ((layout e).apply (controlOracle U)) body
  let A := sourceColumn V F R true
  have hc := actual_column_certificate P X hgraph hrow hX V F R γ η henc hη κ hκ hκγ
  have hi := FinitePseudoinverseSourceCandidate.finite_pseudoinverse_consumer κ p hκ e
    F (R*encodingFiber true) henc.left_isometry hc.1 U hU body hb A rfl (fun i _ => (hc.2.2.2.1 i).2)
  try dsimp only at hi
  rw [FiniteInverseLayoutCandidate.source_query] at hi
  have hp := SharedSourceProductCandidate.negative_product
    (FiniteInverseLayoutCandidate.sourceEquiv S H (Cut κ p)) e
    (FiniteInverseLayoutCandidate.seed (Cut κ p) s) s (controlOracle U) (controlOracle_unitary hU)
    (FinitePseudoinverseSourceCandidate.program κ p e F (R*encodingFiber true) body) body hi.1 hb
    (inverseFrame κ p e F R*dilationRightᴴ) (inverseFrame κ p e F R*dilationLeftᴴ) F
    (R*encodingFiber false) henc.left_isometry
    (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul henc.right_isometry (encodingFiber_isIsometry false))
    (matrixPseudoinverse A) (mass (cutoffB κ (p+1)) (Cut κ p) : ℝ) (((2 : ℝ)^p)⁻¹) hi.2.1
  try dsimp only at hp
  have ht : BlockEncoding X
      (evaluate (query (S := S) κ p U) (program κ p e s F R body))
      (leftFrame κ p e s F R) (rightFrame κ p e s R)
      (mass (cutoffB κ (p+1)) (Cut κ p) : ℝ) (((2 : ℝ)^p)⁻¹+32*η) := by
    apply hp.2.1.perturb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) henc.error_nonneg)
    simpa only [norm_sub_rev] using! hc.2.2.2.2
  have hq : adjointQueryCount (program κ p e s F R body)=(4*Cut κ p+3)*adjointQueryCount body := by
    rw [show adjointQueryCount (program κ p e s F R body)=_ from hp.2.2.1,hi.2.2.2.1]
    ring
  have hg : adjointGateCount (program κ p e s F R body)=10*Cut κ p+7+
      (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body := by
    rw [show adjointGateCount (program κ p e s F R body)=_ from hp.2.2.2.1,hi.2.2.2.2.1]
    dsimp only [Cut]
    omega
  exact ⟨hp.1,ht,hi.2.2.1,hq,hg,hp.2.2.2.2.1,
    by simpa only [adjointQueryCount_adjointCircuit] using! hq,
    by simpa only [adjointGateCount_adjointCircuit] using! hg⟩

#print axioms actual_graph_recovery
end Qatlib.FiniteGraphRecoveryCandidate
