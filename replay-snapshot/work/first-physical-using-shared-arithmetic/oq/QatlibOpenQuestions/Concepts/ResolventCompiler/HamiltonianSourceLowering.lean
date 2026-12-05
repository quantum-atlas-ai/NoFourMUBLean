import QatlibOpenQuestions.Concepts.ResolventCompiler.HamiltonianFromSkewWord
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
OQ source-PR candidate. A concrete spectator/reindex layout of the supplied
controlled source is propagated through the drift and Gram flags. Only one
new AND scratch is initialized for the complete outer word. All old work and
the logical Hamiltonian branch are retained; each source call is still paid.
For the access interpretation, body gates and the layout/parity/coefficients
must be produced from public data. WellFormed alone proves only unitarity.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.HamiltonianSourceLoweringCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open HamiltonianFromSkewWordCandidate SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

abbrev Spectators (S : Type) := Bool × (Bool × (Bool × (Bool × S)))

local instance spectatorsDecidableEq (S : Type) [DecidableEq S] :
    DecidableEq (Spectators S) := inferInstance

def expandedEquiv {S H K I : Type} (e : S × (Bool × H) ≃ K × I) :
    Spectators S × (Bool × H) ≃ Middle K I :=
  composeEquiv
    (composeEquiv
      (composeEquiv
        (composeEquiv e (SkewSourceFrontCandidate.sourceLayout K I))
        (leftEquiv K Bool (Bool × I)))
      (Equiv.prodAssoc Bool (K × Bool) (Bool × I)).symm)
    (leftEquiv (DriftWork K) Bool (Bool × I))

variable {S H K I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem expanded_query (e : S × (Bool × H) ≃ K × I) (C : Matrix (Bool × H) (Bool × H) ℂ) :
    middleQuery ((layout e).apply C)=(layout (expandedEquiv e)).apply C := by
  change (layout (leftEquiv (DriftWork K) Bool (Bool × I))).apply
    ((layout (Equiv.prodAssoc Bool (K × Bool) (Bool × I)).symm).apply
      ((layout (leftEquiv K Bool (Bool × I))).apply
        ((layout (SkewSourceFrontCandidate.sourceLayout K I)).apply ((layout e).apply C))))=_
  rw [layout_comp_apply e (SkewSourceFrontCandidate.sourceLayout K I)]
  rw [layout_comp_apply (composeEquiv e (SkewSourceFrontCandidate.sourceLayout K I))
    (leftEquiv K Bool (Bool × I))]
  rw [layout_comp_apply
    (composeEquiv (composeEquiv e (SkewSourceFrontCandidate.sourceLayout K I)) (leftEquiv K Bool (Bool × I)))
    (Equiv.prodAssoc Bool (K × Bool) (Bool × I)).symm]
  rw [layout_comp_apply]
  rfl

noncomputable def program (e : S × (Bool × H) ≃ K × I) (cs : ℚ × ℚ) (parity : I → Bool)
    (body : List (AdjointStep (K × I))) : List (AdjointStep (Extended (Spectators S × H))) :=
  loweredWord (expandedEquiv e) (word cs parity body)

noncomputable def frame (e : S × (Bool × H) ≃ K × I) (k : K) :
    Matrix (Extended (Spectators S × H)) (Bool × I) ℂ :=
  loweredFrame (expandedEquiv e)*tagFrame false (encodingFiber (middleSeed k))

theorem lowered_consumer (e : S × (Bool × H) ≃ K × I)
    (cs : ℚ × ℚ) (hcs : cs.1^2+cs.2^2=1) (parity : I → Bool)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (N : Matrix I I ℂ) (hN : Nᴴ= -N) (k : K)
    (henc : ProjectedUnitaryEncoding N (evaluate ((layout e).apply (controlOracle O)) body)
      (encodingFiber k) (encodingFiber k)) :
    WellFormedAdjointCircuit (program e cs parity body) ∧
      ProjectedUnitaryEncoding (target cs.1 parity N)
        (evaluate (loweredQuery (S := Spectators S) (controlOracle O)) (program e cs parity body))
        (frame e k) (frame e k) ∧
      adjointQueryCount (program e cs parity body)=adjointQueryCount body ∧
      adjointGateCount (program e cs parity body)=adjointGateCount body+2*adjointQueryCount body+7 ∧
      adjointQueryCount (adjointCircuit (program e cs parity body))=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit (program e cs parity body))=
        adjointGateCount body+2*adjointQueryCount body+7 := by
  have hq := (layout e).unitary (controlOracle O) (controlOracle_unitary hO)
  have hm := middle_consumer cs hcs parity _ hq body hb N hN k henc
  have hl := loweredWord_semantics (expandedEquiv e) (word cs parity body) hm.1 O hO
  have he : ProjectedUnitaryEncoding (target cs.1 parity N)
      (evaluate (loweredQuery (S := Spectators S) (controlOracle O)) (program e cs parity body))
      (frame e k) (frame e k) := by
    have hu : loweredQuery (S := Spectators S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
      rw [loweredQuery_eq]
      exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
    have hi := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hl.2.1 hm.2.1.left_isometry
    refine ⟨hl.1.evaluate_unitary hu,hi,hi,?_⟩
    have hc := GuardedSourceCompilerCandidate.compress_intertwining _ hl.2.1
      (tagFrame false (encodingFiber (middleSeed k))) _ _ hl.2.2.1
    have hh := hm.2.1.encoded
    rw [expanded_query] at hh
    exact hc.trans hh
  have hc : adjointQueryCount (program e cs parity body)=adjointQueryCount body :=
    hl.2.2.2.1.trans hm.2.2.1
  have hg : adjointGateCount (program e cs parity body)=
      adjointGateCount body+2*adjointQueryCount body+7 := by
    exact hl.2.2.2.2.trans (by rw [hm.2.2.1,hm.2.2.2]; omega)
  exact ⟨hl.1,he,hc,hg,by simpa using! hc,by simpa using! hg⟩

#print axioms expanded_query
#print axioms lowered_consumer
end Qatlib.HamiltonianSourceLoweringCandidate
