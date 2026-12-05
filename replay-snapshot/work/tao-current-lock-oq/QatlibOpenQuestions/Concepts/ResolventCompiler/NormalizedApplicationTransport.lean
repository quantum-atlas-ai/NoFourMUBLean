module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RelativeApplicationError

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ local candidate. Transport an actual normalized application to
a nearby ideal direction and retain half-trace distance of its density. -/
set_option autoImplicit false
namespace Qatlib.NormalizedApplicationTransportCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection RelativeApplicationErrorCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem reference (A B : Matrix I I ℂ) (ψ φ : QState I) (η β : ℝ)
    (h : IsNormalizedApplication B ψ φ η) (hA : A *ᵥ ψ ≠ 0)
    (hb : ‖NormedSpace.normalize (stateVector (B *ᵥ ψ))-
      NormedSpace.normalize (stateVector (A *ᵥ ψ))‖ ≤ β) :
    IsNormalizedApplication A ψ φ (η+β) := by
  refine ⟨hA,h.2.1,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (stateVector φ)
    (NormedSpace.normalize (stateVector (B *ᵥ ψ)))
    (NormedSpace.normalize (stateVector (A *ᵥ ψ)))).trans (add_le_add h.2.2 hb)

theorem trace_distance (A : Matrix I I ℂ) (ψ φ : QState I) (η : ℝ)
    (h : IsNormalizedApplication A ψ φ η) :
    Matrix.traceNorm (outerProduct φ-density (stateVector (A *ᵥ ψ)))/2 ≤ η := by
  let x := stateVector (A *ᵥ ψ)
  have hx : x ≠ 0 := fun hz => h.1 ((stateVector_eq_zero_iff _).mp hz)
  have hφ : ‖stateVector φ‖=1 := (normalized_iff_stateVector_norm φ).mp h.2.1
  change ‖WithLp.toLp 2 φ‖=1 at hφ
  have ht := static_lchs_pure_trace_error φ (WithLp.ofLp (NormedSpace.normalize x))
  have he : Matrix.traceNorm (outerProduct φ-density x) ≤
      2*‖stateVector φ-NormedSpace.normalize x‖ := by
    simpa only [density,toEuclidean_fromVec,WithLp.toLp_sub,WithLp.toLp_ofLp,
      NormedSpace.norm_normalize hx,stateVector,hφ,one_add_one_eq_two] using ht
  have hn : ‖stateVector φ-NormedSpace.normalize x‖ ≤ η := h.2.2
  linarith

#print axioms reference
#print axioms trace_distance
end Qatlib.NormalizedApplicationTransportCandidate
