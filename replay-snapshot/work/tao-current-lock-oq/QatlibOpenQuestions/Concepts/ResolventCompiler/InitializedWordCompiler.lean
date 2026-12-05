import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedAdjointBridge
import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledPublicSourceWord
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
OQ source-PR candidate. Compile an entire adjoint word through one public
initialized transport frame. Only its known gates are extended by
frameUnitary; every query expands the actual body or its literal adjoint.
No full dirty-space equality of the actual and ideal query is assumed.
-/
set_option autoImplicit false
namespace Qatlib.InitializedWordCompilerCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate InitializedAdjointCandidate

variable {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
open scoped Matrix.Norms.L2Operator

noncomputable def frameWiring (L : Matrix X H ℂ) (hL : IsIsometry L) : Wiring H X where
  apply G := frameUnitary L G
  one := frameUnitary_one L
  mul G T := (frameUnitary_mul L hL G T).symm
  adjoint G := (frameUnitary_adjoint L G).symm

theorem lifted_bridge (L : Matrix X H ℂ) (hL : IsIsometry L)
    (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) :
    Bridge L ((frameWiring L hL).word cs) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c with
    | gate G =>
      have hh := (WellFormedAdjointCircuit.gate_cons_iff G cs).mp hcs
      exact .gate (frameUnitary L G) G (frameUnitary_unitary L hL G hh.1) hh.1
        (frameUnitary_frame L hL G) (ih hh.2)
    | forward => exact .forward (ih (by simpa using hcs))
    | backward => exact .backward (ih (by simpa using hcs))

noncomputable def program (L : Matrix X H ℂ) (hL : IsIsometry L)
    (body : List (AdjointStep X)) (cs : List (AdjointStep H)) : List (AdjointStep X) :=
  substituteAdjointCircuit body ((frameWiring L hL).word cs)

theorem initialized_substitution (Q : Matrix X X ℂ) (hQ : Q ∈ Matrix.unitaryGroup X ℂ)
    (body : List (AdjointStep X)) (hb : WellFormedAdjointCircuit body)
    (L : Matrix X H ℂ) (hL : IsIsometry L) (V : Matrix H H ℂ) (hV : V ∈ Matrix.unitaryGroup H ℂ)
    (he : evaluate Q body*L=L*V) (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs) :
    let full := program L hL body cs
    WellFormedAdjointCircuit full ∧
      evaluate Q full*L=L*evaluate V cs ∧
      evaluate Q (adjointCircuit full)*L=L*(evaluate V cs)ᴴ ∧
      adjointQueryCount full=adjointQueryCount cs*adjointQueryCount body ∧
      adjointGateCount full=adjointGateCount cs+adjointQueryCount cs*adjointGateCount body ∧
      adjointQueryCount (adjointCircuit full)=adjointQueryCount cs*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit full)=adjointGateCount cs+adjointQueryCount cs*adjointGateCount body := by
  dsimp only
  have hbr := lifted_bridge L hL cs hcs
  have hs := substitute_adjoint_evaluate_cost Q body ((frameWiring L hL).word cs)
  have hw := hs.2.2.2 hb hbr.wellFormed.1
  have hz : ‖evaluate Q body*L-L*V‖ ≤ 0 := by rw [he,sub_self,norm_zero]
  have hh := hbr.error (evaluate Q body) V (hb.evaluate_unitary hQ) hV 0 hz
  have htransport : evaluate Q (program L hL body cs)*L=L*evaluate V cs := by
    rw [program,hs.1]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hh))
  have ha := ControlledPublicSourceWordCandidate.adjoint_intertwining _ _ _
    (hw.evaluate_unitary hQ) (hcs.evaluate_unitary hV) htransport
  have hq : adjointQueryCount (program L hL body cs)=adjointQueryCount cs*adjointQueryCount body := by
    exact hs.2.1.trans (by rw [hbr.counts.1])
  have hg : adjointGateCount (program L hL body cs)=
      adjointGateCount cs+adjointQueryCount cs*adjointGateCount body := by
    exact hs.2.2.1.trans (by rw [hbr.counts.1,hbr.counts.2])
  refine ⟨hw,htransport,?_,hq,hg,?_,?_⟩
  · rw [evaluate_adjointCircuit]
    exact ha
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

#print axioms initialized_substitution
end Qatlib.InitializedWordCompilerCandidate
