module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ControlledSourceLowering
public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord

@[expose] public section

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
OQ source-PR candidate: actual matrix-macro words retain the original supplied
controlled-source interface and all work. Public frame/guard production,
known-gate synthesis and later CARE consumers are separate obligations.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.SpectatorQueryLayoutCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open ControlledSourceLoweringCandidate

variable {H G X S T : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

noncomputable def layout (e : S × H ≃ G) : Wiring H G :=
  (relabelWiring e).comp (parallelWiring S)

def composeEquiv (e : S × H ≃ G) (f : T × G ≃ X) : (T × S) × H ≃ X :=
  (Equiv.prodAssoc T S H).trans ((Equiv.prodCongr (Equiv.refl T) e).trans f)

omit [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] [Fintype S] in
theorem parallel_relabel (e : H ≃ G) (U : Matrix H H ℂ) :
    parallelOracle (J := S) (relabelGate e U)=
      relabelGate (Equiv.prodCongr (Equiv.refl S) e) (parallelOracle (J := S) U) := by
  ext ⟨s,h⟩ ⟨t,k⟩
  simp [parallelOracle,select,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply]

omit [Fintype H] [DecidableEq H] [Fintype S] [Fintype T] in
theorem parallel_parallel (U : Matrix H H ℂ) :
    parallelOracle (J := T) (parallelOracle (J := S) U)=
      relabelGate (Equiv.prodAssoc T S H) (parallelOracle (J := T × S) U) := by
  ext ⟨t,s,h⟩ ⟨t',s',k⟩
  simp [parallelOracle,select,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,← ite_and]

theorem layout_comp_apply (e : S × H ≃ G) (f : T × G ≃ X) (U : Matrix H H ℂ) :
    (layout f).apply ((layout e).apply U)=(layout (composeEquiv e f)).apply U := by
  dsimp only [layout,Wiring.comp,relabelWiring,parallelWiring]
  rw [parallel_relabel,parallel_parallel,relabelGate_trans,relabelGate_trans]
  rfl

omit [Fintype H] [Fintype G] in
theorem control_relabel (e : H ≃ G) (U : Matrix H H ℂ) :
    controlOracle (relabelGate e U)=
      relabelGate (Equiv.prodCongr (Equiv.refl Bool) e) (controlOracle U) := by
  ext ⟨b,h⟩ ⟨c,k⟩
  cases b <;> cases c <;>
    simp [controlOracle,select,relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,
      Matrix.one_apply,e.symm.injective.eq_iff]

/-- Move the two real controls to the outside; every other coordinate stays a spectator. -/
def doubleEquiv (e : S × (Bool × H) ≃ G) : Old (S × H) ≃ (Bool × G) :=
  Equiv.prodCongr (Equiv.refl Bool) ((controlSpectatorEquiv S H).trans e)

theorem controlled_layout (e : S × (Bool × H) ≃ G) (O : Matrix H H ℂ) :
    controlOracle ((layout e).apply (controlOracle O))=
      relabelGate (doubleEquiv e) (controlOracle (controlOracle (parallelOracle (J := S) O))) := by
  dsimp only [layout,Wiring.comp,relabelWiring,parallelWiring]
  have hh : relabelGate (controlSpectatorEquiv S H).symm (parallelOracle (J := S) (controlOracle O))=
      controlOracle (parallelOracle (J := S) O) := (controlOracle_parallelOracle O).symm
  have hpar : parallelOracle (J := S) (controlOracle O)=
      relabelGate (controlSpectatorEquiv S H) (controlOracle (parallelOracle (J := S) O)) := by
    rw [← hh]
    exact (relabelGate_symm (controlSpectatorEquiv S H).symm _).symm
  rw [control_relabel,hpar,control_relabel,relabelGate_trans]
  rfl

noncomputable def loweredWord (e : S × (Bool × H) ≃ G)
    (cs : List (AdjointStep (Bool × G))) : List (AdjointStep (Extended (S × H))) :=
  lowerWord ((relabelWiring (doubleEquiv e).symm).word cs)

noncomputable def loweredQuery (C : Matrix (Bool × H) (Bool × H) ℂ) :
    Matrix (Extended (S × H)) (Extended (S × H)) ℂ :=
  suppliedQuery (relabelGate (controlSpectatorEquiv S H).symm (parallelOracle (J := S) C))

noncomputable def loweredFrame (e : S × (Bool × H) ≃ G) :
    Matrix (Extended (S × H)) (Bool × G) ℂ :=
  zeroFrame (S × H)*coordinateFrame (doubleEquiv e).symm

theorem loweredQuery_eq (O : Matrix H H ℂ) :
    loweredQuery (S := S) (controlOracle O)=
      suppliedQuery (controlOracle (parallelOracle (J := S) O)) := by
  unfold loweredQuery
  exact congrArg suppliedQuery (controlOracle_parallelOracle O).symm

theorem loweredWord_semantics (e : S × (Bool × H) ≃ G)
    (cs : List (AdjointStep (Bool × G))) (hcs : WellFormedAdjointCircuit cs)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ) :
    WellFormedAdjointCircuit (loweredWord e cs) ∧ IsIsometry (loweredFrame e) ∧
      evaluate (loweredQuery (S := S) (controlOracle O)) (loweredWord e cs)*loweredFrame e=
        loweredFrame e*evaluate (controlOracle ((layout e).apply (controlOracle O))) cs ∧
      adjointQueryCount (loweredWord e cs)=adjointQueryCount cs ∧
      adjointGateCount (loweredWord e cs)=adjointGateCount cs+2*adjointQueryCount cs := by
  let v := relabelWiring (doubleEquiv e).symm
  have hc := v.word_wellFormed cs hcs
  have hp := lowerWord_properties (v.word cs) hc (parallelOracle (J := S) O) (parallelOracle_unitary hO)
  have hq : v.apply (controlOracle ((layout e).apply (controlOracle O)))=
      controlOracle (controlOracle (parallelOracle (J := S) O)) := by
    change relabelGate (doubleEquiv e).symm _ = _
    rw [controlled_layout,relabelGate_symm]
  have hv := v.word_evaluate (controlOracle ((layout e).apply (controlOracle O))) cs
  rw [hq] at hv
  have he : evaluate (loweredQuery (S := S) (controlOracle O)) (loweredWord e cs)*loweredFrame e=
      loweredFrame e*evaluate (controlOracle ((layout e).apply (controlOracle O))) cs := by
    rw [loweredQuery_eq]
    change evaluate (suppliedQuery (controlOracle (parallelOracle (J := S) O))) (lowerWord (v.word cs))*
      (zeroFrame (S × H)*coordinateFrame (doubleEquiv e).symm)=_
    rw [← Matrix.mul_assoc,hp.2.1,Matrix.mul_assoc,hv]
    rw [show v.apply (evaluate (controlOracle ((layout e).apply (controlOracle O))) cs)=
      relabelGate (doubleEquiv e).symm (evaluate (controlOracle ((layout e).apply (controlOracle O))) cs)
      from rfl,coordinateFrame_action]
    simp only [loweredFrame,Matrix.mul_assoc]
  refine ⟨hp.1,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (zeroFrame_isometry _) (coordinateFrame_isometry _),he,?_,?_⟩
  · exact hp.2.2.1.trans (v.word_counts cs).1
  · exact hp.2.2.2.1.trans (by rw [(v.word_counts cs).1,(v.word_counts cs).2])

#print axioms loweredWord_semantics
end Qatlib.SpectatorQueryLayoutCandidate
