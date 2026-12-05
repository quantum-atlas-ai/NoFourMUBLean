module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshPrefixSelection
public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel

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
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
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
OQ candidate retained for Dev review. Known-gate unitarity alone does not
certify oracle independence, data production or elementary implementation.
The actual public producer and its access model retain those obligations.
-/
set_option autoImplicit false
namespace Qatlib.WiredAdjointWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

/-- A proof interface for actual full-matrix wiring. An arbitrary instance
does not certify a unit-cost physical query; that is an obligation on the
specific known spectator/reindex/control construction used by a consumer. -/
structure Wiring (H G : Type) [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G] where
  apply : Matrix H H ℂ → Matrix G G ℂ
  one : apply 1 = 1
  mul : ∀ U V, apply (U*V)=apply U*apply V
  adjoint : ∀ U, apply Uᴴ=(apply U)ᴴ

variable {H G X : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X]

theorem Wiring.unitary (w : Wiring H G) (U : Matrix H H ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) : w.apply U ∈ Matrix.unitaryGroup G ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (w.apply U)ᴴ*w.apply U=1
  have hUU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [← w.adjoint,← w.mul,hUU,w.one]

def Wiring.comp (v : Wiring G X) (w : Wiring H G) : Wiring H X where
  apply U := v.apply (w.apply U)
  one := by rw [w.one,v.one]
  mul U V := by rw [w.mul,v.mul]
  adjoint U := by rw [w.adjoint,v.adjoint]

noncomputable def Wiring.step (w : Wiring H G) : AdjointStep H → AdjointStep G
  | .gate U => .gate (w.apply U)
  | .forward => .forward
  | .backward => .backward

noncomputable def Wiring.word (w : Wiring H G) (cs : List (AdjointStep H)) := cs.map w.step

theorem Wiring.word_evaluate (w : Wiring H G) (O : Matrix H H ℂ)
    (cs : List (AdjointStep H)) : evaluate (w.apply O) (w.word cs)=w.apply (evaluate O cs) := by
  induction cs with
  | nil => simp [word,evaluate,w.one]
  | cons c cs ih =>
    simp only [word] at ih
    cases c <;> simp [word,step,evaluate,instructionMatrix,w.mul,w.adjoint,ih]

theorem Wiring.word_counts (w : Wiring H G) (cs : List (AdjointStep H)) :
    adjointQueryCount (w.word cs)=adjointQueryCount cs ∧
      adjointGateCount (w.word cs)=adjointGateCount cs := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases c <;> simp [word,step,adjointQueryCount,adjointGateCount] at ih ⊢ <;> omega

theorem Wiring.word_wellFormed (w : Wiring H G) (cs : List (AdjointStep H))
    (hcs : WellFormedAdjointCircuit cs) : WellFormedAdjointCircuit (w.word cs) := by
  induction cs with
  | nil => simp [word]
  | cons c cs ih =>
    cases c with
    | gate U =>
      have hh := (WellFormedAdjointCircuit.gate_cons_iff U cs).mp hcs
      exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨w.unitary U hh.1,ih hh.2⟩
    | forward => simpa only [word,List.map_cons,step,
        WellFormedAdjointCircuit.forward_cons_iff] using ih (by simpa using hcs)
    | backward => simpa only [word,List.map_cons,step,
        WellFormedAdjointCircuit.backward_cons_iff] using ih (by simpa using hcs)

noncomputable def relabelWiring (e : H ≃ G) : Wiring H G where
  apply U := relabelGate e U
  one := Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one e
  mul U V := Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul e U V
  adjoint U := by
    ext i j
    simp [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply]

noncomputable def controlWiring : Wiring H (Bool × H) where
  apply U := controlOracle U
  one := controlOracle_one
  mul U V := (controlOracle_mul U V).symm
  adjoint U := (controlOracle_adjoint U).symm

noncomputable def parallelWiring (L : Type) [Fintype L] [DecidableEq L] : Wiring H (L × H) where
  apply U := parallelOracle (J := L) U
  one := parallel_select_one
  mul U V := (parallel_select_mul (fun _ : L => U) (fun _ => V)).symm
  adjoint U := (parallel_select_adjoint (fun _ : L => U)).symm

local instance slotsDecidableEq (m : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Fin m → K) := Fintype.decidablePiFintype

noncomputable def freshWiring {m : ℕ} (K I : Type) [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (a : Fin m) : Wiring (K × I) ((Fin m → K) × I) where
  apply U := freshLift a U
  one := freshLift_one a
  mul U V := freshLift_mul a U V
  adjoint U := by
    ext ⟨f,i⟩ ⟨g,j⟩
    have he : (∀ b : Fin m, b≠a → f b=g b) ↔ (∀ b : Fin m, b≠a → g b=f b) := by
      constructor <;> intro h b hb <;> exact (h b hb).symm
    simp only [freshLift,Matrix.conjTranspose_apply,Matrix.of_apply,he]
    split_ifs <;> simp
open scoped Matrix.Norms.L2Operator


/-- Rectangular coordinate change, kept separate from square gate conjugation. -/
def coordinateFrame (e : H ≃ G) : Matrix G H ℂ := fun g h => if g=e h then 1 else 0

omit [Fintype H] in
theorem coordinateFrame_isometry (e : H ≃ G) : IsIsometry (coordinateFrame e) := by
  ext i j
  simp [coordinateFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    e.injective.eq_iff,eq_comm]

theorem coordinateFrame_action (e : H ≃ G) (U : Matrix H H ℂ) :
    relabelGate e U * coordinateFrame e = coordinateFrame e * U := by
  have he (g : G) (h : H) : g=e h ↔ h=e.symm g := by
    constructor
    · intro hh; rw [hh]; simp
    · intro hh; rw [hh]; simp
  ext g h
  simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,coordinateFrame,
    Matrix.mul_apply]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.symm_apply_apply]
  simp [he,ite_mul]

theorem coordinateFrame_error (e : H ≃ G) (U : Matrix H H ℂ)
    (F : Matrix H X ℂ) (T : Matrix X X ℂ) (ε : ℝ)
    (he : ‖U*F-F*T‖≤ε) :
    ‖relabelGate e U * (coordinateFrame e*F)-(coordinateFrame e*F)*T‖≤ε := by
  have hid : relabelGate e U * (coordinateFrame e*F)-(coordinateFrame e*F)*T =
      coordinateFrame e*(U*F-F*T) := by
    rw [← Matrix.mul_assoc,coordinateFrame_action]
    simp only [Matrix.mul_sub,Matrix.mul_assoc]
  rw [hid]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right (isometry_norm_le (coordinateFrame_isometry e))
      (norm_nonneg _)).trans (by simpa using he))

end Qatlib.WiredAdjointWordCandidate
