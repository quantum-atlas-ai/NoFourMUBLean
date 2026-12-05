module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshPrefixSelection
public import QatlibOpenQuestions.Concepts.ResolventCompiler.InitializedAdjointBridge

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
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
Candidate retained in the OQ source PR for Dev review. This module does not
complete the original CARE chain or supply an elementary-gate compiler.
-/
set_option autoImplicit false
namespace Qatlib.ControlledSourceLoweringCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix.Norms.L2Operator

abbrev Old (H : Type) := Bool × (Bool × H)
abbrev Extended (H : Type) := Bool × Old H

def queryEquiv (H : Type) : ((Bool × Bool) × (Bool × H)) ≃ Extended H where
  toFun p := (p.2.1,(p.1.1,(p.1.2,p.2.2)))
  invFun p := ((p.2.1,p.2.2.1),(p.1,p.2.2.2))
  left_inv p := by rcases p with ⟨⟨c,d⟩,⟨s,h⟩⟩; rfl
  right_inv p := by rcases p with ⟨s,c,d,h⟩; rfl

/-- One supplied controlled source C, with the two old control bits as
spectators. The known reindex is wiring; C is not a newly generated gate. -/
noncomputable def suppliedQuery {H : Type} [_finiteH : Fintype H]
    [_decidableH : DecidableEq H]
    (C : Matrix (Bool × H) (Bool × H) ℂ) : Matrix (Extended H) (Extended H) ℂ :=
  relabelGate (queryEquiv H) (parallelOracle (J := Bool × Bool) C)

def andFlip {H : Type} (x : Extended H) : Extended H :=
  (Bool.xor x.1 (x.2.1 && x.2.2.1),x.2)

theorem andFlip_involutive (H : Type) : Function.Involutive (andFlip (H := H)) := by
  intro ⟨s,c,d,h⟩
  cases s <;> cases c <;> cases d <;> rfl

noncomputable def andGate (H : Type) [DecidableEq H] : Matrix (Extended H) (Extended H) ℂ :=
  Qatlib.Foundations.PureStateMath.permMatrix andFlip

theorem andGate_unitary (H : Type) [Fintype H] [DecidableEq H] :
    andGate H ∈ Matrix.unitaryGroup (Extended H) ℂ :=
  permMatrix_unitary (andFlip_involutive H)

noncomputable def queryWord (H : Type) [DecidableEq H] : List (AdjointStep (Extended H)) :=
  [.gate (andGate H), .forward, .gate (andGate H)]

theorem queryWord_counts (H : Type) [DecidableEq H] :
    adjointQueryCount (queryWord H) = 1 ∧ adjointGateCount (queryWord H) = 2 := by
  simp [queryWord,adjointQueryCount,adjointGateCount]

theorem queryWord_wellFormed (H : Type) [Fintype H] [DecidableEq H] :
    WellFormedAdjointCircuit (queryWord H) := by
  simp [queryWord,WellFormedAdjointCircuit,andGate_unitary]

theorem suppliedQuery_unitary {H : Type} [Fintype H] [DecidableEq H]
    (C : Matrix (Bool × H) (Bool × H) ℂ) (hC : C ∈ Matrix.unitaryGroup (Bool × H) ℂ) :
    suppliedQuery C ∈ Matrix.unitaryGroup (Extended H) ℂ :=
  relabelGate_mem_unitary (parallelOracle_unitary hC) _

/-- The complete dirty-scratch action is retained: true scratch executes the
complement of the desired conjunction. It is not globally I⊗controlled²(O). -/
theorem queryWord_evaluate {H : Type} [Fintype H] [DecidableEq H]
    (O : Matrix H H ℂ) :
    evaluate (suppliedQuery (controlOracle O)) (queryWord H) =
      select (fun s : Bool => select (fun c : Bool => select (fun d : Bool =>
        if Bool.xor s (c && d) then O else 1))) := by
  simp only [queryWord,evaluate,instructionMatrix,Matrix.mul_one,← Matrix.mul_assoc]
  rw [andGate,FreshPrefixCandidate.perm_conjugate _ (andFlip_involutive H)]
  ext ⟨s,c,d,h⟩ ⟨s',c',d',h'⟩
  cases s <;> cases c <;> cases d <;> cases s' <;> cases c' <;> cases d' <;>
    simp [suppliedQuery,relabelGate,queryEquiv,parallelOracle,controlOracle,select,
      Matrix.reindex_apply,Matrix.submatrix_apply,andFlip,Matrix.one_apply]

theorem select_tag_action {X : Type} [Fintype X] [DecidableEq X]
    (V : Bool → Matrix X X ℂ) :
    select V * tagFrame false (1 : Matrix X X ℂ) = tagFrame false (1 : Matrix X X ℂ) * V false := by
  ext ⟨b,h⟩ i
  cases b <;> simp [select,tagFrame,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

noncomputable def zeroFrame (H : Type) [_finiteH : Fintype H] [DecidableEq H] :
    Matrix (Extended H) (Old H) ℂ := tagFrame false (1 : Matrix (Old H) (Old H) ℂ)

theorem zeroFrame_isometry (H : Type) [Fintype H] [DecidableEq H] : IsIsometry (zeroFrame H) :=
  tagFrame_isIsometry _ _ (by simp [IsIsometry])

theorem queryWord_frame {H : Type} [Fintype H] [DecidableEq H]
    (O : Matrix H H ℂ) :
    evaluate (suppliedQuery (controlOracle O)) (queryWord H)*zeroFrame H =
      zeroFrame H*controlOracle (controlOracle O) := by
  rw [queryWord_evaluate,zeroFrame,select_tag_action]
  congr 1
  simp only [Bool.false_xor,controlOracle]
  congr 1
  funext c
  cases c <;> simp [parallel_select_one]

noncomputable def liftStep {H : Type} [_decidableH : DecidableEq H] :
    AdjointStep (Old H) → AdjointStep (Extended H)
  | .gate V => .gate (parallelOracle (J := Bool) V)
  | .forward => .forward
  | .backward => .backward

noncomputable def liftWord {H : Type} [DecidableEq H]
    (cs : List (AdjointStep (Old H))) : List (AdjointStep (Extended H)) := cs.map liftStep

theorem liftWord_bridge {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (AdjointStep (Old H))) (hcs : WellFormedAdjointCircuit cs) :
    InitializedAdjointCandidate.Bridge (zeroFrame H) (liftWord cs) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    cases c with
    | gate V =>
      have hv := WellFormedAdjointCircuit.gate_cons_iff V cs |>.mp hcs
      exact .gate _ V (parallelOracle_unitary hv.1) hv.1
        (select_tag_action (fun _ => V)) (ih hv.2)
    | forward => exact .forward (ih (by simpa using hcs))
    | backward => exact .backward (ih (by simpa using hcs))

/-- Lower the source only after the whole old word has been constructed. Its
known gates are lifted unchanged and may mix both old control bits and all old
private work. Only the new outer scratch bit is initialized. -/
noncomputable def lowerWord {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (AdjointStep (Old H))) : List (AdjointStep (Extended H)) :=
  substituteAdjointCircuit (queryWord H) (liftWord cs)

theorem lowerWord_properties {H : Type} [Fintype H] [DecidableEq H]
    (cs : List (AdjointStep (Old H))) (hcs : WellFormedAdjointCircuit cs)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ) :
    WellFormedAdjointCircuit (lowerWord cs) ∧
      evaluate (suppliedQuery (controlOracle O)) (lowerWord cs) * zeroFrame H =
        zeroFrame H * evaluate (controlOracle (controlOracle O)) cs ∧
      adjointQueryCount (lowerWord cs) = adjointQueryCount cs ∧
      adjointGateCount (lowerWord cs) = adjointGateCount cs + 2 * adjointQueryCount cs ∧
      adjointQueryCount (adjointCircuit (lowerWord cs)) = adjointQueryCount cs ∧
      adjointGateCount (adjointCircuit (lowerWord cs)) =
        adjointGateCount cs + 2 * adjointQueryCount cs := by
  have hb := liftWord_bridge cs hcs
  have hC := suppliedQuery_unitary _ (controlOracle_unitary hO)
  have hQ := (queryWord_wellFormed H).evaluate_unitary hC
  have hA := controlOracle_unitary (controlOracle_unitary hO)
  have hz : ‖evaluate (suppliedQuery (controlOracle O)) (queryWord H) * zeroFrame H -
      zeroFrame H * controlOracle (controlOracle O)‖ ≤ 0 := by
    rw [queryWord_frame,sub_self,norm_zero]
  have he := hb.error _ _ hQ hA 0 hz
  simp only [mul_zero,norm_le_zero_iff,sub_eq_zero] at he
  have hs := substitute_adjoint_evaluate_cost (suppliedQuery (controlOracle O))
    (queryWord H) (liftWord cs)
  have hqc : adjointQueryCount (lowerWord cs) = adjointQueryCount cs := by
    rw [lowerWord,hs.2.1,(queryWord_counts H).1,hb.counts.1,mul_one]
  have hgc : adjointGateCount (lowerWord cs) =
      adjointGateCount cs + 2 * adjointQueryCount cs := by
    rw [lowerWord,hs.2.2.1,(queryWord_counts H).2,hb.counts.1,hb.counts.2]
    omega
  exact ⟨hs.2.2.2 (queryWord_wellFormed H) hb.wellFormed.1,
    by rw [lowerWord,hs.1]; exact he, hqc,hgc,by simpa using hqc,by simpa using hgc⟩

/-- Compose with the old initialized frame; the lowering is exact, so it adds
no numerical error and no projection/reset between source calls. -/
theorem lowerWord_frame_error {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]
    (cs : List (AdjointStep (Old H))) (hcs : WellFormedAdjointCircuit cs)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (F : Matrix (Old H) I ℂ) (T : Matrix I I ℂ) (ε : ℝ)
    (he : ‖evaluate (controlOracle (controlOracle O)) cs * F - F*T‖ ≤ ε) :
    ‖evaluate (suppliedQuery (controlOracle O)) (lowerWord cs) * (zeroFrame H * F) -
      (zeroFrame H * F)*T‖ ≤ ε := by
  have hframe := (lowerWord_properties cs hcs O hO).2.1
  have hid : evaluate (suppliedQuery (controlOracle O)) (lowerWord cs) * (zeroFrame H * F) -
      (zeroFrame H * F)*T =
      zeroFrame H * (evaluate (controlOracle (controlOracle O)) cs * F - F*T) := by
    rw [← Matrix.mul_assoc,hframe]
    simp only [Matrix.mul_sub,Matrix.mul_assoc]
  rw [hid]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right (isometry_norm_le (zeroFrame_isometry H))
      (norm_nonneg _)).trans (by simpa using he))

end Qatlib.ControlledSourceLoweringCandidate
