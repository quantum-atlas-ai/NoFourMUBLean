module

public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
public import Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedQueryCircuit

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Execute an exact fair-bit record, select the
corresponding complete prepared word, and observe only its binary
projective outcome. The record law retains the exact number of bits;
quantum output branches are supplied by the matching instrument. -/
set_option autoImplicit false
namespace Qatlib.SampledBinaryRecordsCandidate
open Matrix Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped ENNReal

variable {H : Type} [Fintype H] [DecidableEq H]

noncomputable def binaryLaw (P : Matrix H H ℂ) (hP : IsOrthogonalProjector P) (ψ : QState H) (hψ : Normalized ψ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (ProjectiveBranchMass P b ψ)) (by
    have h := projectiveBranchMass_add hP ψ
    rw [measureProb_univ hψ] at h
    rw [Fintype.sum_bool,add_comm,← ENNReal.ofReal_add (projectiveBranchMass_nonneg P false ψ) (projectiveBranchMass_nonneg P true ψ)]
    rw [h]
    simp)

noncomputable def run (s : ℕ) (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hB : B ∈ Matrix.unitaryGroup H ℂ) (words : Fin (2^s) → List (PreparedStep H))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Matrix H H ℂ) (hP : IsOrthogonalProjector P) (j : H) :
    PMF (Reg s × Bool × ℕ) :=
  PMF.bind (fairBitsCosted s) (fun r : Reg s × ℕ =>
    (binaryLaw P hP (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s r.1))) (Ket j))
      (normalized_applyGate ((hw _).evaluate_unitary hU hB) (normalized_ket j))).map (fun b => (r.1,b,r.2)))

omit [Fintype H] [DecidableEq H] in
theorem tagged_binary_apply {X : Type} [DecidableEq X] (q : PMF Bool) (x y : X) (n t : ℕ) (b : Bool) :
    (q.map (fun c => (x,c,n))) (y,b,t)=if x=y ∧ n=t then q b else 0 := by
  by_cases hxy : x=y <;> by_cases hnt : n=t <;> cases b <;>
    simp [PMF.map_apply,tsum_fintype,hxy,hnt,eq_comm]

theorem record_law (s : ℕ) (U B : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hB : B ∈ Matrix.unitaryGroup H ℂ) (words : Fin (2^s) → List (PreparedStep H))
    (hw : ∀ k, PreparedCircuitValid (words k)) (P : Matrix H H ℂ) (hP : IsOrthogonalProjector P) (j : H)
    (ω : Reg s) (b : Bool) (n : ℕ) :
    run s U B hU hB words hw P hP j (ω,b,n)=
      if n=s then PMF.uniformOfFintype' (Reg s) ω *
        ENNReal.ofReal (ProjectiveBranchMass P b (ApplyGate (evaluatePrepared U B (words (bitVecEquiv s ω))) (Ket j))) else 0 := by
  classical
  simp only [run,PMF.bind_apply,tsum_prod_type',tagged_binary_apply,mul_ite,mul_zero]
  rw [tsum_eq_single ω (fun x hx => by simp [hx])]
  rw [tsum_eq_single n (fun t ht => by simp [ht])]
  simp [fair_bit_program_joint_distribution,binaryLaw,PMF.ofFintype_apply]

#print axioms tagged_binary_apply
#print axioms record_law
end Qatlib.SampledBinaryRecordsCandidate
