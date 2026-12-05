module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.GraphColumnRecovery
public import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

/-! OQ source-PR candidate. Transport the kernel-graph identities
through one unitary data-coordinate change, applied identically on both
outer branches. These matrices are proof witnesses, not runtime gates. -/
set_option autoImplicit false
namespace Qatlib.UnitaryGraphTransportCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral GraphColumnRecoveryCandidate
open scoped Matrix

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
open scoped Matrix Matrix.Norms.L2Operator

omit [DecidableEq I] in
theorem select_column (U A : G → Matrix I I ℂ) :
    select U*GridBlockNormCandidate.column A=GridBlockNormCandidate.column (fun g => U g*A g) := by
  ext ⟨g,i⟩ j
  simp [select,GridBlockNormCandidate.column,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem column_mul (A : G → Matrix I I ℂ) (U : Matrix I I ℂ) :
    GridBlockNormCandidate.column A*U=GridBlockNormCandidate.column (fun g => A g*U) := rfl

omit [DecidableEq I] in
theorem row_select (A U : G → Matrix I I ℂ) :
    GridBlockNormCandidate.row A*select U=GridBlockNormCandidate.row (fun g => A g*U g) := by
  ext i ⟨g,j⟩
  simp [select,GridBlockNormCandidate.row,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]

omit [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem mul_row (U : Matrix I I ℂ) (A : G → Matrix I I ℂ) :
    U*GridBlockNormCandidate.row A=GridBlockNormCandidate.row (fun g => U*A g) := rfl

theorem graph_transport (U X : Matrix I I ℂ) (hU : U*Uᴴ=1) :
    graph (U*X*Uᴴ)=parallelOracle (J := Bool) U*graph X*Uᴴ := by
  rw [graph,graph,parallelOracle,select_column,column_mul]
  congr 1
  funext b
  cases b <;> simp [hU]

theorem row_transport (U X : Matrix I I ℂ) (hU : U*Uᴴ=1) :
    row (U*X*Uᴴ)=U*row X*(parallelOracle (J := Bool) U)ᴴ := by
  rw [row,row,parallelOracle_adjoint,parallelOracle,mul_row,row_select]
  congr 1
  funext b
  cases b <;> simp [hU]

theorem graph_identities (U X : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (P : Matrix (Bool × I) (Bool × I) ℂ) (hgraph : P*graph X=0) (hrow : row X*P=row X) :
    let A := parallelOracle (J := Bool) U
    (A*P*Aᴴ)*graph (U*X*Uᴴ)=0 ∧ row (U*X*Uᴴ)*(A*P*Aᴴ)=row (U*X*Uᴴ) := by
  dsimp only
  have hu : U*Uᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have ha : (parallelOracle (J := Bool) U)ᴴ*parallelOracle (J := Bool) U=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (parallelOracle_unitary (J := Bool) hU)
  rw [graph_transport U X hu,row_transport U X hu]
  constructor
  · calc
      _ = parallelOracle (J := Bool) U*P*((parallelOracle (J := Bool) U)ᴴ*parallelOracle (J := Bool) U)*
          graph X*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [ha,Matrix.mul_one,Matrix.mul_assoc _ P,hgraph,Matrix.mul_zero,Matrix.zero_mul]
  · calc
      _ = U*row X*((parallelOracle (J := Bool) U)ᴴ*parallelOracle (J := Bool) U)*P*
          (parallelOracle (J := Bool) U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha,Matrix.mul_one,Matrix.mul_assoc U (row X) P,hrow]

theorem conjugate_norm_le (U X : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U*X*Uᴴ‖ ≤ ‖X‖ := by
  have hn := l2_norm_unitary_le_one hU
  have hna : ‖Uᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hn
  calc
    _ ≤ ‖U‖*‖X‖*‖Uᴴ‖ := norm_mul₃_le
    _ ≤ 1*‖X‖*1 := by gcongr
    _ = _ := by ring

#print axioms graph_identities
#print axioms conjugate_norm_le
end Qatlib.UnitaryGraphTransportCandidate
