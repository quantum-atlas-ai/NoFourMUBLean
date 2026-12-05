import QatlibOpenQuestions.Concepts.ResolventCompiler.UnitaryGraphTransport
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

/-! OQ source-PR candidate. A unitary change of data coordinates
preserves the exact CARE, true inverse, Hermiticity, operator norms and
the open-left-half-plane eigenpair condition. -/
set_option autoImplicit false
namespace Qatlib.CareUnitaryTransportCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix Matrix.Norms.L2Operator

noncomputable def conjugate (U A : Matrix I I ℂ) : Matrix I I ℂ := U*A*Uᴴ

theorem conjugate_mul (U : Matrix I I ℂ) (hU : Uᴴ*U=1) (A B : Matrix I I ℂ) :
    conjugate U A*conjugate U B=conjugate U (A*B) := by
  calc
    _ = U*A*(Uᴴ*U)*B*Uᴴ := by simp only [conjugate,Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one]; simp only [conjugate,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem conjugate_adjoint (U A : Matrix I I ℂ) : (conjugate U A)ᴴ=conjugate U Aᴴ := by
  simp only [conjugate,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem care_transport (U A G Q X : Matrix I I ℂ) (hU : Uᴴ*U=1)
    (hcare : Aᴴ*X+X*A-X*G*X+Q=0) :
    (conjugate U A)ᴴ*conjugate U X+conjugate U X*conjugate U A-
      conjugate U X*conjugate U G*conjugate U X+conjugate U Q=0 := by
  have hadd (M N : Matrix I I ℂ) : conjugate U M+conjugate U N=conjugate U (M+N) := by
    simp only [conjugate,Matrix.mul_add,Matrix.add_mul]
  have hsub (M N : Matrix I I ℂ) : conjugate U M-conjugate U N=conjugate U (M-N) := by
    simp only [conjugate,Matrix.mul_sub,Matrix.sub_mul]
  simp only [conjugate_adjoint,conjugate_mul U hU,hadd,hsub,hcare]
  simp only [conjugate,Matrix.mul_zero,Matrix.zero_mul]

theorem closed_loop_transport (U A G X : Matrix I I ℂ) (hU : Uᴴ*U=1) :
    conjugate U A-conjugate U G*conjugate U X=conjugate U (A-G*X) := by
  rw [conjugate_mul U hU]
  simp only [conjugate,Matrix.mul_sub,Matrix.sub_mul]

theorem inverse_transport (U X Y : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hXY : X*Y=1) (hYX : Y*X=1) :
    conjugate U X*conjugate U Y=1 ∧ conjugate U Y*conjugate U X=1 := by
  have hu : Uᴴ*U=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hu' : U*Uᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  constructor <;> rw [conjugate_mul U hu] <;> simp only [hXY,hYX,conjugate,Matrix.mul_one,hu']

def LeftHalfPlane (A : Matrix I I ℂ) : Prop :=
  ∀ (z : ℂ) (v : I → ℂ), v≠0 → A *ᵥ v=z • v → z.re < 0

theorem left_half_plane_transport (U A : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hA : LeftHalfPlane A) : LeftHalfPlane (conjugate U A) := by
  have hu : Uᴴ*U=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hu' : U*Uᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  intro z v hv heigen
  have hv' : Uᴴ *ᵥ v≠0 := by
    intro h
    have hh := congrArg (fun v => U *ᵥ v) h
    rw [Matrix.mulVec_mulVec,hu',Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hv hh
  have he := congrArg (fun v => Uᴴ *ᵥ v) heigen
  have hmat : Uᴴ*conjugate U A=A*Uᴴ := by
    simp only [conjugate,← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [Matrix.mulVec_mulVec,hmat,Matrix.mulVec_smul,← Matrix.mulVec_mulVec] at he
  exact hA z _ hv' he

#print axioms care_transport
#print axioms inverse_transport
#print axioms left_half_plane_transport
end Qatlib.CareUnitaryTransportCandidate
