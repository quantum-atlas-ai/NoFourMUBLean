import QatlibOpenQuestions.Concepts.ResolventCompiler.CareUnitaryTransport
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

/-! OQ source-PR candidate. A self-adjoint invertible balance transports
the exact CARE by congruence and its closed loop by genuine similarity.
No unitarity or normality of the balance or closed loop is assumed. -/
set_option autoImplicit false
namespace Qatlib.CareCongruenceTransportCandidate
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

theorem care_transport (T S A G Q X : Matrix I I ℂ) (hT : Tᴴ=T) (hS : Sᴴ=S)
    (hTS : T*S=1) (hST : S*T=1)
    (hcare : (T*A*S)ᴴ*X+X*(T*A*S)-X*(T*G*T)*X+S*Q*S=0) :
    Aᴴ*(T*X*T)+(T*X*T)*A-(T*X*T)*G*(T*X*T)+Q=0 := by
  have hl : T*((T*A*S)ᴴ*X)*T=Aᴴ*(T*X*T) := by
    simp only [Matrix.conjTranspose_mul,hT,hS]
    calc
      _ = (T*S)*Aᴴ*(T*X*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS,Matrix.one_mul]
  have hr : T*(X*(T*A*S))*T=(T*X*T)*A := by
    calc
      _ = (T*X*T)*A*(S*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hST,Matrix.mul_one]
  have hg : T*(X*(T*G*T)*X)*T=(T*X*T)*G*(T*X*T) := by simp only [Matrix.mul_assoc]
  have hq : T*(S*Q*S)*T=Q := by
    calc
      _ = (T*S)*Q*(S*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS,hST,Matrix.one_mul,Matrix.mul_one]
  have h := congrArg (fun M : Matrix I I ℂ => T*M*T) hcare
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_zero,Matrix.zero_mul] at h
  rwa [hl,hr,hg,hq] at h

theorem closed_loop (T S A G X : Matrix I I ℂ) (hST : S*T=1) :
    S*(T*A*S-(T*G*T)*X)*T=A-G*(T*X*T) := by
  have ha : S*(T*A*S)*T=A := by
    calc
      _ = (S*T)*A*(S*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hST,Matrix.one_mul,Matrix.mul_one]
  have hg : S*((T*G*T)*X)*T=G*(T*X*T) := by
    calc
      _ = (S*T)*G*(T*X*T) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hST,Matrix.one_mul]
  rw [Matrix.mul_sub,Matrix.sub_mul,ha,hg]

theorem left_half_plane_similarity (V W A : Matrix I I ℂ) (hVW : V*W=1) (hWV : W*V=1)
    (hA : CareUnitaryTransportCandidate.LeftHalfPlane A) :
    CareUnitaryTransportCandidate.LeftHalfPlane (V*A*W) := by
  intro z v hv heigen
  have hwv : W *ᵥ v≠0 := by
    intro h
    have hh := congrArg (fun x => V *ᵥ x) h
    rw [Matrix.mulVec_mulVec,hVW,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact hv hh
  have he := congrArg (fun x => W *ᵥ x) heigen
  have hm : W*(V*A*W)=A*W := by
    calc
      _ = (W*V)*A*W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWV,Matrix.one_mul]
  rw [Matrix.mulVec_mulVec,hm,Matrix.mulVec_smul,← Matrix.mulVec_mulVec] at he
  exact hA z _ hwv he

#print axioms care_transport
#print axioms closed_loop
#print axioms left_half_plane_similarity
end Qatlib.CareCongruenceTransportCandidate
