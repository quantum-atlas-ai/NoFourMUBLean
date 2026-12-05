module

public import Qatlib.Concepts.RandCompile.ChannelBudget.SingularValues
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. A full-space distance to a positive scalar
identity bounds every standard singular value. The singular basis is
proof evidence, not oracle access; no nonempty or full-rank assumption
is needed for the norm estimate. -/
set_option autoImplicit false
namespace Qatlib.CrossSingularWindowCandidate
open Matrix Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Matrix.Norms.L2Operator

theorem singular_window (B : Matrix J J ℂ) (t ε : ℝ) (ht : 0 ≤ t)
    (herr : ‖B-(t : ℂ) • (1 : Matrix J J ℂ)‖ ≤ ε) (i : Fin (Fintype.card J)) :
    t-ε ≤ matrixSingularValues B i ∧ matrixSingularValues B i ≤ t+ε := by
  let v := rightSingularBasis B i
  have hv : ‖v‖=1 := norm_rightSingularBasis B i
  have hb : ‖B.toEuclideanLin v‖=matrixSingularValues B i := norm_apply_rightSingularBasis B i
  have htNorm : ‖(t : ℂ) • v‖=t := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,hv,mul_one]
  have hdiff : (B-(t : ℂ) • (1 : Matrix J J ℂ)).toEuclideanLin v=
      B.toEuclideanLin v-(t : ℂ) • v := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    congr 1
    change (t : ℂ) • (WithLp.toLp 2 ((1 : Matrix J J ℂ) *ᵥ WithLp.ofLp v))=(t : ℂ) • v
    simp
  have hbound : ‖B.toEuclideanLin v-(t : ℂ) • v‖ ≤ ε := by
    rw [← hdiff]
    calc
      _ ≤ ‖B-(t : ℂ) • (1 : Matrix J J ℂ)‖*‖v‖ := Matrix.l2_opNorm_mulVec _ v
      _ ≤ ε := by rw [hv,mul_one]; exact herr
  have habs := (abs_norm_sub_norm_le (B.toEuclideanLin v) ((t : ℂ) • v)).trans hbound
  rw [hb,htNorm,abs_le] at habs
  constructor <;> linarith only [habs.1,habs.2]

theorem positive_window (B : Matrix J J ℂ) (t ε : ℝ) (ht : 0 < t)
    (herr : ‖B-(t : ℂ) • (1 : Matrix J J ℂ)‖ ≤ ε) (he : ε ≤ t/16)
    (i : Fin (Fintype.card J)) :
    0 < matrixSingularValues B i ∧ 15*t/16 ≤ matrixSingularValues B i ∧
      matrixSingularValues B i ≤ 17*t/16 := by
  obtain ⟨hlo,hhi⟩ := singular_window B t ε ht.le herr i
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms singular_window
#print axioms positive_window
end Qatlib.CrossSingularWindowCandidate
