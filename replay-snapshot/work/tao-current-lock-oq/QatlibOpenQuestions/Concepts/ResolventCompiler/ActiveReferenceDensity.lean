module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.RelativeApplicationError
public import Qatlib.Concepts.TensorRegisters.RegisterModel.RegisterMeasurement

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.TensorRegisters.RegisterModel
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

/-! OQ local candidate. The same normalized physical reference density
is supported on the known active projector, including its actual Fin
coordinate labels. Nonzero output follows from the true inverse. -/
set_option autoImplicit false
namespace Qatlib.ActiveReferenceDensityCandidate
open Matrix Qatlib.Concepts.BlockEncoding.Postselection RelativeApplicationErrorCandidate
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}

omit [DecidableEq I] in
private theorem outer_sandwich (P : Matrix I I ℂ) (v : QState I) :
    outerProduct (P *ᵥ v)=P*outerProduct v*Pᴴ := by
  ext i j
  simp only [outerProduct_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,
    Matrix.conjTranspose_apply,map_sum,map_mul,starRingEnd_apply]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem density_legal (v : EuclideanSpace ℂ I) (hv : v ≠ 0) :
    (density v).PosSemidef ∧ Matrix.trace (density v)=1 := by
  apply outerProduct_density
  apply (normalized_iff_stateVector_norm _).mpr
  exact NormedSpace.norm_normalize hv

theorem density_postmeasure (v : QState I) :
    density (stateVector v)=outerProduct (PostMeasure v Finset.univ) := by
  unfold density
  rw [← stateVector_postMeasure_univ]

theorem density_active (P : Matrix I I ℂ) (hP : Pᴴ=P) (v : QState I) (hv : P *ᵥ v=v) :
    P*density (stateVector v)*P=density (stateVector v) := by
  have ha : P *ᵥ PostMeasure v Finset.univ=PostMeasure v Finset.univ := by
    rw [postMeasure_univ_eq_smul,Matrix.mulVec_smul,hv]
  rw [density_postmeasure]
  calc
    P*outerProduct (PostMeasure v Finset.univ)*P=P*outerProduct (PostMeasure v Finset.univ)*Pᴴ := by rw [hP]
    _=outerProduct (P *ᵥ PostMeasure v Finset.univ) := (outer_sandwich _ _).symm
    _=outerProduct (PostMeasure v Finset.univ) := by rw [ha]

theorem relabel_projector (e : I ≃ Fin D) (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) :
    IsOrthogonalProjector (relabelGate e P) := by
  refine ⟨?_,?_⟩
  · change relabelGate e P*relabelGate e P=relabelGate e P
    rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,show P*P=P from hP.1]
  · change relabelGate e Pᴴ=relabelGate e P
    rw [show Pᴴ=P from hP.2]

theorem relabel_support (e : I ≃ Fin D) (P ρ : Matrix I I ℂ) (h : P*ρ*P=ρ) :
    relabelGate e P*relabelGate e ρ*relabelGate e P=relabelGate e ρ := by
  rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,h]

theorem inverse_image (A Ainv P : Matrix I I ℂ) (hAi : Ainv*A=1) (hP : Pᴴ=P)
    (hcomm : P*A=A*P) (v : QState I) (hv : Normalized v) (ha : P *ᵥ v=v) (e : I ≃ Fin D) :
    IsDensityOperator (relabelGate e (density (stateVector (A *ᵥ v)))) ∧
      relabelGate e P*relabelGate e (density (stateVector (A *ᵥ v)))*relabelGate e P=
        relabelGate e (density (stateVector (A *ᵥ v))) := by
  have hvn : stateVector v ≠ 0 := by
    have h := (normalized_iff_stateVector_norm v).mp hv
    intro hz
    rw [hz,norm_zero] at h
    norm_num at h
  have hn : stateVector (A *ᵥ v) ≠ 0 := apply_ne_zero A Ainv hAi (stateVector v) hvn
  have hvact : P *ᵥ (A *ᵥ v)=A *ᵥ v := by
    rw [Matrix.mulVec_mulVec,hcomm,← Matrix.mulVec_mulVec,ha]
  exact ⟨Qatlib.Concepts.TensorRegisters.RegisterModel.relabel_density e _ (density_legal _ hn),relabel_support e P _ (density_active P hP _ hvact)⟩

#print axioms density_legal
#print axioms density_postmeasure
#print axioms density_active
#print axioms relabel_projector
#print axioms relabel_support
#print axioms inverse_image
end Qatlib.ActiveReferenceDensityCandidate
