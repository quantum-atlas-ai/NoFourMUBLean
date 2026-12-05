module

public import Qatlib.Concepts.LchsSimulation.StaticLchs.BitSampledPreparedSearch
public import QatlibOpenQuestions.Concepts.ResolventCompiler.RelativeApplicationError

@[expose] public section

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. Prepared amplitude amplification followed by a
binary projective success measurement preserves the successful quantum
state's density. It does not measure the individual successful basis
labels, and it retains the separately charged preparation word. -/
set_option autoImplicit false
namespace Qatlib.PreparedBinaryBranchCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def state (A : Matrix I I ℂ) (j : I) (S : Finset I) (k : ℕ) : QState I :=
  ApplyGate (evaluatePrepared (preparedMark S) A (preparedAAWord j k)) (Ket j)

theorem state_eq_run (A : Matrix I I ℂ) (j : I) (S : Finset I) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    state A j S k=Run (preparedMark S) (preparedAACircuit A j k) (Ket j) := by
  obtain ⟨_,_,_,_,_,h⟩ := prepared_aa_separate_access_word A j S k hA
  exact h

theorem binary_mass (S : Finset I) (ψ : QState I) :
    ProjectiveBranchMass (Projector S) true ψ=MeasureProb ψ S := by
  rw [ProjectiveBranchMass,projectiveBranch_projector,measureProb_collapse,Finset.inter_univ]

theorem successful_ray (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hp : MeasureProb (preparedAAState A j) S=(Real.sin θ)^2) :
    ProjectiveBranch (Projector S) true (state A j S k)=
      ((Real.sin ((2*(k : ℝ)+1)*θ)/Real.sin θ : ℝ) : ℂ) • Collapse (preparedAAState A j) S := by
  rw [state_eq_run A j S k hA,projectiveBranch_projector,
    prepared_aa_actual_rotation A j S θ k hA hθ hθ1 hp]
  ext i
  by_cases hi : i ∈ S <;> simp [collapse_apply,hi]

theorem postmeasure_density (ψ : QState I) :
    outerProduct (PostMeasure ψ Finset.univ)=staticLchsOutputDensity ψ := by
  rw [postMeasure_univ_eq_smul]
  unfold staticLchsOutputDensity
  congr 1

theorem conditional_density (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (k : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hp : MeasureProb (preparedAAState A j) S=(Real.sin θ)^2)
    (hs : 0 < ProjectiveBranchMass (Projector S) true (state A j S k)) :
    ∃ φ : QState I, ProjectiveConditionalState (Projector S) true (state A j S k)=some φ ∧
      Normalized φ ∧ outerProduct φ=staticLchsOutputDensity (Collapse (preparedAAState A j) S) := by
  let y := ProjectiveBranch (Projector S) true (state A j S k)
  let b : ℂ := ((Real.sin ((2*(k : ℝ)+1)*θ)/Real.sin θ : ℝ) : ℂ)
  have hy : y ≠ 0 := by
    intro hz
    have h : 0 < MeasureProb y Finset.univ := hs
    simp [hz,MeasureProb,BornProb] at h
  have he : y=b • Collapse (preparedAAState A j) S := successful_ray A j S θ k hA hθ hθ1 hp
  have hb : b ≠ 0 := by
    intro hz
    apply hy
    rw [he,hz,zero_smul]
  have hc := conditionalState_eq_some_of_ne_zero hy
  refine ⟨PostMeasure y Finset.univ,hc,normalized_of_conditionalState_eq_some hc,?_⟩
  rw [postmeasure_density,he,static_lchs_output_density_smul _ b hb]

theorem uniform_success (A : Matrix I I ℂ) (j : I) (S : Finset I) (θ : ℝ) (m : ℕ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hm : 0 < m) (hθ : 0 < θ) (hθ1 : θ < Real.pi/2)
    (hp : MeasureProb (preparedAAState A j) S=(Real.sin θ)^2) (hwindow : 1 ≤ (m : ℝ)*Real.sin (2*θ)) :
    (1/4 : ℝ) ≤ (∑ k : Fin m, ProjectiveBranchMass (Projector S) true (state A j S k.val))/(m : ℝ) := by
  simpa only [binary_mass,state_eq_run A j S _ hA] using
    prepared_aa_uniform_success_lower A j S θ m hA hm hθ hθ1 hp hwindow

#print axioms successful_ray
#print axioms conditional_density
#print axioms uniform_success
end Qatlib.PreparedBinaryBranchCandidate
