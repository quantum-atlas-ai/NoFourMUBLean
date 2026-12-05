import QatlibOpenQuestions.Concepts.ResolventCompiler.TripleWindowIndex
import QatlibOpenQuestions.Concepts.ResolventCompiler.UniformAmplificationLedger
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. Exact product-window averages of the complete
three-stage word ledger, including failed records. Fixed gates count
known macros; these formulas do not include unproved native synthesis
or a repeated-attempt consumer. -/
set_option autoImplicit false
namespace Qatlib.TripleWindowLedgerCandidate
open UniformThreeStageProbabilityCandidate

theorem mean_const (m : ℕ) (hm : 0 < m) (a : ℝ) : mean m (fun _ => a)=a := by
  have hne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [mean,nsmul_eq_mul,hne]
theorem mean_add (m : ℕ) (f g : Fin m → ℝ) : mean m (fun k => f k+g k)=mean m f+mean m g := by
  simp only [mean,Finset.sum_add_distrib,add_div]
theorem mean_sub (m : ℕ) (f g : Fin m → ℝ) : mean m (fun k => f k-g k)=mean m f-mean m g := by
  simp only [mean,Finset.sum_sub_distrib,sub_div]
theorem mean_mul_left (m : ℕ) (a : ℝ) (f : Fin m → ℝ) : mean m (fun k => a*f k)=a*mean m f := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]
theorem mean_mul_right (m : ℕ) (f : Fin m → ℝ) (a : ℝ) : mean m (fun k => f k*a)=mean m f*a := by
  simp only [mean,← Finset.sum_mul]
  ring
theorem mean_odd (m : ℕ) (hm : 0 < m) : mean m (fun k => 2*(k.val : ℝ)+1)=(m : ℝ) := by
  rw [mean,UniformAmplificationLedgerCandidate.odd_sum]
  have hne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem counters (m₁ m₂ m₃ q₀ g₀ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (q v g : Fin m₁ → Fin m₂ → Fin m₃ → ℕ)
    (hq : ∀ i j k, q i j k=(2*k.val+1)*((2*j.val+1)*q₀))
    (hv : ∀ i j k, v i j k=(2*k.val+1)*((2*j.val+1)*(2*i.val+1)))
    (hg : ∀ i j k, g i j k+1=(2*k.val+1)*((2*j.val+1)*(g₀+8*i.val+3+3)+3)) :
    mean m₁ (fun i => mean m₂ (fun j => mean m₃ (fun k => (q i j k : ℝ))))=(m₂ : ℝ)*m₃*q₀ ∧
      mean m₁ (fun i => mean m₂ (fun j => mean m₃ (fun k => (v i j k : ℝ))))=(m₁ : ℝ)*m₂*m₃ ∧
      mean m₁ (fun i => mean m₂ (fun j => mean m₃ (fun k => (g i j k : ℝ))))=
        (m₂ : ℝ)*m₃*g₀+4*m₁*m₂*m₃+2*m₂*m₃+3*m₃-1 := by
  have hqR (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
      (q i j k : ℝ)=(2*(k.val : ℝ)+1)*((2*(j.val : ℝ)+1)*(q₀ : ℝ)) := by exact_mod_cast hq i j k
  have hvR (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
      (v i j k : ℝ)=(2*(k.val : ℝ)+1)*((2*(j.val : ℝ)+1)*(2*(i.val : ℝ)+1)) := by exact_mod_cast hv i j k
  have hgR (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
      (g i j k : ℝ)=(2*(k.val : ℝ)+1)*((2*(j.val : ℝ)+1)*((g₀ : ℝ)+4*(2*(i.val : ℝ)+1)+2)+3)-1 := by
    have h : (g i j k : ℝ)+1=(2*(k.val : ℝ)+1)*((2*(j.val : ℝ)+1)*((g₀ : ℝ)+8*(i.val : ℝ)+3+3)+3) := by
      exact_mod_cast hg i j k
    linarith
  constructor
  · simp only [hqR,mean_mul_right,mean_odd m₃ hm₃,mean_mul_left,mean_odd m₂ hm₂,mean_const m₁ hm₁]
    ring
  constructor
  · simp only [hvR,mean_mul_right,mean_odd m₃ hm₃,mean_mul_left,mean_odd m₂ hm₂,mean_odd m₁ hm₁]
    ring
  · simp only [hgR,mean_sub,mean_mul_right,mean_odd m₃ hm₃,mean_const m₃ hm₃,
      mean_mul_left,mean_add,mean_odd m₂ hm₂,mean_const m₂ hm₂,
      mean_odd m₁ hm₁,mean_const m₁ hm₁]
    ring

#print axioms mean_odd
#print axioms counters
end Qatlib.TripleWindowLedgerCandidate
