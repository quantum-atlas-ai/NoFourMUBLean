import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInverseCorrection
import Mathlib.Algebra.BigOperators.NatAntidiagonal
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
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
/-!
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.RationalCoefficientDataCandidate
open Polynomial Finset
open scoped BigOperators

abbrev Data (d : ℕ) := Vector ℚ (d+1)

def coeffAt (d : ℕ) (a : Data d) (n : ℕ) : ℚ :=
  if h : n ≤ d then a[n]'(by omega) else 0

def Represents (d : ℕ) (a : Data d) (p : Polynomial ℚ) : Prop :=
  ∀ n,coeffAt d a n=p.coeff n

/-- Finite rational convolution. All loop lengths are public. -/
def multiply (d e : ℕ) (a : Data d) (b : Data e) : Data (d+e) :=
  Vector.ofFn (fun k => ∑ j ∈ range (k.val+1),coeffAt d a j*coeffAt e b (k.val-j))

theorem coeffAt_multiply (d e : ℕ) (a : Data d) (b : Data e) (n : ℕ) :
    coeffAt (d+e) (multiply d e a b) n=
      ∑ j ∈ range (n+1),coeffAt d a j*coeffAt e b (n-j) := by
  by_cases hn : n ≤ d+e
  · simp [coeffAt,hn,multiply]
  · rw [coeffAt,dif_neg hn]
    symm
    apply sum_eq_zero
    intro j hj
    have hjn : j ≤ n := by simpa using! hj
    by_cases hja : j ≤ d
    · have hjb : ¬n-j ≤ e := by omega
      simp [coeffAt,hjb]
    · simp [coeffAt,hja]

theorem multiply_represents (d e : ℕ) (a : Data d) (b : Data e)
    (p q : Polynomial ℚ) (ha : Represents d a p) (hb : Represents e b q) :
    Represents (d+e) (multiply d e a b) (p*q) := by
  intro n
  rw [coeffAt_multiply,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl (fun j _ => by rw [ha,hb])

def scale (d : ℕ) (c : ℚ) (a : Data d) : Data d := Vector.ofFn (fun k => c*a[k.val])

theorem scale_represents (d : ℕ) (c : ℚ) (a : Data d) (p : Polynomial ℚ)
    (ha : Represents d a p) : Represents d (scale d c a) (Polynomial.C c*p) := by
  intro n
  rw [Polynomial.coeff_C_mul,← ha n]
  by_cases hn : n ≤ d <;> simp [coeffAt,scale,hn]

def add (d e : ℕ) (a : Data d) (b : Data e) : Data (max d e) :=
  Vector.ofFn (fun k => coeffAt d a k.val+coeffAt e b k.val)

theorem add_represents (d e : ℕ) (a : Data d) (b : Data e)
    (p q : Polynomial ℚ) (ha : Represents d a p) (hb : Represents e b q) :
    Represents (max d e) (add d e a b) (p+q) := by
  intro n
  rw [Polynomial.coeff_add,← ha n,← hb n]
  by_cases hn : n ≤ max d e
  · simp [coeffAt,add,hn]
  · have hd : ¬n ≤ d := by omega
    have he : ¬n ≤ e := by omega
    simp [coeffAt,hn,hd,he]

def constant (c : ℚ) : Data 0 := Vector.ofFn (fun _ => c)

theorem constant_represents (c : ℚ) : Represents 0 (constant c) (Polynomial.C c) := by
  intro n
  cases n <;> simp [coeffAt,constant]

/-- Public convolution-product ledger. Summand additions are separately
bounded by the same count. Neither is a unit-cost bit-arithmetic claim. -/
def convolutionMultiplications (d e : ℕ) : ℕ :=
  ∑ k ∈ range (d+e+1),(k+1)

theorem convolution_bound (d e : ℕ) :
    convolutionMultiplications d e ≤ (d+e+1)^2 := by
  unfold convolutionMultiplications
  calc
    (∑ k ∈ range (d+e+1),(k+1)) ≤ ∑ _k ∈ range (d+e+1),(d+e+1) := by
      exact Finset.sum_le_sum (s := range (d+e+1)) (f := fun k : ℕ => k+1)
        (g := fun _ : ℕ => d+e+1) (fun k hk => by
          have hh := Finset.mem_range.mp hk
          try dsimp only
          omega)
    _ = (d+e+1)^2 := by simp [pow_two]

#print axioms multiply_represents
#print axioms convolution_bound
end Qatlib.RationalCoefficientDataCandidate
