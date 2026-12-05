import QatlibOpenQuestions.Concepts.ResolventCompiler.RationalCompletedSignal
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
Generic candidate retained in this OQ source PR. Continuous functional calculus
is proof-only; no spectral data are circuit inputs. These results do not yet
connect the finite inverse-series truncation, merged coefficient table or the
original CARE chain. Known macros retain their public-implementation costs.
-/
set_option autoImplicit false
namespace Qatlib.PositiveCorrectionCandidate
open Finset RationalSqrtTableCandidate
open scoped BigOperators

def asinCoeff (n : ℕ) : ℚ := massQ n/(2*(n : ℚ)+1)

theorem massQ_nonneg (n : ℕ) : 0 ≤ massQ n := by unfold massQ; positivity

theorem massQ_succ (n : ℕ) :
    massQ (n+1)=massQ n*(2*(n : ℚ)+1)/(2*(n : ℚ)+2) := by
  have hr := ComplementSquareRootCandidate.mass_succ n
  have hh : ((massQ (n+1) : ℚ) : ℝ)=
      ((massQ n*(2*(n : ℚ)+1)/(2*(n : ℚ)+2) : ℚ) : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_one,massQ_cast] using hr
  exact_mod_cast hh

theorem asinCoeff_nonneg (n : ℕ) : 0≤asinCoeff n := by
  unfold asinCoeff
  exact div_nonneg (massQ_nonneg n) (by positivity)

@[simp] theorem asinCoeff_zero : asinCoeff 0=1 := by norm_num [asinCoeff,massQ]
@[simp] theorem asinCoeff_one : asinCoeff 1=1/6 := by norm_num [asinCoeff,massQ,Nat.centralBinom]

theorem asinCoeff_succ (n : ℕ) :
    asinCoeff (n+1)=asinCoeff n*(2*(n : ℚ)+1)^2/((2*(n : ℚ)+2)*(2*(n : ℚ)+3)) := by
  rw [asinCoeff,asinCoeff,massQ_succ]
  have h1 : 2*(n : ℚ)+1≠0 := by positivity
  have h2 : 2*(n : ℚ)+2≠0 := by positivity
  have h3 : 2*(n : ℚ)+3≠0 := by positivity
  push_cast
  field_simp
  ring

theorem coeffQ_shift (n : ℕ) : coeffQ n=massQ (n+1)/(2*(n : ℚ)+1) := by
  rw [coeffQ,massQ_succ]
  have h1 : 2*(n : ℚ)+1≠0 := by positivity
  have h2 : 2*(n : ℚ)+2≠0 := by positivity
  field_simp
  ring

theorem asinCoeff_tail_le (n : ℕ) : asinCoeff (n+2)≤coeffQ (n+1) := by
  rw [asinCoeff,coeffQ_shift]
  apply div_le_div_of_nonneg_left (massQ_nonneg (n+2))
  · positivity
  · push_cast; linarith

theorem coeffQ_tail_sum (J : ℕ) :
    (∑ n ∈ range J, coeffQ (n+1))=massQ 1-massQ (J+1) := by
  simpa only [coeffQ,Nat.zero_add] using (Finset.sum_range_sub' (fun n => massQ (n+1)) J)

theorem asinCoeff_sum_le (J : ℕ) : (∑ n ∈ range (J+1),asinCoeff n)≤5/3 := by
  cases J with
  | zero => norm_num
  | succ J =>
    have ht : (∑ n ∈ range J,asinCoeff (n+2))≤1/2 := by
      calc
        _ ≤ ∑ n ∈ range J,coeffQ (n+1) := sum_le_sum (fun n _ => asinCoeff_tail_le n)
        _ = massQ 1-massQ (J+1) := coeffQ_tail_sum J
        _ ≤ 1/2 := by
          have h1 : massQ 1=(1/2 : ℚ) := by norm_num [massQ,Nat.centralBinom]
          rw [h1]
          linarith [massQ_nonneg (J+1)]
    have hs := Finset.sum_range_add asinCoeff 2 J
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,add_zero,
      asinCoeff_zero,asinCoeff_one] at hs
    have he : (∑ n ∈ range (J+1+1),asinCoeff n)=
        (7/6 : ℚ)+(∑ n ∈ range J,asinCoeff (n+2)) := by
      simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hs
    rw [he]
    linarith

/-- r=kappa/K and t=K^-2 are public rational inputs. This finite recursion
does not assume the inverse-series identity, which is a separate bridge. -/
def inverseCoeff (r t : ℚ) : ℕ → ℚ
  | 0 => r
  | n+1 => inverseCoeff r t n*((2*(n : ℚ)+1)^2-t)/
      ((2*(n : ℚ)+2)*(2*(n : ℚ)+3))

theorem inverseCoeff_nonneg (r t : ℚ) (hr : 0≤r) (ht : t≤1) (n : ℕ) :
    0 ≤ inverseCoeff r t n := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    apply div_nonneg (mul_nonneg ih _) (by positivity)
    have hn : (0 : ℚ)≤n := Nat.cast_nonneg n
    nlinarith

theorem inverseCoeff_le (r t : ℚ) (hr : 0≤r) (ht0 : 0≤t) (ht1 : t≤1) (n : ℕ) :
    inverseCoeff r t n≤r*asinCoeff n := by
  induction n with
  | zero => simp [inverseCoeff]
  | succ n ih =>
    rw [inverseCoeff,asinCoeff_succ]
    have hn : (0 : ℚ)≤n := Nat.cast_nonneg n
    have hfactor : 0≤(2*(n : ℚ)+1)^2-t := by nlinarith
    calc
      _ ≤ (r*asinCoeff n)*(2*(n : ℚ)+1)^2/((2*(n : ℚ)+2)*(2*(n : ℚ)+3)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul ih (by linarith) hfactor (mul_nonneg hr (asinCoeff_nonneg n))
      _ = _ := by ring

theorem inverseCoeff_mass (r t : ℚ) (hr0 : 0≤r) (hr1 : r≤32/63)
    (ht0 : 0≤t) (ht1 : t≤1) (J : ℕ) :
    0≤(∑ n ∈ range (J+1),inverseCoeff r t n) ∧
      (∑ n ∈ range (J+1),inverseCoeff r t n)≤160/189 ∧
      (1-(∑ n ∈ range (J+1),inverseCoeff r t n))/2>1/16 := by
  have hnonneg : 0≤(∑ n ∈ range (J+1),inverseCoeff r t n) :=
    sum_nonneg (fun n _ => inverseCoeff_nonneg r t hr0 ht1 n)
  have hmass : (∑ n ∈ range (J+1),inverseCoeff r t n)≤160/189 := by
    calc
      _ ≤ ∑ n ∈ range (J+1),r*asinCoeff n :=
        sum_le_sum (fun n _ => inverseCoeff_le r t hr0 ht0 ht1 n)
      _ = r*(∑ n ∈ range (J+1),asinCoeff n) := by rw [mul_sum]
      _ ≤ r*(5/3) := mul_le_mul_of_nonneg_left (asinCoeff_sum_le J) hr0
      _ ≤ 160/189 := by linarith
  exact ⟨hnonneg,hmass,by linarith⟩

#print axioms asinCoeff_sum_le
#print axioms inverseCoeff_mass
end Qatlib.PositiveCorrectionCandidate
