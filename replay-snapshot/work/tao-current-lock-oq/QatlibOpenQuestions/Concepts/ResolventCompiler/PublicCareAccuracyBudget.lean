module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.CoarseConfidenceBudget
public import QatlibOpenQuestions.Concepts.ResolventCompiler.CoarsePacketSpectrumGeneric
public import QatlibOpenQuestions.Concepts.ResolventCompiler.UniformCareAccuracy

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. One public precision allocation works for all
correct coarse records while retaining the original f^(3/2) source
precision. An already supplied legal rational floor is preserved; a
canonical rational floor is only an optional computable choice. -/
set_option autoImplicit false
namespace Qatlib.PublicCareAccuracyBudgetCandidate
open CoarsePacketSpectrumCandidate

def canonicalFloor (f : ℚ) : ℚ := balance f/2
def precision (θ h : ℚ) : ℕ := CoarseConfidenceBudgetCandidate.precision (θ*h/1024)

theorem precision_budget (θ h : ℚ) (hθ : 0 < θ) (hh : 0 < h) :
    ((2 : ℝ)^precision θ h)⁻¹ ≤ (θ : ℝ)*(h : ℝ)/1024 := by
  simpa only [precision,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using
    CoarseConfidenceBudgetCandidate.precision_budget (θ*h/1024) (by positivity)

theorem canonical_floor (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) :
    0 < canonicalFloor f ∧ canonicalFloor f ≤ 1/4 ∧
      (canonicalFloor f)^2 ≤ f ∧ f ≤ 4*(canonicalFloor f)^2 := by
  obtain ⟨hc,hhalf,_,_,hlo,hhi,_⟩ := RationalBalanceDataCandidate.packet_parameters f hf (by linarith)
  change 0 < balance f at hc
  change balance f ≤ 1/2 at hhalf
  change f ≤ (balance f)^2 at hlo
  change (balance f)^2 ≤ (1025/1024)*f at hhi
  dsimp only [canonicalFloor]
  refine ⟨by positivity,by linarith,?_,?_⟩ <;> nlinarith

theorem uniform_budget (f h c θ e ξ τ : ℝ)
    (hf : 0 < f) (hh : 0 < h) (hh1 : h ≤ 1/4) (hhf : h^2 ≤ f)
    (hc : 0 < c) (hfc : f ≤ c^2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (he : e ≤ θ*h/1024) (hξ : ξ ≤ θ*f*h/(2^25)) (hτ : τ ≤ θ*f/1024) :
    6*e/c+96*ξ/c^3+18*τ/c^2 ≤ θ/32 ∧ e ≤ 1/12 ∧ 3*e/c < 1 ∧ ξ ≤ f/4096 :=
  UniformCareAccuracyCandidate.budget f h c θ e ξ τ hf hh hh1 hhf hc hfc hθ hθ1 he hξ hτ

#print axioms canonical_floor
#print axioms uniform_budget
#print axioms precision_budget
end Qatlib.PublicCareAccuracyBudgetCandidate
