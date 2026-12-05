module

public import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
public import Mathlib.Data.Nat.Log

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
/-!
OQ source-PR candidate. Public rational data construct the stated matrix-macro
factors; sqrt values occur only in the similarity proof. The supplied controlled
source and its physical accuracy remain explicit, with synthesis costs separate.
-/
set_option autoImplicit false
namespace Qatlib.RationalBalanceDataCandidate

def circleC (u : ℚ) : ℚ := (1-u^2)/(1+u^2)
def circleS (u : ℚ) : ℚ := 2*u/(1+u^2)

theorem circle_identity (u : ℚ) : (circleC u)^2+(circleS u)^2=1 := by
  have hd : 1+u^2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [circleC,circleS]
  field_simp
  ring

theorem circle_range (u : ℚ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ circleC u ∧ circleC u ≤ 1 ∧ 0 ≤ circleS u := by
  have hd : 0 < 1+u^2 := by positivity
  refine ⟨div_nonneg (by nlinarith) hd.le,?_,div_nonneg (by positivity) hd.le⟩
  exact (div_le_one hd).mpr (by nlinarith [sq_nonneg u])

theorem circle_difference (u v : ℚ) :
    circleC u-circleC v=2*(v-u)*(v+u)/((1+u^2)*(1+v^2)) := by
  have hu : 1+u^2 ≠ 0 := ne_of_gt (by positivity)
  have hv : 1+v^2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [circleC]
  field_simp
  ring

theorem circle_lipschitz (u v : ℚ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    0 ≤ circleC u-circleC v ∧ circleC u-circleC v ≤ 4*(v-u) := by
  have hv0 : 0 ≤ v := hu.trans huv
  have hd : 0 < (1+u^2)*(1+v^2) := by positivity
  have hd1 : 1 ≤ (1+u^2)*(1+v^2) := by nlinarith [sq_nonneg u,sq_nonneg v,mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  rw [circle_difference]
  refine ⟨div_nonneg (by positivity) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ 4*(v-u) := by nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2-(v+u) by linarith)]
    _ ≤ 4*(v-u)*((1+u^2)*(1+v^2)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 4*(v-u) by positivity)

theorem square_lipschitz (u v : ℚ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    0 ≤ (circleC u)^2-(circleC v)^2 ∧ (circleC u)^2-(circleC v)^2 ≤ 8*(v-u) := by
  have hr := circle_range u hu (huv.trans hv)
  have hs := circle_range v (hu.trans huv) hv
  have hd := circle_lipschitz u v hu huv hv
  have hid : (circleC u)^2-(circleC v)^2=(circleC u-circleC v)*(circleC u+circleC v) := by ring
  rw [hid]
  refine ⟨mul_nonneg hd.1 (add_nonneg hr.1 hs.1),?_⟩
  exact (mul_le_mul hd.2 (show circleC u+circleC v ≤ 2 by linarith [hr.2.1,hs.2.1])
    (add_nonneg hr.1 hs.1) (by positivity)).trans_eq (by ring)

/-- One rational comparison per step; the returned lower stereographic
parameter gives the upper, not the lower, cosine-squared approximation. -/
def bracket (t : ℚ) : ℕ → ℚ × ℚ × ℕ
  | 0 => (0,1,0)
  | k+1 =>
      let b := bracket t k
      let m := (b.1+b.2.1)/2
      let value := (circleC m)^2
      if t ≤ value then (m,b.2.1,b.2.2+1) else (b.1,m,b.2.2+1)

theorem bracket_properties (t : ℚ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    0 ≤ (bracket t k).1 ∧ (bracket t k).1 ≤ (bracket t k).2.1 ∧
      (bracket t k).2.1 ≤ 1 ∧ t ≤ (circleC (bracket t k).1)^2 ∧
      (circleC (bracket t k).2.1)^2 ≤ t ∧
      (bracket t k).2.1-(bracket t k).1=1/2^k ∧ (bracket t k).2.2=k := by
  induction k with
  | zero => simpa [bracket,circleC] using ⟨ht1,ht⟩
  | succ k ih =>
    obtain ⟨hl,ho,hu,hlo,hhi,hw,hcount⟩ := ih
    let m := ((bracket t k).1+(bracket t k).2.1)/2
    have hml : (bracket t k).1 ≤ m := by dsimp [m]; linarith
    have hmu : m ≤ (bracket t k).2.1 := by dsimp [m]; linarith
    by_cases hm : t ≤ (circleC m)^2
    · have hb : bracket t (k+1)=(m,(bracket t k).2.1,(bracket t k).2.2+1) := by
        change (if t ≤ (circleC m)^2 then _ else _)=_
        rw [if_pos hm]
      rw [hb]
      dsimp only
      refine ⟨hl.trans hml,hmu,hu,hm,hhi,?_,by omega⟩
      calc
        _ = ((bracket t k).2.1-(bracket t k).1)/2 := by dsimp [m]; ring
        _ = _ := by rw [hw,pow_succ]; ring
    · have hb : bracket t (k+1)=((bracket t k).1,m,(bracket t k).2.2+1) := by
        change (if t ≤ (circleC m)^2 then _ else _)=_
        rw [if_neg hm]
      rw [hb]
      dsimp only
      refine ⟨hl,hml,hmu.trans hu,hlo,(lt_of_not_ge hm).le,?_,by omega⟩
      calc
        _ = ((bracket t k).2.1-(bracket t k).1)/2 := by dsimp [m]; ring
        _ = _ := by rw [hw,pow_succ]; ring

def precision (t : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (8192/t))

theorem precision_bound (t : ℚ) (ht : 0 < t) : 8/(2 : ℚ)^precision t ≤ t/1024 := by
  have hpow : 8192/t ≤ (2 : ℚ)^precision t := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) (Nat.ceil (8192/t)))
  have hp : (0 : ℚ) < 2^precision t := by positivity
  have hh := (div_le_iff₀ ht).mp hpow
  apply (div_le_iff₀ hp).mpr
  nlinarith only [hh]

/-- Share the final bracket and the rational denominator between both returned
rotation coordinates. The count concerns bracket comparisons only. -/
def balanceData (t : ℚ) : (ℚ × ℚ) × ℕ :=
  let b := bracket t (precision t)
  let u := b.1
  let den := 1+u^2
  (((1-u^2)/den,2*u/den),b.2.2)

theorem balanceData_properties (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8) :
    let c := (balanceData t).1.1
    let s := (balanceData t).1.2
    0 < c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧ t ≤ c^2 ∧ c^2 ≤ (1025/1024)*t ∧
      (balanceData t).2=precision t := by
  dsimp only
  have hb := bracket_properties t ht.le (ht1.trans (by norm_num)) (precision t)
  have hr := circle_range _ hb.1 (hb.2.1.trans hb.2.2.1)
  have he := square_lipschitz _ _ hb.1 hb.2.1 hb.2.2.1
  rw [hb.2.2.2.2.2.1] at he
  have hu : (circleC (bracket t (precision t)).1)^2 ≤ (1025/1024)*t := by
    have hstep := he.2.trans (by simpa only [mul_one_div] using precision_bound t ht)
    linarith [hb.2.2.2.2.1]
  change 0 < circleC _ ∧ 0 ≤ circleS _ ∧ (circleC _)^2+(circleS _)^2=1 ∧
    t ≤ (circleC _)^2 ∧ (circleC _)^2 ≤ (1025/1024)*t ∧ _
  exact ⟨by nlinarith [hb.2.2.2.1,hr.1],hr.2.2,circle_identity _,hb.2.2.2.1,hu,hb.2.2.2.2.2.2⟩

structure Packet where
  rotation : ℚ × ℚ
  amplificationScale : ℚ
  hamiltonianScale : ℚ
  certificateGap : ℚ
  comparisons : ℕ
  deriving Repr

def packet (t : ℚ) : Packet :=
  let b := balanceData t
  let c := b.1.1
  { rotation := b.1
    amplificationScale := (144/25)*c^2
    hamiltonianScale := (169/25)*c
    certificateGap := c/8192
    comparisons := b.2 }

def outerDriftWeight : ℚ := 144/169
def outerGramWeight : ℚ := 25/169

def Packet.driftScale (d : Packet) : ℚ := (144/25)*d.rotation.1

theorem packet_scales (t : ℚ) :
    (packet t).amplificationScale=(packet t).driftScale*(packet t).rotation.1 ∧
      (packet t).hamiltonianScale=(packet t).driftScale+(packet t).rotation.1 := by
  dsimp [packet,Packet.driftScale]
  constructor <;> ring

theorem packet_parameters (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8) :
    let d := packet t
    0 < d.rotation.1 ∧ d.rotation.1 ≤ 1/2 ∧ 0 ≤ d.rotation.2 ∧
      d.rotation.1^2+d.rotation.2^2=1 ∧
      t ≤ d.rotation.1^2 ∧ d.rotation.1^2 ≤ (1025/1024)*t ∧
      0 < d.amplificationScale ∧ d.amplificationScale ≤ 369/512 ∧
      65*t/64 < d.amplificationScale/2 ∧
      0 < d.hamiltonianScale ∧ d.hamiltonianScale < 7*d.rotation.1 ∧
      d.hamiltonianScale/d.certificateGap=1384448/25 ∧
      d.hamiltonianScale/d.certificateGap < 57344 ∧ d.comparisons=precision t := by
  dsimp only
  obtain ⟨hc,hs,hcircle,hlo,hhi,hcount⟩ := balanceData_properties t ht ht1
  have hbound : (balanceData t).1.1^2 ≤ (1025/8192 : ℚ) := by nlinarith only [hhi,ht1]
  have hhalf : (balanceData t).1.1 ≤ (1/2 : ℚ) := by nlinarith
  have ha : (144/25 : ℚ)*(balanceData t).1.1^2 ≤ 369/512 := by nlinarith only [hbound]
  have hwindow : 65*t/64 < ((144/25 : ℚ)*(balanceData t).1.1^2)/2 := by nlinarith only [hlo,ht]
  have hr : ((169/25 : ℚ)*(balanceData t).1.1)/((balanceData t).1.1/8192)=1384448/25 := by
    field_simp
    ring
  change 0 < (balanceData t).1.1 ∧ _
  refine ⟨hc,hhalf,hs,hcircle,hlo,hhi,by dsimp [packet]; positivity,ha,hwindow,
    by dsimp [packet]; positivity,?_,hr,?_,hcount⟩
  · dsimp only [packet]
    linarith only [hc]
  · change ((169/25 : ℚ)*(balanceData t).1.1)/((balanceData t).1.1/8192) < 57344
    rw [hr]
    norm_num

theorem exact_outer_calibration (t : ℚ) :
    (packet t).amplificationScale*outerGramWeight=(packet t).rotation.1^2*outerDriftWeight ∧
      (12/13 : ℚ)^2=outerDriftWeight ∧ (5/13 : ℚ)^2=outerGramWeight ∧
      outerDriftWeight+outerGramWeight=1 := by
  dsimp [packet,outerDriftWeight,outerGramWeight]
  constructor
  · ring
  · norm_num

#print axioms balanceData_properties
#print axioms packet_parameters
end Qatlib.RationalBalanceDataCandidate
