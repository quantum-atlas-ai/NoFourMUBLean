module

public import Qatlib.Concepts.CoherentSim.CoherentOAA.ScaleEightCoherentAmplification
public import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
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
Generic candidate retained in this OQ source PR. The finite attenuation data
are computed by rational comparisons; real trigonometric constants appear only
in the correctness proof. This proves matrix-macro semantics and costs, not a
compiler to a universal elementary gate set or the original CARE pipeline.
-/
set_option autoImplicit false
namespace Qatlib.RationalAttenuationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix.Norms.L2Operator

def triple (x : ℝ) : ℝ := 3*x-4*x^3
def ninth (x : ℝ) : ℝ := triple (triple x)
def tripleQ (x : ℚ) : ℚ := 3*x-4*x^3
def ninthQ (x : ℚ) : ℚ := tripleQ (tripleQ x)

theorem ninthQ_cast (x : ℚ) : (ninthQ x : ℝ) = ninth (x : ℝ) := by
  simp [ninthQ, tripleQ, ninth, triple]

theorem triple_strictMonoOn : StrictMonoOn triple (Set.Icc (0 : ℝ) (3/8)) := by
  intro x hx y hy hxy
  have hxx : x^2 ≤ (9/64 : ℝ) := by nlinarith [hx.1,hx.2]
  have hyy : y^2 ≤ (9/64 : ℝ) := by nlinarith [hy.1,hy.2]
  have hxyb : x*y ≤ (9/64 : ℝ) := by
    have h := mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0 : ℝ) ≤ 3/8)
    norm_num at h
    exact h
  have hf : 0 < 3-4*(y^2+x*y+x^2) := by nlinarith
  have hid : triple y-triple x = (y-x)*(3-4*(y^2+x*y+x^2)) := by
    unfold triple
    ring
  apply sub_pos.mp
  rw [hid]
  exact mul_pos (sub_pos.mpr hxy) hf

theorem triple_range {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/8)) :
    triple x ∈ Set.Icc (0 : ℝ) (3/8) := by
  have hx2 : x^2 ≤ (1/64 : ℝ) := by nlinarith [hx.1,hx.2]
  have hpos := mul_nonneg hx.1 (show 0 ≤ 3-4*x^2 by nlinarith)
  constructor
  · unfold triple
    nlinarith
  · unfold triple
    nlinarith [pow_nonneg hx.1 3, hx.2]

theorem ninth_strictMonoOn : StrictMonoOn ninth (Set.Icc (0 : ℝ) (1/8)) := by
  intro x hx y hy hxy
  apply triple_strictMonoOn (triple_range hx) (triple_range hy)
  exact triple_strictMonoOn ⟨hx.1,hx.2.trans (by norm_num)⟩
    ⟨hy.1,hy.2.trans (by norm_num)⟩ hxy

theorem ninth_endpoints : ninth (1/32) < 1/2 ∧ 1/2 < ninth (1/16) := by
  norm_num [ninth, triple]

noncomputable def root : ℝ := Real.sin (Real.pi/54)

theorem ninth_root : ninth root = 1/2 := by
  unfold ninth triple root
  rw [← Real.sin_three_mul, ← Real.sin_three_mul]
  rw [show 3*(3*(Real.pi/54)) = Real.pi/6 by ring, Real.sin_pi_div_six]

theorem root_range : root ∈ Set.Icc (0 : ℝ) (1/8) := by
  have h := scaleEight_parameter_bounds
  change 0 < 8*root ∧ 8*root ≤ 1 at h
  constructor <;> linarith [h.1,h.2]

theorem root_bracket : root ∈ Set.Icc (1/32 : ℝ) (1/16) := by
  constructor
  · by_contra h
    have hh := ninth_strictMonoOn root_range (show (1/32 : ℝ) ∈ Set.Icc 0 (1/8) by norm_num)
      (lt_of_not_ge h)
    rw [ninth_root] at hh
    linarith [ninth_endpoints.1]
  · by_contra h
    have hh := ninth_strictMonoOn (show (1/16 : ℝ) ∈ Set.Icc 0 (1/8) by norm_num) root_range
      (lt_of_not_ge h)
    rw [ninth_root] at hh
    linarith [ninth_endpoints.2]

/-- Finite rational comparisons only; no sine, pi, unknown source or real oracle. -/
def rootBracket : ℕ → ℚ × ℚ × ℕ
  | 0 => (1/32,1/16,0)
  | b+1 =>
      let s := rootBracket b
      let mid := (s.1+s.2.1)/2
      if ninthQ mid ≤ 1/2 then (mid,s.2.1,s.2.2+1) else (s.1,mid,s.2.2+1)

theorem rootBracket_properties (b : ℕ) :
    1/32 ≤ (rootBracket b).1 ∧ (rootBracket b).1 ≤ (rootBracket b).2.1 ∧
      (rootBracket b).2.1 ≤ 1/16 ∧ ((rootBracket b).1 : ℝ) ≤ root ∧
      root ≤ ((rootBracket b).2.1 : ℝ) ∧
      (rootBracket b).2.1-(rootBracket b).1 = 1/(32*2^b) ∧
      (rootBracket b).2.2 = b := by
  induction b with
  | zero =>
    norm_num [rootBracket]
    exact root_bracket
  | succ b ih =>
    obtain ⟨hl,ho,hu,hrl,hrh,hw,hc⟩ := ih
    let mid := ((rootBracket b).1+(rootBracket b).2.1)/2
    have hml : (rootBracket b).1 ≤ mid := by dsimp [mid]; linarith
    have hmh : mid ≤ (rootBracket b).2.1 := by dsimp [mid]; linarith
    have hmr : (mid : ℝ) ∈ Set.Icc (0 : ℝ) (1/8) := by
      constructor
      · exact_mod_cast (show (0 : ℚ) ≤ mid by linarith)
      · have hq : mid ≤ (1/8 : ℚ) := by linarith
        have hh : (mid : ℝ) ≤ ((1/8 : ℚ) : ℝ) := Rat.cast_le.mpr hq
        norm_num at hh
        exact hh
    by_cases hm : ninthQ mid ≤ 1/2
    · have hmr' : (mid : ℝ) ≤ root := by
        by_contra hn
        have hh := ninth_strictMonoOn root_range hmr (lt_of_not_ge hn)
        have he : ninth (mid : ℝ) ≤ 1/2 := by
          rw [← ninthQ_cast]
          have hh : (ninthQ mid : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hm
          norm_num at hh
          exact hh
        rw [ninth_root] at hh
        linarith
      have hb : rootBracket (b+1) = (mid,(rootBracket b).2.1,(rootBracket b).2.2+1) := by
        change (if ninthQ mid ≤ 1/2 then _ else _) = _
        rw [if_pos hm]
      rw [hb]
      dsimp only
      refine ⟨hl.trans hml,hmh,hu,hmr',hrh,?_,by omega⟩
      calc
        _ = ((rootBracket b).2.1-(rootBracket b).1)/2 := by dsimp [mid]; ring
        _ = (1/(32*2^b))/2 := by rw [hw]
        _ = _ := by rw [pow_succ]; ring
    · have hmr' : root ≤ (mid : ℝ) := by
        by_contra hn
        have hh := ninth_strictMonoOn hmr root_range (lt_of_not_ge hn)
        have he : (1/2 : ℝ) < ninth (mid : ℝ) := by
          rw [← ninthQ_cast]
          have hh : ((1/2 : ℚ) : ℝ) < (ninthQ mid : ℝ) := Rat.cast_lt.mpr (lt_of_not_ge hm)
          norm_num at hh
          exact hh
        rw [ninth_root] at hh
        linarith
      have hb : rootBracket (b+1) = ((rootBracket b).1,mid,(rootBracket b).2.2+1) := by
        change (if ninthQ mid ≤ 1/2 then _ else _) = _
        rw [if_neg hm]
      rw [hb]
      dsimp only
      refine ⟨hl,hml,hmh.trans hu,hrl,hmr',?_,by omega⟩
      calc
        _ = ((rootBracket b).2.1-(rootBracket b).1)/2 := by dsimp [mid]; ring
        _ = (1/(32*2^b))/2 := by rw [hw]
        _ = _ := by rw [pow_succ]; ring

def cosineQ (b : ℕ) : ℚ :=
  let s := rootBracket b
  8*(s.1+s.2.1)/2

theorem cosineQ_range (b : ℕ) : 1/4 ≤ cosineQ b ∧ cosineQ b ≤ 1/2 := by
  obtain ⟨hl,ho,hu,_,_,_,_⟩ := rootBracket_properties b
  unfold cosineQ
  constructor <;> linarith

theorem cosineQ_error (b : ℕ) : |(cosineQ b : ℝ)-8*root| ≤ 1/(8*2^b) := by
  obtain ⟨_,_,_,hl,hu,hw,_⟩ := rootBracket_properties b
  have he : ((rootBracket b).2.1 : ℝ)-((rootBracket b).1 : ℝ) = 1/(32*2^b) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hw
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow] using h
  have hscale : (1 : ℝ)/(8*2^b) = 4*(1/(32*2^b)) := by ring
  rw [hscale]
  simp only [cosineQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith

def cosineData (b k : ℕ) : ℚ × ℚ := rationalPayoffCS (1-(cosineQ b)^2) k

/-- One shared execution of the root and two square-root brackets produces
both rational circle entries and its comparison counter. -/
def producedData (b k : ℕ) : (ℚ × ℚ) × ℕ :=
  let r := rootBracket b
  let a := 8*(r.1+r.2.1)/2
  let q := 1-a^2
  let x := rationalSqrtBracket q k
  let y := rationalSqrtBracket (1-q) k
  let t := x.1/(1+y.1)
  (((1-t^2)/(1+t^2),2*t/(1+t^2)),r.2.2+x.2.2+y.2.2)

theorem producedData_value (b k : ℕ) : (producedData b k).1 = cosineData b k := rfl

theorem cosineData_circle (b k : ℕ) : (cosineData b k).1^2+(cosineData b k).2^2=1 :=
  rationalPayoffCS_circle _ _

theorem cosineData_error (b k : ℕ) :
    |((cosineData b k).1 : ℝ)-(cosineQ b : ℝ)| ≤ 16/2^k ∧
      |((cosineData b k).2 : ℝ)-Real.sqrt (1-(cosineQ b : ℝ)^2)| ≤ 16/2^k := by
  have ha := cosineQ_range b
  have hq0 : 0 ≤ 1-(cosineQ b)^2 := by nlinarith [ha.1,ha.2]
  have hq1 : 1-(cosineQ b)^2 ≤ 1 := by nlinarith [sq_nonneg (cosineQ b)]
  have h := rationalPayoffCS_sqrt_error (1-(cosineQ b)^2) k hq0 hq1
  have ha0 : (0 : ℝ) ≤ cosineQ b := Rat.cast_nonneg.mpr (by linarith [ha.1])
  simpa only [cosineData,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,sub_sub_cancel,
    Real.sqrt_sq ha0] using h

theorem sqrt_complement_lipschitz {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1/2) :
    |Real.sqrt (1-a^2)-Real.sqrt (1-b^2)| ≤ |a-b| := by
  have hpa : 0 ≤ 1-a^2 := by nlinarith
  have hpb : 0 ≤ 1-b^2 := by nlinarith
  have hsa : (Real.sqrt (1-a^2))^2 = 1-a^2 := Real.sq_sqrt hpa
  have hsb : (Real.sqrt (1-b^2))^2 = 1-b^2 := Real.sq_sqrt hpb
  have hla : 1/2 ≤ Real.sqrt (1-a^2) := by
    nlinarith [Real.sqrt_nonneg (1-a^2)]
  have hlb : 1/2 ≤ Real.sqrt (1-b^2) := by
    nlinarith [Real.sqrt_nonneg (1-b^2)]
  have hid : (Real.sqrt (1-a^2)-Real.sqrt (1-b^2)) *
      (Real.sqrt (1-a^2)+Real.sqrt (1-b^2)) = -(a-b)*(a+b) := by
    nlinarith
  have hab : |a+b| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hsum : 1 ≤ |Real.sqrt (1-a^2)+Real.sqrt (1-b^2)| := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  calc
    _ ≤ |Real.sqrt (1-a^2)-Real.sqrt (1-b^2)| *
        |Real.sqrt (1-a^2)+Real.sqrt (1-b^2)| := by
          nlinarith [abs_nonneg (Real.sqrt (1-a^2)-Real.sqrt (1-b^2))]
    _ = |a-b| * |a+b| := by rw [← abs_mul, hid, abs_mul, abs_neg]
    _ ≤ |a-b| := by nlinarith [abs_nonneg (a-b)]

noncomputable def rotation (c s : ℝ) : Matrix Bool Bool ℂ := fun a b =>
  if a then (if b then c else s) else (if b then -s else c)

theorem rotation_unitary (c s : ℝ) (h : c^2+s^2=1) :
    rotation c s ∈ Matrix.unitaryGroup Bool ℂ := by
  have hC : (c : ℂ)^2+(s : ℂ)^2=1 := by exact_mod_cast h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp [rotation, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] <;>
    linear_combination hC

theorem rotation_error (c s a t : ℝ) :
    ‖rotation c s-rotation a t‖ ≤ |c-a|+|s-t| := by
  have hJ : rotation 0 1 ∈ Matrix.unitaryGroup Bool ℂ := rotation_unitary 0 1 (by norm_num)
  have he : rotation c s-rotation a t =
      (c-a) • (1 : Matrix Bool Bool ℂ)+(s-t) • rotation 0 1 := by
    ext i j
    cases i <;> cases j <;> simp [rotation, Complex.real_smul]
    all_goals ring
  rw [he]
  calc
    _ ≤ ‖(c-a) • (1 : Matrix Bool Bool ℂ)‖+‖(s-t) • rotation 0 1‖ := norm_add_le _ _
    _ = |c-a| * ‖(1 : Matrix Bool Bool ℂ)‖+|s-t| * ‖rotation 0 1‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |c-a|+|s-t| := by
      have h1 := l2_norm_one_le (I := Bool)
      have h2 := l2_norm_unitary_le_one hJ
      exact add_le_add
        ((mul_le_mul_of_nonneg_left h1 (abs_nonneg (c-a))).trans_eq (mul_one _))
        ((mul_le_mul_of_nonneg_left h2 (abs_nonneg (s-t))).trans_eq (mul_one _))

noncomputable def finiteAttenuation (b k : ℕ) : Matrix Bool Bool ℂ :=
  let cs := (producedData b k).1
  rotation (cs.1 : ℝ) (cs.2 : ℝ)

theorem finiteAttenuation_unitary (b k : ℕ) :
    finiteAttenuation b k ∈ Matrix.unitaryGroup Bool ℂ := by
  apply rotation_unitary
  exact_mod_cast cosineData_circle b k

theorem finiteAttenuation_error (b k : ℕ) :
    ‖finiteAttenuation b k-scaleEightAttenuation‖ ≤ 32/2^k+1/(4*2^b) := by
  have hq := cosineQ_range b
  have ha0 : (0 : ℝ) ≤ cosineQ b := Rat.cast_nonneg.mpr (by linarith [hq.1])
  have ha1 : (cosineQ b : ℝ) ≤ 1/2 := by
    have h : (cosineQ b : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hq.2
    norm_num at h
    exact h
  have hr0 : 0 ≤ 8*root := by linarith [root_bracket.1]
  have hr1 : 8*root ≤ 1/2 := by linarith [root_bracket.2]
  have hs := sqrt_complement_lipschitz ha0 ha1 hr0 hr1
  have hd := cosineData_error b k
  have hr := cosineQ_error b
  have hc : |((cosineData b k).1 : ℝ)-8*root| ≤ 16/2^k+1/(8*2^b) :=
    (abs_sub_le _ _ _).trans (add_le_add hd.1 hr)
  have ht : |((cosineData b k).2 : ℝ)-Real.sqrt (1-(8*root)^2)| ≤
      16/2^k+1/(8*2^b) :=
    (abs_sub_le _ _ _).trans (add_le_add hd.2 (hs.trans hr))
  change ‖rotation _ _-rotation (8*root) (Real.sqrt (1-(8*root)^2))‖ ≤ _
  apply (rotation_error _ _ _ _).trans
  calc
    _ ≤ (16/2^k+1/(8*2^b))+(16/2^k+1/(8*2^b)) := add_le_add hc ht
    _ = _ := by ring

def attenuationComparisons (b k : ℕ) : ℕ :=
  let q := 1-(cosineQ b)^2
  (rootBracket b).2.2+(rationalSqrtBracket q k).2.2+
    (rationalSqrtBracket (1-q) k).2.2

theorem attenuationComparisons_eq (b k : ℕ) : attenuationComparisons b k = b+2*k := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := rootBracket_properties b
  have ha := cosineQ_range b
  have hq0 : 0 ≤ 1-(cosineQ b)^2 := by nlinarith [ha.1,ha.2]
  have hq1 : 1-(cosineQ b)^2 ≤ 1 := by nlinarith [sq_nonneg (cosineQ b)]
  have h := rational_sqrt_bracket_actual_interval_and_comparisons
    (1-(cosineQ b)^2) k hq0 hq1
  have h' := rational_sqrt_bracket_actual_interval_and_comparisons
    (1-(1-(cosineQ b)^2)) k (by linarith) (by linarith)
  simp only [attenuationComparisons,hc,h.2.2.2.2.2.2.1,h'.2.2.2.2.2.2.1]
  omega

theorem producedData_comparisons (b k : ℕ) : (producedData b k).2 = b+2*k := by
  change attenuationComparisons b k = _
  exact attenuationComparisons_eq b k

theorem finiteAttenuation_allocated_error (k : ℕ) :
    ‖finiteAttenuation (k+6) k-scaleEightAttenuation‖ ≤ (32+1/256 : ℝ)/2^k := by
  apply (finiteAttenuation_error (k+6) k).trans_eq
  rw [pow_add]
  norm_num
  ring

end Qatlib.RationalAttenuationCandidate
