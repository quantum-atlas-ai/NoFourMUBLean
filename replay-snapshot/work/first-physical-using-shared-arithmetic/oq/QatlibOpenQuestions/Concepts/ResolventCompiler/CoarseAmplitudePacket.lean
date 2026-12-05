module

public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. A computable rational guard turns an amplitude
interval into the declared coarse t packet, or explicitly refuses.
Only public values enter the guards. Calibration and the good estimation
event occur in the proof of coverage, never in an acceptance predicate. -/
set_option autoImplicit false
namespace Qatlib.CoarseAmplitudePacketCandidate

structure Packet where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def lowerAmp (a e : ℚ) : ℚ := max 0 (a-e)
def upperAmp (a e : ℚ) : ℚ := min 1 (a+e)
def raw (a e : ℚ) : Packet := ⟨128*lowerAmp a e/129,min (1/8) (128*upperAmp a e/127)⟩
def amplitudeGuard (a e : ℚ) : Prop :=
  0 < lowerAmp a e ∧ lowerAmp a e ≤ upperAmp a e ∧ upperAmp a e ≤ 1 ∧
    128*upperAmp a e ≤ 129*lowerAmp a e
def publicGuard (f : ℚ) (p : Packet) : Prop :=
  0 < p.lower ∧ p.lower ≤ p.upper ∧ p.upper ≤ 1/8 ∧ 63*p.upper ≤ 65*p.lower ∧ f ≤ p.lower
instance (a e : ℚ) : Decidable (amplitudeGuard a e) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (f : ℚ) (p : Packet) : Decidable (publicGuard f p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def produce (f a e : ℚ) : Option Packet :=
  if amplitudeGuard a e ∧ publicGuard f (raw a e) then some (raw a e) else none

theorem accepted (f a e : ℚ) (p : Packet) (h : produce f a e=some p) :
    p=raw a e ∧ amplitudeGuard a e ∧ publicGuard f p := by
  unfold produce at h
  split_ifs at h with hg
  · cases Option.some.inj h
    exact ⟨rfl,hg.1,hg.2⟩

theorem amplitude_covers (a e : ℚ) (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (he : |(a : ℝ)-ω| ≤ (e : ℝ)) : (lowerAmp a e : ℝ) ≤ ω ∧ ω ≤ (upperAmp a e : ℝ) := by
  have hh := abs_le.mp he
  simp only [lowerAmp,upperAmp,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_sub,Rat.cast_add]
  exact ⟨max_le hω0 (by linarith),le_min hω1 (by linarith)⟩

theorem raw_covers (a e : ℚ) (ω t : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (he : |(a : ℝ)-ω| ≤ (e : ℝ)) : ((raw a e).lower : ℝ) ≤ t ∧ t ≤ ((raw a e).upper : ℝ) := by
  have hc := amplitude_covers a e ω hω0 hω1 he
  simp only [raw,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
  exact ⟨by linarith,le_min ht1 (by linarith)⟩

theorem accepted_window (f a e : ℚ) (p : Packet) (h : produce f a e=some p)
    (ω t : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (he : |(a : ℝ)-ω| ≤ (e : ℝ)) :
    0 < p.upper ∧ p.upper ≤ 1/8 ∧ t ≤ (p.upper : ℝ) ∧ (p.upper : ℝ) ≤ (65/63 : ℝ)*t ∧
      (p.lower : ℝ) ≤ t ∧ f ≤ p.lower := by
  obtain ⟨hp,_,hg⟩ := accepted f a e p h
  have hc := raw_covers a e ω t hω0 hω1 ht1 hlo hhi he
  rw [← hp] at hc
  have hr : (63 : ℝ)*(p.upper : ℝ) ≤ 65*(p.lower : ℝ) := by exact_mod_cast hg.2.2.2.1
  exact ⟨hg.1.trans_le hg.2.1,hg.2.2.1,hc.2,by linarith,hc.1,hg.2.2.2.2⟩

theorem complete (f a e : ℚ) (hf : 0 < f) (ω t : ℝ) (ht : 2*(f : ℝ) ≤ t) (ht1 : t ≤ 1/8)
    (hlo : (127/128 : ℝ)*t ≤ ω) (hhi : ω ≤ (129/128 : ℝ)*t)
    (he : |(a : ℝ)-ω| ≤ (e : ℝ)) (hsmall : (e : ℝ) ≤ ω/1024) :
    produce f a e=some (raw a e) := by
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hω0 : 0 < ω := by linarith
  have hω1 : ω ≤ 1 := by linarith
  have hc := amplitude_covers a e ω hω0.le hω1 he
  have htcover := raw_covers a e ω t hω0.le hω1 ht1 hlo hhi he
  have habs := abs_le.mp he
  have hl : (a : ℝ)-(e : ℝ) ≤ (lowerAmp a e : ℝ) := by
    simpa only [lowerAmp,Rat.cast_max,Rat.cast_zero,Rat.cast_sub] using le_max_right 0 ((a : ℝ)-(e : ℝ))
  have hu : (upperAmp a e : ℝ) ≤ (a : ℝ)+(e : ℝ) := by
    simpa only [upperAmp,Rat.cast_min,Rat.cast_one,Rat.cast_add] using min_le_right (1 : ℝ) ((a : ℝ)+(e : ℝ))
  have hL : 0 < lowerAmp a e := by
    have : (0 : ℝ) < lowerAmp a e := by linarith
    exact_mod_cast this
  have hLU : lowerAmp a e ≤ upperAmp a e := by exact_mod_cast hc.1.trans hc.2
  have hratio : 128*upperAmp a e ≤ 129*lowerAmp a e := by
    have : (128 : ℝ)*(upperAmp a e : ℝ) ≤ 129*(lowerAmp a e : ℝ) := by linarith
    exact_mod_cast this
  have ha : amplitudeGuard a e := ⟨hL,hLU,min_le_left _ _,hratio⟩
  have hrawLo : (0 : ℝ) < (raw a e).lower := by
    dsimp only [raw]
    exact_mod_cast (div_pos (mul_pos (by norm_num : (0 : ℚ) < 128) hL) (by norm_num : (0 : ℚ) < 129))
  have hrawHi : ((raw a e).upper : ℝ) ≤ 128*(upperAmp a e : ℝ)/127 := by
    simp only [raw,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
    exact min_le_right _ _
  have hrawEq : ((raw a e).lower : ℝ)=128*(lowerAmp a e : ℝ)/129 := by simp [raw]
  have hrR : (128 : ℝ)*(upperAmp a e : ℝ) ≤ 129*(lowerAmp a e : ℝ) := by exact_mod_cast hratio
  have hg : publicGuard f (raw a e) := by
    refine ⟨by exact_mod_cast hrawLo,by exact_mod_cast htcover.1.trans htcover.2,min_le_left _ _,?_,?_⟩
    · have : (63 : ℝ)*((raw a e).upper : ℝ) ≤ 65*((raw a e).lower : ℝ) := by linarith
      exact_mod_cast this
    · have : (f : ℝ) ≤ (raw a e).lower := by linarith
      exact_mod_cast this
  exact if_pos ⟨ha,hg⟩

theorem refuse_zero (f a e : ℚ) (he : |a| ≤ e) : produce f a e=none := by
  have hL : lowerAmp a e=0 := max_eq_left (by linarith [(abs_le.mp he).2])
  simp [produce,amplitudeGuard,hL]

#print axioms accepted
#print axioms amplitude_covers
#print axioms raw_covers
#print axioms accepted_window
#print axioms complete
#print axioms refuse_zero
end Qatlib.CoarseAmplitudePacketCandidate
