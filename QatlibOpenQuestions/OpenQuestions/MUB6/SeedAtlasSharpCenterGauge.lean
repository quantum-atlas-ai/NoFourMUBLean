module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge

/-!
# The original unrounded trigonometric endpoints resolve the first seed gauge to 1/7500
oq_supports: mub6
-/

@[expose] public section

open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 Orientation Trig StoredJacobian StoredJacobian.Seed0
open ForcedCompletion.Seed0 (centerBox actualH all_entries)

def fine (i j : S) (cosine : Bool) : ℚ :=
  if i=0 then (if cosine then 1 else 0)
  else if cosine then (angles (withZero i) j).last.C shortD else -(angles (withZero i) j).last.S shortD

private theorem fine_initial : ∀ i j : S,
    let a := angles (withZero i) j
    initial shortD a.first (a.angle/2^16) (1/2^61)=true := by decide +kernel

private theorem fine_boxes : ∀ i j : S,
    |(centerBox (1/2^18) i j).re.m - fine i j true| + (centerBox (1/2^18) i j).re.r + 1/2^29 +
    (|(centerBox (1/2^18) i j).im.m - fine i j false| + (centerBox (1/2^18) i j).im.r + 1/2^29) ≤ 1/130000 :=
  by decide +kernel

private theorem fine_trig (i j : S) :
    |Real.cos (dephase stored i j:ℚ)-(fine i j true:ℝ)|≤1/2^29 ∧
    |Real.sin (dephase stored i j:ℚ)-(fine i j false:ℝ)|≤1/2^29 := by
  by_cases en : i=0
  · subst i
    have z : dephase stored 0 j=0 := by unfold dephase; ring
    simp [z,fine]
  let a := angles (withZero i) j
  have checked := short_ok (withZero i) j
  change a.check=true at checked
  simp only [Short.check,Bool.and_eq_true] at checked
  have initial' := fine_initial i j
  change initial shortD a.first (a.angle/2^16) (1/2^61)=true at initial'
  have ht := computes_sound (d:=shortD) (by norm_num [shortD]) checked.1.2 _ _ (initial_sound initial')
  have xe : 2^(16:ℕ)*((a.angle/2^16:ℚ):ℝ) = a.angle := by push_cast; ring
  have ee : (4:ℝ)^(16:ℕ)*((1/2^61:ℚ):ℝ) = 1/2^29 := by norm_num
  rw [xe,ee] at ht
  have id : (a.angle:ℝ) = -(dephase stored i j:ℚ) := by
    change ((angles (withZero i) j).angle:ℝ)=_
    rw [angle_ok,angle,exact_indices i en]
    simp only [dephase]
    push_cast
    ring
  obtain ⟨c,s⟩ := ht
  rw [id,Real.cos_neg] at c
  rw [id,Real.sin_neg] at s
  have pos : (0:ℝ)≤2/(shortD:ℝ) := by norm_num [shortD]
  simp only [fine,ite_eq_right en,ite_true,Bool.false_eq_true,ite_false,Rat.cast_neg]
  constructor
  · linarith only [c,pos]
  · rw [show Real.sin (dephase stored i j:ℚ) - (-((a.last.S shortD):ℝ)) =
      -(-Real.sin (dephase stored i j:ℚ)-(a.last.S shortD:ℝ)) by ring,abs_neg]
    linarith only [s,pos]

theorem actual_phase_close_fine (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i j : S) :
    ‖actualH h v i j - unitPhase (dephase stored i j:ℚ)‖≤1/130000 := by
  let b := centerBox (1/2^18) i j
  let z := actualH h v i j
  let a : ℝ := (dephase stored i j:ℚ)
  have mem := all_entries h v hh hv i j
  have re : |z.re-(b.re.m:ℝ)|≤(b.re.r:ℝ) := mem.1
  have im : |z.im-(b.im.m:ℝ)|≤(b.im.r:ℝ) := mem.2
  obtain ⟨c,s⟩ := fine_trig i j
  have num := (Rat.cast_le (K:=ℝ)).mpr (fine_boxes i j)
  push_cast at num
  change |(b.re.m:ℝ)-(fine i j true:ℝ)|+b.re.r+1/2^29+
    (|(b.im.m:ℝ)-(fine i j false:ℝ)|+b.im.r+1/2^29) ≤ 1/130000 at num
  have rc := abs_sub_le z.re (b.re.m:ℝ) (fine i j true:ℝ)
  have ic := abs_sub_le z.im (b.im.m:ℝ) (fine i j false:ℝ)
  have r := abs_sub_le z.re (fine i j true:ℝ) (Real.cos a)
  have t := abs_sub_le z.im (fine i j false:ℝ) (Real.sin a)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |z.re-(unitPhase a).re| + |z.im-(unitPhase a).im| ≤ _
  simp only [unitPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,sub_zero,
    add_zero,Real.exp_zero,one_mul]
  rw [abs_sub_comm] at c s
  linarith only [re,im,num,rc,ic,r,t,c,s]

theorem center_gauge_fine (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖actualH h v i j‖:ℂ)*unitPhase (q i j)=actualH h v i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-NormalGram.lift stored))≤1/7500 :=
  center_gauge_of_close h v (1/130000) (1/7500) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (actual_phase_close_fine h v hh hv)

end QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift
