module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The stored center and a quantitative lift back to dephased phases
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 Orientation StoredJacobian StoredJacobian.Seed0
open ForcedCompletion.Seed0 (centerBox actualH all_entries)
abbrev S := Fin 6

def dephase {R : Type*} [AddGroup R] (q : Matrix S S R) (i j : S) :=
  q i j-q i 0-q 0 j+q 0 0

def withZero : S→P := ![0,0,1,2,3,4]

private theorem exact_indices : ∀ i : S, i≠0 → rows (withZero i)=(0,i) := by decide +kernel

def proposal (i j : S) (cosine : Bool) : ℚ :=
  if i=0 then (if cosine then 1 else 0) else (angles (withZero i) j).coeff cosine

private theorem base_enclosure (i j : S) :
    |Real.cos (dephase stored i j:ℚ) - (proposal i j true:ℝ)|≤1/32768 ∧
    |Real.sin (dephase stored i j:ℚ) - (proposal i j false:ℝ)|≤1/32768 := by
  by_cases en : i=0
  · subst i
    have z : dephase stored 0 j=0 := by unfold dephase; ring
    simp [z,proposal]
  have id : angle stored (withZero i) j = -dephase stored i j := by
    rw [angle,exact_indices i en]
    simp only [dephase]
    ring
  have c := (angles (withZero i) j).sound (short_ok _ _) true
  have s := (angles (withZero i) j).sound (short_ok _ _) false
  rw [angle_ok,id] at c s
  simpa only [proposal,ite_eq_right en,trigWeight,ite_true,Bool.false_eq_true,ite_false,Rat.cast_neg,
    Real.cos_neg,Real.sin_neg,neg_neg] using And.intro c s

private theorem errors : ∀ i j : S,
    |(centerBox (1/2^18) i j).re.m - proposal i j true| + (centerBox (1/2^18) i j).re.r + 1/32768 +
    (|(centerBox (1/2^18) i j).im.m - proposal i j false| + (centerBox (1/2^18) i j).im.r + 1/32768) ≤ 1/8192 :=
  by decide +kernel

noncomputable def unitPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem actual_phase_close (h v : Space) (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε) (i j : S) :
    ‖actualH h v i j - unitPhase (dephase stored i j:ℚ)‖≤1/8192 := by
  let b := centerBox (1/2^18) i j
  let z := actualH h v i j
  let a : ℝ := (dephase stored i j:ℚ)
  have mem := all_entries h v hh hv i j
  have re : |z.re-(b.re.m:ℝ)|≤(b.re.r:ℝ) := mem.1
  have im : |z.im-(b.im.m:ℝ)|≤(b.im.r:ℝ) := mem.2
  obtain ⟨c,s⟩ := base_enclosure i j
  have num := (Rat.cast_le (K:=ℝ)).mpr (errors i j)
  push_cast at num
  change |(b.re.m:ℝ)-(proposal i j true:ℝ)|+b.re.r+1/32768+
    (|(b.im.m:ℝ)-(proposal i j false:ℝ)|+b.im.r+1/32768) ≤ 1/8192 at num
  have rc := abs_sub_le z.re (b.re.m:ℝ) (proposal i j true:ℝ)
  have ic := abs_sub_le z.im (b.im.m:ℝ) (proposal i j false:ℝ)
  have r := abs_sub_le z.re (proposal i j true:ℝ) (Real.cos a)
  have t := abs_sub_le z.im (proposal i j false:ℝ) (Real.sin a)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |z.re-(unitPhase a).re| + |z.im-(unitPhase a).im| ≤ _
  simp only [unitPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,sub_zero,
    add_zero,Real.exp_zero,one_mul]
  rw [abs_sub_comm] at c s
  linarith only [re,im,num,rc,ic,r,t,c,s]

theorem arg_near_one (u : ℂ) (near : ‖u-1‖≤1/2) : |u.arg|≤2*‖u-1‖ := by
  have dr : |u.re-1|≤‖u-1‖ := by simpa using Complex.abs_re_le_norm (u-1)
  have di : |u.im|≤‖u-1‖ := by simpa using Complex.abs_im_le_norm (u-1)
  have hr : 1/2≤u.re := by linarith only [(abs_le.mp dr).1,near]
  have pos : 0<u.re := by linarith
  have arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl pos))
  have branch : Real.arctan (u.im/u.re)=u.arg := by rw [←Complex.tan_arg,Real.arctan_tan arg.1 arg.2]
  calc
    |u.arg| = |Real.arctan (u.im/u.re)| := congrArg abs branch.symm
    _ ≤ |u.im/u.re| := Real.abs_arctan_le_abs
    _ = |u.im|/u.re := by rw [abs_div,abs_of_pos pos]
    _ ≤ 2*‖u-1‖ := (div_le_iff₀ pos).mpr (by nlinarith only [di,mul_nonneg (norm_nonneg (u-1)) (sub_nonneg.mpr hr)])

/-- This produces the actual phase of a complex entry even before a separate flatness lemma
identifies its norm with one. The relative argument is centered at the stored phase. -/
theorem lift_polar (z : ℂ) (a e : ℝ) (small : e≤1/2) (close : ‖z-unitPhase a‖≤e) :
    ∃ t : ℝ, (‖z‖:ℂ)*unitPhase t=z ∧ |t-a|≤2*e := by
  let u := z*unitPhase (-a)
  have unit (b : ℝ) : ‖unitPhase b‖=1 := by simp [unitPhase,Complex.norm_exp]
  have prod (b c : ℝ) : unitPhase b*unitPhase c=unitPhase (b+c) := by
    simp only [unitPhase,Complex.ofReal_add,add_mul,Complex.exp_add]
  have cancel : unitPhase a*unitPhase (-a)=1 := by rw [prod,add_neg_cancel]; simp [unitPhase]
  have nu : ‖u‖=‖z‖ := by rw [show u=z*unitPhase (-a) from rfl,norm_mul,unit,mul_one]
  have ph : (‖u‖:ℂ)*unitPhase u.arg=u := Complex.norm_mul_exp_arg_mul_I u
  have diff : ‖u-1‖≤e := by
    rw [show u-1=(z-unitPhase a)*unitPhase (-a) by rw [sub_mul,cancel],norm_mul,unit,mul_one]
    exact close
  refine ⟨a+u.arg,?_,?_⟩
  · calc
      _ = unitPhase a*((‖u‖:ℂ)*unitPhase u.arg) := by rw [←prod,nu]; ring
      _ = z := by rw [ph,show unitPhase a*u=(unitPhase a*unitPhase (-a))*z by dsimp [u]; ring,cancel,one_mul]
  · rw [add_sub_cancel_left]
    linarith only [arg_near_one u (diff.trans small),diff]

end QatlibOpenQuestions.MUB6.SeedAtlas.CenterPhaseLift
