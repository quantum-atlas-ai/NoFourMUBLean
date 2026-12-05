import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Gauge
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Orientation Trig StoredJacobian NormalGram CenterPhaseLift

abbrev Values := Matrix S S Short

/-- Sine and cosine coordinates of the recorded dephased phase, using the unrounded endpoints. -/
def fine (data : Values) (i j : S) (cosine : Bool) : ℚ :=
  if i=0 then (if cosine then 1 else 0)
  else if cosine then (data i j).last.C shortD else -(data i j).last.S shortD

/-- The given dyadic boxes and the doubled angle traces use the same stored horizontal reference. -/
structure Checks (s : Tables) (stored : Matrix S S ℚ) (data : Values) : Prop where
  traces : ∀ i j, (data i j).check = true
  angles : ∀ i j, i ≠ 0 → (data i j).angle = -dephase stored i j
  initialFine : ∀ i j, let a := data i j
                       initial shortD a.first (a.angle/2^16) (1/2^61) = true
  boxes : ∀ i j,
    |(box s (1/2^26) i j).re.m - fine data i j true| + (box s (1/2^26) i j).re.r + 1/2^29 +
    (|(box s (1/2^26) i j).im.m - fine data i j false| + (box s (1/2^26) i j).im.r + 1/2^29) ≤ 1/2^23
  roundtrip : ∀ i j, |hRat (Matrix.of (dephase stored)) i j-stored i j| ≤ 1/2^40

variable {s : Tables} {stored : Matrix S S ℚ} {data : Values}

private theorem fine_trig (c : Checks s stored data) (i j : S) :
    |Real.cos (dephase stored i j:ℚ)-(fine data i j true:ℝ)|≤1/2^29 ∧
    |Real.sin (dephase stored i j:ℚ)-(fine data i j false:ℝ)|≤1/2^29 := by
  by_cases en : i=0
  · subst i
    have z : dephase stored 0 j=0 := by unfold dephase; ring
    simp [z,fine]
  let a := data i j
  have checked := c.traces i j
  change a.check=true at checked
  simp only [Short.check,Bool.and_eq_true] at checked
  have initial' := c.initialFine i j
  change initial shortD a.first (a.angle/2^16) (1/2^61)=true at initial'
  have ht := computes_sound (d:=shortD) (by norm_num [shortD]) checked.1.2 _ _ (initial_sound initial')
  have xe : 2^(16:ℕ)*((a.angle/2^16:ℚ):ℝ) = a.angle := by push_cast; ring
  have ee : (4:ℝ)^(16:ℕ)*((1/2^61:ℚ):ℝ) = 1/2^29 := by norm_num
  rw [xe,ee] at ht
  have id : (a.angle:ℝ) = -(dephase stored i j:ℚ) := by
    change ((data i j).angle:ℝ)=_
    exact_mod_cast c.angles i j en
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

private theorem entry_close (c : Checks s stored data) (H : Matrix S S ℂ)
    (memH : ∀ i j, (box s (1/2^26) i j).Mem (H i j)) (i j : S) :
    ‖H i j - unitPhase (dephase stored i j:ℚ)‖≤1/2^23 := by
  let b := box s (1/2^26) i j
  let z := H i j
  let a : ℝ := (dephase stored i j:ℚ)
  have mem := memH i j
  have re : |z.re-(b.re.m:ℝ)|≤(b.re.r:ℝ) := mem.1
  have im : |z.im-(b.im.m:ℝ)|≤(b.im.r:ℝ) := mem.2
  obtain ⟨cosine,sine⟩ := fine_trig c i j
  have num := (Rat.cast_le (K:=ℝ)).mpr (c.boxes i j)
  push_cast at num
  change |(b.re.m:ℝ)-(fine data i j true:ℝ)|+b.re.r+1/2^29+
    (|(b.im.m:ℝ)-(fine data i j false:ℝ)|+b.im.r+1/2^29) ≤ 1/2^23 at num
  have rc := abs_sub_le z.re (b.re.m:ℝ) (fine data i j true:ℝ)
  have ic := abs_sub_le z.im (b.im.m:ℝ) (fine data i j false:ℝ)
  have r := abs_sub_le z.re (fine data i j true:ℝ) (Real.cos a)
  have t := abs_sub_le z.im (fine data i j false:ℝ) (Real.sin a)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |z.re-(unitPhase a).re| + |z.im-(unitPhase a).im| ≤ _
  simp only [unitPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,sub_zero,
    add_zero,Real.exp_zero,one_mul]
  rw [abs_sub_comm] at cosine sine
  linarith only [re,im,num,rc,ic,r,t,cosine,sine]

/-- The lifted complex phases lie on the horizontal branch with a Euclidean error of at most 2⁻¹⁸. -/
theorem center (c : Checks s stored data) (H : Matrix S S ℂ)
    (memH : ∀ i j, (box s (1/2^26) i j).Mem (H i j)) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ 1/2^18 :=
  matrix_gauge_of_close H stored c.roundtrip (1/2^23) (1/2^18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (entry_close c H memH)

/-- The same checked entrywise error gives a sharper horizontal bound by
substituting the actual scalar mass into the gauge inequality. -/
theorem center_tighter (c : Checks s stored data) (H : Matrix S S ℂ)
    (memH : ∀ i j, (box s (1/2^26) i j).Mem (H i j)) :
    ∃ q : Matrix S S ℝ, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored))≤1/480000 :=
  matrix_gauge_of_close H stored c.roundtrip (1/2^23) (1/480000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (entry_close c H memH)

#print axioms center_tighter
#print axioms center
end MUB6Joint.PilotBox.Gauge
