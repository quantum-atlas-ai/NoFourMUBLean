module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasAffineArithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine enclosures of a phase on one cell of a real parameter cube
oq_supports: mub6
-/

@[expose] public section
set_option warningAsError true
set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine

def baseError : ℚ := 2 / 2^40
def coordRadius (l : I → ℚ) : ℚ := ∑ j, |l j|
noncomputable def perturb (l : I → ℚ) (u : I → ℝ) : ℝ := ∑ j, (l j:ℝ)*u j
def cosP (h : ℚ) : ℚ := 1-h^2/2
def sinP (h : ℚ) : ℚ := h-h^3/6
def cosMid (c s h : ℚ) : ℚ := c*cosP h-s*sinP h
def sinMid (c s h : ℚ) : ℚ := s*cosP h+c*sinP h
def midError (h : ℚ) : ℚ := 2*baseError+2*(|h|^4*(5/96)+|h|^5/100)
def phaseError (h : ℚ) (l : I→ℚ) : ℚ :=
  midError h * (1+coordRadius l)+(coordRadius l)^2

def cosForm (c s h : ℚ) (l : I→ℚ) : Form :=
  ⟨cosMid c s h,fun j => -sinMid c s h*l j,phaseError h l⟩
def sinForm (c s h : ℚ) (l : I→ℚ) : Form :=
  ⟨sinMid c s h,fun j => cosMid c s h*l j,phaseError h l⟩

private theorem approxProduct {x y a b e f : ℝ} (hx : |x-a|≤e) (hy : |y-b|≤f)
    (hy1 : |y|≤1) (ha : |a|≤2) : |x*y-a*b|≤e+2*f := by
  have eq : x*y-a*b = (x-a)*y+a*(y-b) := by ring
  rw [eq]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  have e0 := (abs_nonneg _).trans hx
  have h1 := mul_le_mul hx hy1 (abs_nonneg _) e0
  simpa only [mul_one] using add_le_add h1 (mul_le_mul ha hy (abs_nonneg _) (by norm_num))

private theorem centered_trig (x : ℝ) (c s h : ℚ)
    (hc : |Real.cos x-(c:ℝ)|≤(baseError:ℝ)) (hs : |Real.sin x-(s:ℝ)|≤(baseError:ℝ))
    (cu : |c|≤2) (su : |s|≤2) (hu : |h|≤1) :
    |Real.cos (x+h)-(cosMid c s h:ℝ)| ≤ (midError h:ℝ) ∧
    |Real.sin (x+h)-(sinMid c s h:ℝ)| ≤ (midError h:ℝ) := by
  have h1 : |(h:ℝ)|≤1 := by exact_mod_cast hu
  have cc : |Real.cos (h:ℝ)-(cosP h:ℝ)| ≤ |(h:ℝ)|^4*(5/96) := by
    simpa [cosP] using Real.cos_bound h1
  have ss : |Real.sin (h:ℝ)-(sinP h:ℝ)| ≤ |(h:ℝ)|^5/100 := by
    simpa [sinP] using Real.sin_bound h1
  have cup : |(c:ℝ)|≤2 := by exact_mod_cast cu
  have sup : |(s:ℝ)|≤2 := by exact_mod_cast su
  have a := approxProduct hc cc (Real.abs_cos_le_one _) cup
  have b := approxProduct hs ss (Real.abs_sin_le_one _) sup
  have e := approxProduct hs cc (Real.abs_cos_le_one _) sup
  have f := approxProduct hc ss (Real.abs_sin_le_one _) cup
  constructor
  · rw [Real.cos_add]
    simp only [cosMid,midError,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_abs,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
    have eq : Real.cos x*Real.cos h-Real.sin x*Real.sin h-
        ((c:ℝ)*(cosP h:ℝ)-(s:ℝ)*(sinP h:ℝ)) =
        (Real.cos x*Real.cos h-(c:ℝ)*(cosP h:ℝ))-(Real.sin x*Real.sin h-(s:ℝ)*(sinP h:ℝ)) := by ring
    rw [eq]; exact (abs_sub ..).trans (by linarith only [a,b])
  · rw [Real.sin_add]
    simp only [sinMid,midError,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
    have eq : Real.sin x*Real.cos h+Real.cos x*Real.sin h-
        ((s:ℝ)*(cosP h:ℝ)+(c:ℝ)*(sinP h:ℝ)) =
        (Real.sin x*Real.cos h-(s:ℝ)*(cosP h:ℝ))+(Real.cos x*Real.sin h-(c:ℝ)*(sinP h:ℝ)) := by ring
    rw [eq]; exact (abs_add_le ..).trans (by linarith only [e,f])

private theorem linear_trig_error (x d : ℝ) (hd : |d|≤1) :
    |Real.cos (x+d)-(Real.cos x-Real.sin x*d)|≤d^2 ∧
    |Real.sin (x+d)-(Real.sin x+Real.cos x*d)|≤d^2 := by
  have c : |Real.cos d-1| ≤ d^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=d)]
  have s : |Real.sin d-d| ≤ d^2/2 := by
    have a := Real.sin_bound hd
    have b := abs_sub_le (Real.sin d) (d-d^3/6) d
    rw [show d-d^3/6-d = -(d^3/6) by ring,abs_neg,abs_div,abs_pow] at b
    have p3 : |d|^3≤|d|^2 := pow_le_pow_of_le_one (abs_nonneg _) hd (by decide)
    have p5 : |d|^5≤|d|^2 := pow_le_pow_of_le_one (abs_nonneg _) hd (by decide)
    norm_num1 at b
    rw [← sq_abs d]
    linarith only [a,b,p3,p5,sq_nonneg |d|]
  have base (y a : ℝ) (h : |y|≤1) (ha : |a|≤d^2/2) : |y*a|≤d^2/2 := by
    rw [abs_mul]; simpa using mul_le_mul h ha (abs_nonneg _) (by norm_num)
  constructor
  · rw [Real.cos_add,show Real.cos x*Real.cos d-Real.sin x*Real.sin d-(Real.cos x-Real.sin x*d) =
      Real.cos x*(Real.cos d-1) - Real.sin x*(Real.sin d-d) by ring]
    apply (abs_sub ..).trans
    calc _ ≤ d^2/2+d^2/2 := add_le_add
           (base (Real.cos x) (Real.cos d-1) (Real.abs_cos_le_one _) c)
           (base (Real.sin x) (Real.sin d-d) (Real.abs_sin_le_one _) s)
         _ = _ := by ring
  · rw [Real.sin_add,show Real.sin x*Real.cos d+Real.cos x*Real.sin d-(Real.sin x+Real.cos x*d) =
      Real.sin x*(Real.cos d-1) + Real.cos x*(Real.sin d-d) by ring]
    apply (abs_add_le ..).trans
    calc _ ≤ d^2/2+d^2/2 := add_le_add
           (base (Real.sin x) (Real.cos d-1) (Real.abs_sin_le_one _) c)
           (base (Real.cos x) (Real.sin d-d) (Real.abs_cos_le_one _) s)
         _ = _ := by ring

theorem phase_forms_mem (x : ℝ) (c s h : ℚ) (l : I→ℚ) (u : I→ℝ)
    (hc : |Real.cos x-(c:ℝ)|≤(baseError:ℝ)) (hs : |Real.sin x-(s:ℝ)|≤(baseError:ℝ))
    (cu : |c|≤2) (su : |s|≤2) (hh : |h|≤1) (hl : coordRadius l≤1) (hu : ∀ i, |u i|≤1) :
    (cosForm c s h l).Mem u (Real.cos (x+h+perturb l u)) ∧
    (sinForm c s h l).Mem u (Real.sin (x+h+perturb l u)) := by
  let d := perturb l u
  have db : |d|≤(coordRadius l:ℝ) := Form.linear_bound ⟨0,l,0⟩ u hu
  have du : |d|≤1 := db.trans (by exact_mod_cast hl)
  have d2 : d^2 ≤ (coordRadius l:ℝ)^2 := (sq_le_sq).2 (by simpa [abs_of_nonneg ((abs_nonneg _).trans db)] using db)
  obtain ⟨cm,sm⟩ := centered_trig x c s h hc hs cu su hh
  obtain ⟨ct,st⟩ := linear_trig_error (x+h) d du
  have hmul {a b : ℝ} (ab : |a-b|≤(midError h:ℝ)) :
      |(a-b)*d|≤(midError h:ℝ)*(coordRadius l:ℝ) := by
    rw [abs_mul]; exact mul_le_mul ab db (abs_nonneg _) ((abs_nonneg _).trans ab)
  have cmul := hmul cm
  have smul := hmul sm
  have lc : (cosForm c s h l).lin u = -(sinMid c s h:ℝ)*d := by
    simp [Form.lin,cosForm,d,perturb,Finset.mul_sum,mul_assoc]
  have ls : (sinForm c s h l).lin u = (cosMid c s h:ℝ)*d := by
    simp [Form.lin,sinForm,d,perturb,Finset.mul_sum,mul_assoc]
  constructor
  · change |Real.cos (x+h+d)-((cosMid c s h:ℝ)+(cosForm c s h l).lin u)| ≤ (phaseError h l:ℝ)
    rw [lc]; simp only [phaseError,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_pow]
    have e : Real.cos (x+h+d)-((cosMid c s h:ℝ)+ -(sinMid c s h:ℝ)*d) =
        (Real.cos (x+h+d)-(Real.cos (x+h)-Real.sin (x+h)*d))+
          (Real.cos (x+h)-(cosMid c s h:ℝ))-(Real.sin (x+h)-(sinMid c s h:ℝ))*d := by ring
    rw [e]; apply (abs_sub ..).trans; grw [abs_add_le]
    linarith only [ct,cm,smul,d2]
  · change |Real.sin (x+h+d)-((sinMid c s h:ℝ)+(sinForm c s h l).lin u)| ≤ (phaseError h l:ℝ)
    rw [ls]; simp only [phaseError,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_pow]
    have e : Real.sin (x+h+d)-((sinMid c s h:ℝ)+(cosMid c s h:ℝ)*d) =
        (Real.sin (x+h+d)-(Real.sin (x+h)+Real.cos (x+h)*d))+
          (Real.sin (x+h)-(sinMid c s h:ℝ))+(Real.cos (x+h)-(cosMid c s h:ℝ))*d := by ring
    rw [e]; apply (abs_add_le ..).trans; grw [abs_add_le]
    linarith only [st,sm,cmul,d2]

end QatlibOpenQuestions.MUB6.SeedAtlas.Affine
