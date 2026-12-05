module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex interval arithmetic for the original three-by-three side signature
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Orientation

/-- Rational center and absolute error for one real coordinate. -/
structure RBall where
  m : ℚ
  r : ℚ

def RBall.Mem (b : RBall) (x : ℝ) := |x-(b.m:ℝ)| ≤ (b.r:ℝ)
theorem RBall.within {b : RBall} {x : ℝ} {l u : ℚ} (hx : b.Mem x)
    (h : l < b.m-b.r ∧ b.m+b.r < u) : (l:ℝ) < x ∧ x < (u:ℝ) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have ql := (Rat.cast_lt (K:=ℝ)).mpr h.1
  have qu := (Rat.cast_lt (K:=ℝ)).mpr h.2
  push_cast at ql qu
  exact ⟨by linarith,by linarith⟩

instance : Add RBall := ⟨fun a b => ⟨a.m+b.m,a.r+b.r⟩⟩
instance : Sub RBall := ⟨fun a b => ⟨a.m-b.m,a.r+b.r⟩⟩
instance : Neg RBall := ⟨fun a => ⟨-a.m,a.r⟩⟩
instance : Mul RBall := ⟨fun a b => ⟨a.m*b.m,|a.m| * b.r + |b.m| * a.r + a.r*b.r⟩⟩

private theorem real_add_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a+b).Mem (x+y) := by
  change |x+y-((a.m+b.m:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  push_cast
  rw [show x+y-((a.m:ℝ)+b.m) = (x-a.m)+(y-b.m) by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

private theorem real_sub_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a-b).Mem (x-y) := by
  change |x-y-((a.m-b.m:ℚ):ℝ)| ≤ ((a.r+b.r:ℚ):ℝ)
  push_cast
  rw [show x-y-((a.m:ℝ)-b.m) = (x-a.m)-(y-b.m) by ring]
  exact (abs_sub ..).trans (add_le_add hx hy)

private theorem real_neg_mem {a : RBall} {x : ℝ} (h : a.Mem x) : (-a).Mem (-x) := by
  change |-x-((-a.m:ℚ):ℝ)| ≤ (a.r:ℝ)
  change |x-(a.m:ℝ)|≤(a.r:ℝ) at h
  simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm] using h

private theorem real_mul_mem {a b : RBall} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a*b).Mem (x*y) := by
  change |x*y-((a.m*b.m:ℚ):ℝ)| ≤ ((|a.m| * b.r + |b.m| * a.r + a.r*b.r:ℚ):ℝ)
  push_cast
  have hr : 0 ≤ (a.r:ℝ) := (abs_nonneg _).trans hx
  let u := x-(a.m:ℝ)
  let v := y-(b.m:ℝ)
  have e : x*y-(a.m:ℝ)*b.m = (a.m:ℝ)*v+(b.m:ℝ)*u+u*v := by dsimp [u,v]; ring
  rw [e]
  calc |(a.m:ℝ)*v+(b.m:ℝ)*u+u*v| ≤ |(a.m:ℝ)*v+(b.m:ℝ)*u|+|u*v| := abs_add_le ..
       _ ≤ |(a.m:ℝ)*v| + |(b.m:ℝ)*u| + |u*v| := by grw [abs_add_le]
       _ ≤ _ := by
         simp only [abs_mul]
         exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
           (mul_le_mul_of_nonneg_left hx (abs_nonneg _))) (mul_le_mul hx hy (abs_nonneg _) hr)

structure CBox where
  re : RBall
  im : RBall

def CBox.Mem (b : CBox) (z : ℂ) := b.re.Mem z.re ∧ b.im.Mem z.im
instance : Add CBox := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Sub CBox := ⟨fun a b => ⟨a.re-b.re,a.im-b.im⟩⟩
instance : Mul CBox := ⟨fun a b => ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
def CBox.conj (z : CBox) : CBox := ⟨z.re,-z.im⟩

theorem CBox.add_mem {a b : CBox} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a+b).Mem (x+y) := ⟨real_add_mem hx.1 hy.1,real_add_mem hx.2 hy.2⟩

theorem CBox.sub_mem {a b : CBox} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a-b).Mem (x-y) := ⟨real_sub_mem hx.1 hy.1,real_sub_mem hx.2 hy.2⟩

theorem CBox.mul_mem {a b : CBox} {x y : ℂ} (hx : a.Mem x) (hy : b.Mem y) :
    (a*b).Mem (x*y) := by
  constructor
  · rw [Complex.mul_re]
    exact real_sub_mem (real_mul_mem hx.1 hy.1) (real_mul_mem hx.2 hy.2)
  · rw [Complex.mul_im]
    exact real_add_mem (real_mul_mem hx.1 hy.2) (real_mul_mem hx.2 hy.1)

theorem CBox.conj_mem {a : CBox} {x : ℂ} (h : a.Mem x) :
    a.conj.Mem (star x) := ⟨h.1,real_neg_mem h.2⟩

def positiveTerms {R : Type*} [Add R] [Mul R] (v : Fin 6 → R) : R :=
  v 0*v 4+v 1*v 5+v 2*v 3

def negativeTerms {R : Type*} [Add R] [Mul R] (v : Fin 6 → R) : R :=
  v 0*v 5+v 1*v 3+v 2*v 4

def fullProduct {R : Type*} [Mul R] (v : Fin 6 → R) : R := v 0*v 1*v 2*v 3*v 4*v 5

def indicator {R : Type*} [Add R] [Sub R] [Mul R] (conj : R → R) (v : Fin 6 → R) : R :=
  let p := positiveTerms v
  let n := negativeTerms v
  (p+n)*(p-n)*(p-n)*conj (fullProduct v)

theorem indicator_mem (v : Fin 6 → CBox) (z : Fin 6 → ℂ) (h : ∀ j, (v j).Mem (z j)) :
    (indicator CBox.conj v).Mem (indicator star z) := by
  dsimp only [indicator,positiveTerms,negativeTerms,fullProduct]
  repeat' first | apply CBox.mul_mem | apply CBox.add_mem | apply CBox.sub_mem | apply CBox.conj_mem | apply h

def sideMatrix (v : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1,1; v 0,v 1,v 2; v 3,v 4,v 5]

theorem det_formula (v : Fin 6 → ℂ) :
    (sideMatrix v).det = positiveTerms v-negativeTerms v := by
  simp [Matrix.det_fin_three,sideMatrix,positiveTerms,negativeTerms]; ring

theorem permanent_formula (v : Fin 6 → ℂ) :
    (sideMatrix v).permanent = positiveTerms v+negativeTerms v := by
  let a := Equiv.swap (0:Fin 3) 1
  let b := Equiv.swap (0:Fin 3) 2
  let c := Equiv.swap (1:Fin 3) 2
  have enum : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {Equiv.refl _,a,b,c,a.trans c,c.trans a} := by decide +kernel
  rw [Matrix.permanent,enum]
  simp (config := {decide:=true}) [Fin.prod_univ_three,sideMatrix,positiveTerms,negativeTerms,
    a,b,c,Equiv.swap_apply_def]
  ring

theorem product_formula (v : Fin 6 → ℂ) : (∏ i, ∏ j, sideMatrix v i j) = fullProduct v := by
  simp [Fin.prod_univ_three,sideMatrix,fullProduct]; ring

/-- The exact quotient used by the published orientation test. -/
noncomputable def signature (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  M.permanent*M.det^2/(∏ i, ∏ j, M i j)

theorem signature_im (v : Fin 6 → ℂ) :
    (signature (sideMatrix v)).im = (indicator star v).im / Complex.normSq (fullProduct v) := by
  rw [signature,permanent_formula,det_formula,product_formula]
  simp [indicator,Complex.div_im,Complex.mul_im,Complex.mul_re,sq]
  ring

end QatlibOpenQuestions.MUB6.SeedAtlas.Orientation
