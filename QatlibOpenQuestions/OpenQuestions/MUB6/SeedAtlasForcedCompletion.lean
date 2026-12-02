module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasComplexBox
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantitative stability of the forced bottom-right completion block
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion

open Matrix Orientation

abbrev I := Fin 3
abbrev Mat := Matrix I I ℂ

/-- Bound one entry of a three-term matrix product using entry bounds on the selected row and column. -/
theorem mul_entry_bound (a b : Mat) (i j : I) (u v : ℝ)
    (hu : ∀ k, ‖a i k‖ ≤ u) (hv : ∀ k, ‖b k j‖ ≤ v) :
    ‖(a*b) i j‖ ≤ 3*(u*v) := by
  rw [Matrix.mul_apply]
  have up := (norm_nonneg _).trans (hu 0)
  calc
    _ ≤ ∑ k, ‖a i k*b k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I, u*v := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hu k) (hv k) (norm_nonneg _) up
    _ = _ := by simp [I]

/-- A source block solution of D·S=W must lie close to its explicit dyadic approximation.
S is B* and W is -CE* in the released completion.  A residual and an approximate right inverse
are enough even when no quantitative inverse bound has yet been imported. -/
theorem solution_near (s w d d₀ y : Mat) (equation : d*s=w) (r : ℝ) (hr : 0≤r)
    (residual : ∀ i j, ‖(w-d₀*s) i j‖ ≤ r)
    (preconditioner : ∀ i j, ‖y i j‖ ≤ 1)
    (defect : ∀ i j, ‖((1:Mat)-s*y) i j‖ ≤ 1/24) :
    ∀ i j, ‖d i j-d₀ i j‖ ≤ 4*r := by
  let x := d-d₀
  let t := w-d₀*s
  let m := (1:Mat)-s*y
  have e : x=t*y+x*m := by
    dsimp [x,t,m]
    rw [← equation,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.sub_mul,Matrix.sub_mul]
    abel
  intro i j
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun l => ‖x i l‖) Finset.univ_nonempty
  have bound : ‖x i k‖ ≤ 3*(r*1)+3*(‖x i k‖*(1/24)) := by
    calc
      _ = ‖(t*y) i k + (x*m) i k‖ := by
        exact congrArg norm (congrFun (congrFun e i) k)
      _ ≤ ‖(t*y) i k‖+‖(x*m) i k‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (mul_entry_bound t y i k r 1 (residual i) (fun l => preconditioner l k))
        (mul_entry_bound x m i k _ _ (fun l => hk l (Finset.mem_univ l)) (fun l => defect l k))
  exact (hk j (Finset.mem_univ j)).trans (by linarith only [bound,hr])

noncomputable def forced (b c e : Mat) : Mat := -(c*eᴴ*(bᴴ)⁻¹)

theorem forced_equation (b c e : Mat) (hb : IsUnit (bᴴ).det) : forced b c e*bᴴ=-(c*eᴴ) := by
  rw [forced,Matrix.neg_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hb,Matrix.mul_one]

/-- Rectangular rational boxes represent complex entries and the same matrix operations as the source. -/
def boxOf (a b eps : ℚ) : CBox := ⟨⟨a,eps⟩,⟨b,eps⟩⟩
def point (a b : ℚ) : ℂ := ⟨a,b⟩

theorem point_mem (a b : ℚ) : (boxOf a b 0).Mem (point a b) := by
  simp [boxOf,point,CBox.Mem,RBall.Mem]

def mag (b : CBox) : ℚ := |b.re.m| + b.re.r + (|b.im.m|+b.im.r)

theorem mag_bound {b : CBox} {z : ℂ} (h : b.Mem z) : ‖z‖ ≤ (mag b:ℝ) := by
  have re : |z.re| ≤ |(b.re.m:ℝ)| + (b.re.r:ℝ) := by
    have t := abs_sub_abs_le_abs_sub z.re (b.re.m:ℝ)
    have hr : |z.re-(b.re.m:ℝ)| ≤ (b.re.r:ℝ) := h.1
    linarith only [t,hr]
  have im : |z.im| ≤ |(b.im.m:ℝ)| + (b.im.r:ℝ) := by
    have t := abs_sub_abs_le_abs_sub z.im (b.im.m:ℝ)
    have hr : |z.im-(b.im.m:ℝ)| ≤ (b.im.r:ℝ) := h.2
    linarith only [t,hr]
  simp only [mag,Rat.cast_add,Rat.cast_abs]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add re im)


abbrev BoxMat := Matrix I I CBox

def zeroBox : CBox := boxOf 0 0 0
def adjBox (a : BoxMat) : BoxMat := fun i j => (a j i).conj
def abox (a b : BoxMat) : BoxMat := fun i j =>
  a i 0 * b 0 j + (a i 1*b 1 j+a i 2*b 2 j)
def identityBox : BoxMat := fun i j => if i=j then boxOf 1 0 0 else zeroBox

def InBox (a : BoxMat) (x : Mat) : Prop := ∀ i j, (a i j).Mem (x i j)

theorem adj_mem {a : BoxMat} {x : Mat} (h : InBox a x) : InBox (adjBox a) xᴴ :=
  fun i j => CBox.conj_mem (h j i)

theorem product_mem {a b : BoxMat} {x y : Mat} (ha : InBox a x) (hb : InBox b y) :
    InBox (abox a b) (x*y) := by
  intro i j
  have aux := CBox.add_mem (CBox.mul_mem (ha i 0) (hb 0 j))
    (CBox.add_mem (CBox.mul_mem (ha i 1) (hb 1 j)) (CBox.mul_mem (ha i 2) (hb 2 j)))
  simpa [abox,Matrix.mul_apply,Fin.sum_univ_succ] using aux

theorem identity_mem : InBox identityBox 1 := by
  intro i j
  by_cases e : i=j <;> simp [identityBox,zeroBox,boxOf,CBox.Mem,RBall.Mem,Matrix.one_apply,e]

theorem zero_mem : zeroBox.Mem 0 := by simp [zeroBox,boxOf,CBox.Mem,RBall.Mem]

abbrev containsRect (a b : CBox) : Prop :=
  |a.re.m-b.re.m| + a.re.r ≤ b.re.r ∧ |a.im.m-b.im.m| + a.im.r ≤ b.im.r


theorem rect_mem {a b : CBox} {z : ℂ} (h : a.Mem z) (t : containsRect a b) : b.Mem z := by
  have go {x : ℝ} {p q : RBall} (h1 : p.Mem x) (h2 : |p.m-q.m|+p.r ≤ q.r) : q.Mem x := by
    have hx := (Rat.cast_le (K:=ℝ)).mpr h2
    push_cast at hx
    have tr := abs_sub_le x (p.m:ℝ) (q.m:ℝ)
    change |x-(p.m:ℝ)| ≤ (p.r:ℝ) at h1
    change |x-(q.m:ℝ)| ≤ (q.r:ℝ)
    linarith only [hx,h1,tr]
  exact ⟨go h.1 t.1,go h.2 t.2⟩

theorem boxed_near (e b c : Mat) (eqE eqB eqC dq yq : BoxMat) (d₀ y : Mat)
    (he : InBox eqE e) (hb : InBox eqB b) (hc : InBox eqC c) (hd : InBox dq d₀) (hy : InBox yq y)
    (invertible : IsUnit (bᴴ).det)
    (numR : ∀ i j, mag (zeroBox - abox eqC (adjBox eqE) i j - abox dq (adjBox eqB) i j) ≤ 1/2^20)
    (numY : ∀ i j, mag (yq i j) ≤ 1)
    (numE : ∀ i j, mag (identityBox i j - abox (adjBox eqB) yq i j) ≤ 1/24) :
    ∀ i j, ‖forced b c e i j - d₀ i j‖ ≤ 4*((1:ℝ)/2^20) := by
  apply solution_near bᴴ (-(c*eᴴ)) (forced b c e) d₀ y (forced_equation b c e invertible)
    (1/2^20) (by norm_num)
  · intro i j
    have hh := CBox.sub_mem (CBox.sub_mem zero_mem (product_mem hc (adj_mem he) i j))
      (product_mem hd (adj_mem hb) i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (numR i j))
    simpa using val
  · intro i j
    exact (mag_bound (hy i j)).trans (by exact_mod_cast numY i j)
  · intro i j
    have hh := CBox.sub_mem (identity_mem i j) (product_mem (adj_mem hb) hy i j)
    have val := (mag_bound hh).trans ((Rat.cast_le (K:=ℝ)).mpr (numE i j))
    simpa only [Matrix.sub_apply,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using val

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion
