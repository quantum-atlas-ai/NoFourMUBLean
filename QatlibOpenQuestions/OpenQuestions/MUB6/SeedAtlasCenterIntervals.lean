module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Residual and Jacobian row bounds for an actual atlas center-side witness
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Center

open Matrix
open scoped Matrix
abbrev I6 := Fin 6

/-- Integer endpoints with the common denominator factored out. -/
structure Range where
  lo : ℤ
  hi : ℤ

/-- Membership in the closed interval. -/
def Range.Contains (a : Range) (x : ℝ) : Prop := a.lo ≤ x ∧ x ≤ a.hi

/-- Multiply both endpoints by a signed coefficient and order them. -/
def Range.scale (y : ℤ) (a : Range) : Range := ⟨min (y*a.lo) (y*a.hi), max (y*a.lo) (y*a.hi)⟩

/-- Interval sum over the six unknown phases. -/
def Range.sum (v : I6 → Range) : Range := ⟨∑ i, (v i).lo, ∑ i, (v i).hi⟩

/-- Subtract an interval from an integer. -/
def Range.subFrom (y : ℤ) (a : Range) : Range := ⟨y-a.hi,y-a.lo⟩

/-- Maximum absolute value of the endpoints. -/
def Range.mag (a : Range) : ℤ := max |a.lo| |a.hi|

private theorem scale_mem {x : ℝ} {a : Range} (hx : a.Contains x) (y : ℤ) :
    (Range.scale y a).Contains (y*x) := by
  obtain ⟨hl,hu⟩ := hx
  simp only [Range.Contains, Range.scale, Int.cast_min, Int.cast_max, Int.cast_mul]
  rcases le_total 0 (y : ℝ) with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hy),
      (mul_le_mul_of_nonneg_left hu hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hy),
      (mul_le_mul_of_nonpos_left hl hy).trans (le_max_left _ _)⟩

private theorem sum_mem {v : I6 → Range} {x : I6 → ℝ} (h : ∀ i, (v i).Contains (x i)) :
    (Range.sum v).Contains (∑ i, x i) := by
  simp only [Range.Contains, Range.sum, Int.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

private theorem sub_mem {x : ℝ} {a : Range} (h : a.Contains x) (y : ℤ) :
    (Range.subFrom y a).Contains (y-x) := by
  simp only [Range.Contains, Range.subFrom, Int.cast_sub]
  exact ⟨sub_le_sub_left h.2 _, sub_le_sub_left h.1 _⟩

private theorem abs_bound {x : ℝ} {a : Range} (h : a.Contains x) : |x| ≤ (a.mag : ℝ) := by
  simp only [Range.mag, Int.cast_max, Int.cast_abs]
  apply abs_le.mpr
  constructor
  · have hm := le_max_left |(a.lo : ℝ)| |(a.hi : ℝ)|
    linarith [h.1, neg_abs_le (a.lo : ℝ)]
  · exact h.2.trans ((le_abs_self _).trans (le_max_right _ _))

/-- One side certificate with shared integer scales for the preconditioner and two enclosures. -/
structure Side where
  y : Matrix I6 I6 ℤ
  f : I6 → Range
  j : Matrix I6 I6 Range
  dy : ℤ
  df : ℤ
  dj : ℤ
  bNum : ℤ
  bDen : ℤ
  qNum : ℤ
  qDen : ℤ
  epsDen : ℤ

/-- Real preconditioner represented by the exact center data. -/
noncomputable def Side.Y (c : Side) : Matrix I6 I6 ℝ := Matrix.of fun i k => (c.y i k : ℝ)/c.dy

/-- Certified upper bound on the center displacement. -/
noncomputable def Side.b (c : Side) : ℝ := (c.bNum : ℝ)/c.bDen

/-- Certified upper bound on the maximum row sum of the error matrix. -/
noncomputable def Side.q (c : Side) : ℝ := (c.qNum : ℝ)/c.qDen

/-- Radius in infinity-norm coordinates. -/
noncomputable def Side.ε (c : Side) : ℝ := 1/(c.epsDen : ℝ)

/-- Interval for a preconditioned residual component at the common product scale. -/
def Side.B (c : Side) (i : I6) : Range := Range.sum fun k => Range.scale (c.y i k) (c.f k)

/-- Interval for one entry of the error matrix at the common product scale. -/
def Side.E (c : Side) (i j : I6) : Range :=
  Range.subFrom (if i=j then c.dy*c.dj else 0)
    (Range.sum fun k => Range.scale (c.y i k) (c.j k j))

/-- Integer-only tests of the radius margin, the displacement and all Jacobian row sums. -/
def Side.check (c : Side) : Bool := decide
  (0<c.dy ∧ 0<c.df ∧ 0<c.dj ∧ 0<c.bDen ∧ 0<c.qDen ∧ 0<c.epsDen ∧
   0≤c.bNum ∧ 0≤c.qNum ∧ c.qNum<c.qDen ∧
   c.bNum*c.qDen*c.epsDen+c.qNum*c.bDen<c.bDen*c.qDen ∧
   (∀ i, (c.B i).mag*c.bDen ≤ c.bNum*(c.dy*c.df)) ∧
   (∀ i, (∑ j, (c.E i j).mag)*c.qDen ≤ c.qNum*(c.dy*c.dj)))

private theorem normalize_bound {x s m n d : ℝ} (hs : 0<s) (hd : 0<d)
    (hm : s*x≤m) (hmd : m*d≤n*s) : x≤n/d := by
  calc x = (s*x)/s := by field_simp
       _ ≤ m/s := (div_le_div_iff_of_pos_right hs).mpr hm
       _ ≤ n/d := (div_le_div_iff₀ hs hd).mpr hmd

/-- From point and tube interval membership derive the physical Newton displacement and
all induced infinity-norm row bounds, together with strict contraction and ball invariance. -/
theorem Side.bounds (c : Side) (hc : c.check = true) (F : I6 → ℝ) (J : Matrix I6 I6 ℝ)
    (hf : ∀ k, (c.f k).Contains (c.df * F k))
    (hj : ∀ k j, (c.j k j).Contains (c.dj * J k j)) :
    0 ≤ c.b ∧ 0 ≤ c.q ∧ c.q < 1 ∧ 0 < c.ε ∧ c.b+c.q*c.ε<c.ε ∧
    (∀ i, |(c.Y *ᵥ F) i| ≤ c.b) ∧
    (∀ i, (∑ j, |((1 : Matrix I6 I6 ℝ) - c.Y*J) i j|) ≤ c.q) := by
  simp only [Side.check, decide_eq_true_eq] at hc
  obtain ⟨dy,df,dj,bd,qd,ep,bn,qn,qone,margin,B,E⟩ := hc
  have dy' : (0:ℝ)<c.dy := by exact_mod_cast dy
  have df' : (0:ℝ)<c.df := by exact_mod_cast df
  have dj' : (0:ℝ)<c.dj := by exact_mod_cast dj
  have bd' : (0:ℝ)<c.bDen := by exact_mod_cast bd
  have qd' : (0:ℝ)<c.qDen := by exact_mod_cast qd
  have ep' : (0:ℝ)<c.epsDen := by exact_mod_cast ep
  refine ⟨div_nonneg (by exact_mod_cast bn) bd'.le, div_nonneg (by exact_mod_cast qn) qd'.le, (div_lt_one qd').2 (by exact_mod_cast qone),
    one_div_pos.mpr ep', ?_, ?_, ?_⟩
  · have hm : (c.bNum:ℝ)*c.qDen*c.epsDen+c.qNum*c.bDen<c.bDen*c.qDen := by exact_mod_cast margin
    dsimp [Side.b, Side.q, Side.ε]
    field_simp
    nlinarith only [hm]
  · intro i
    have h := abs_bound (sum_mem fun k => scale_mem (hf k) (c.y i k))
    have e : (∑ k, (c.y i k : ℝ)*(c.df*F k)) = (c.dy*c.df : ℝ) * (c.Y *ᵥ F) i := by
      simp only [Side.Y, mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      field_simp
    rw [e,abs_mul,abs_of_pos (mul_pos dy' df')] at h
    exact normalize_bound (mul_pos dy' df') bd' h (by exact_mod_cast B i)
  · intro i
    have hb (j : I6) : (c.dy*c.dj : ℝ)*|((1 : Matrix I6 I6 ℝ) - c.Y*J) i j| ≤
        ((c.E i j).mag : ℝ) := by
      have h := abs_bound (sub_mem (sum_mem fun k => scale_mem (hj k j) (c.y i k))
        (if i=j then c.dy*c.dj else 0))
      have epmul : (∑ k, (c.y i k : ℝ)*(c.dj*J k j)) = (c.dy*c.dj : ℝ) * (c.Y*J) i j := by
        simp only [Side.Y, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        field_simp
      rw [epmul] at h
      have ei : ((if i=j then c.dy*c.dj else 0 : ℤ) : ℝ) - (c.dy*c.dj : ℝ)*(c.Y*J) i j =
          (c.dy*c.dj : ℝ)*((1 : Matrix I6 I6 ℝ) - c.Y*J) i j := by
        by_cases he : i=j <;> simp [he, mul_sub]
      rw [ei,abs_mul,abs_of_pos (mul_pos dy' dj')] at h
      exact h
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hb j
    rw [← Finset.mul_sum, ← Int.cast_sum] at h
    exact normalize_bound (mul_pos dy' dj') qd' h (by exact_mod_cast E i)

end QatlibOpenQuestions.MUB6.SeedAtlas.Center
