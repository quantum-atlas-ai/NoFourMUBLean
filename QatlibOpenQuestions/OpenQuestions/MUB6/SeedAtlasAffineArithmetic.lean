module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine enclosures with four shared parameters
oq_supports: mub6
-/

@[expose] public section
set_option warningAsError true
set_option autoImplicit false

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Affine

abbrev I := Fin 4
structure Form where
  c : ℚ
  l : I → ℚ
  e : ℚ

def Form.const (z : ℤ) : Form := ⟨z,0,0⟩
def Form.l1 (a : Form) : ℚ := ∑ i, |a.l i|
noncomputable def Form.lin (a : Form) (u : I → ℝ) : ℝ := ∑ i, (a.l i:ℝ)*u i
def Form.Mem (a : Form) (u : I → ℝ) (x : ℝ) : Prop := |x - ((a.c:ℝ)+a.lin u)| ≤ (a.e:ℝ)
instance : Add Form := ⟨fun a b => ⟨a.c+b.c,a.l+b.l,a.e+b.e⟩⟩
instance : Neg Form := ⟨fun a => ⟨-a.c,-a.l,a.e⟩⟩
instance : Sub Form := ⟨fun a b => a+(-b)⟩
instance : Mul Form := ⟨fun a b => ⟨a.c*b.c,fun i => a.c*b.l i+b.c*a.l i,
  |a.c| * b.e + |b.c| * a.e + (a.l1+a.e)*(b.l1+b.e)⟩⟩

theorem Form.const_mem (z : ℤ) (u : I → ℝ) : (Form.const z).Mem u z := by
  simp [Form.Mem,Form.const,Form.lin]

theorem Form.linear_bound (a : Form) (u : I → ℝ) (hu : ∀ j, |u j| ≤ 1) : |a.lin u|≤(a.l1:ℝ) := by
  unfold Form.lin Form.l1
  simp only [Rat.cast_sum, Rat.cast_abs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)).trans_eq (mul_one _)

theorem Form.add_mem {a b : Form} {u : I → ℝ} {x y : ℝ} (hx : a.Mem u x) (hy : b.Mem u y) :
    (a+b).Mem u (x+y) := by
  have ea : (a+b).lin u = a.lin u + b.lin u := by
    change (∑ i, ((a.l i+b.l i:ℚ):ℝ)*u i) = _
    simp [Form.lin,add_mul,Finset.sum_add_distrib]
  change |x+y-(((a.c+b.c:ℚ):ℝ)+(a+b).lin u)|≤((a.e+b.e:ℚ):ℝ)
  rw [ea]; push_cast
  have eq : x+y-((a.c:ℝ)+b.c+(a.lin u+b.lin u)) =
      (x-((a.c:ℝ)+a.lin u))+(y-((b.c:ℝ)+b.lin u)) := by ring
  rw [eq]; exact (abs_add_le ..).trans (add_le_add hx hy)

theorem Form.neg_mem {a : Form} {u : I → ℝ} {x : ℝ} (hx : a.Mem u x) : (-a).Mem u (-x) := by
  have eq : (-a).lin u = -a.lin u := by
    change (∑ i, ((-a.l i:ℚ):ℝ)*u i) = _
    simp [Form.lin,Finset.sum_neg_distrib]
  change |-x-(((-a.c:ℚ):ℝ)+(-a).lin u)|≤(a.e:ℝ)
  rw [eq]; push_cast
  rw [show -x-(-(a.c:ℝ)+ -a.lin u) = -(x-((a.c:ℝ)+a.lin u)) by ring,abs_neg]
  exact hx

theorem Form.sub_mem {a b : Form} {u : I → ℝ} {x y : ℝ} (hx : a.Mem u x) (hy : b.Mem u y) :
    (a-b).Mem u (x-y) := by
  change (a + -b).Mem u (x-y)
  rw [sub_eq_add_neg]; exact Form.add_mem hx (Form.neg_mem hy)

theorem Form.mul_mem {a b : Form} {u : I → ℝ} (hu : ∀ j, |u j|≤1) {x y : ℝ}
    (hx : a.Mem u x) (hy : b.Mem u y) : (a*b).Mem u (x*y) := by
  let A := a.lin u
  let B := b.lin u
  let da := x-((a.c:ℝ)+A)
  let db := y-((b.c:ℝ)+B)
  have ha : |da| ≤ (a.e:ℝ) := hx
  have hb : |db| ≤ (b.e:ℝ) := hy
  have hA : |A+da| ≤ (a.l1:ℝ)+a.e := (abs_add_le ..).trans (add_le_add (a.linear_bound u hu) ha)
  have hB : |B+db| ≤ (b.l1:ℝ)+b.e := (abs_add_le ..).trans (add_le_add (b.linear_bound u hu) hb)
  have elo : (a*b).lin u = (a.c:ℝ)*B+(b.c:ℝ)*A := by
    change (∑ i, ((a.c*b.l i+b.c*a.l i:ℚ):ℝ)*u i) = _
    simp [A,B,Form.lin,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  change |x*y-(((a.c*b.c:ℚ):ℝ)+(a*b).lin u)| ≤
    ((|a.c| * b.e + |b.c| * a.e + (a.l1+a.e)*(b.l1+b.e):ℚ):ℝ)
  rw [elo]; push_cast
  have eq : x*y-((a.c:ℝ)*b.c+((a.c:ℝ)*B+(b.c:ℝ)*A)) =
      (a.c:ℝ)*db+(b.c:ℝ)*da+(A+da)*(B+db) := by dsimp [da,db]; ring
  rw [eq]
  calc |(a.c:ℝ)*db+(b.c:ℝ)*da+(A+da)*(B+db)| ≤
      |(a.c:ℝ)*db+(b.c:ℝ)*da|+|(A+da)*(B+db)| := abs_add_le ..
    _ ≤ |(a.c:ℝ)*db|+|(b.c:ℝ)*da|+|(A+da)*(B+db)| := add_le_add (abs_add_le ..) le_rfl
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ha (abs_nonneg _)))
        (mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA))

/-- A strict lower bound on the complete parameter cube. -/
theorem Form.strict_lower {a : Form} {u : I → ℝ} (hu : ∀ j, |u j|≤1) {x : ℝ}
    (h : a.Mem u x) {b : ℚ} (hc : b < a.c-a.l1-a.e) : (b:ℝ)<x := by
  have q := (Rat.cast_lt (K:=ℝ)).mpr hc
  push_cast at q
  have hx := (abs_le.mp h).1
  have hl := (abs_le.mp (a.linear_bound u hu)).1
  linarith

end QatlibOpenQuestions.MUB6.SeedAtlas.Affine
