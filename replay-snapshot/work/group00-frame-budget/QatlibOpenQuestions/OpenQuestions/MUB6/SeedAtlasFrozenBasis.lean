module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasisData
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source gauge extraction and the 21 independent frozen normal columns
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

open Matrix

private abbrev product : Matrix I I ℤ := preconditioner * numerator

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem dominant : ∀ i : I, ∑ j ∈ Finset.univ.erase i, |product i j| < |product i i| :=
  by decide +kernel

noncomputable def frozen : Matrix I I ℝ :=
  ((denominator : ℝ)⁻¹) • (Int.castRingHom ℝ).mapMatrix numerator

theorem frozen_det_ne_zero : frozen.det ≠ 0 := by
  let φ := (Int.castRingHom ℝ).mapMatrix (m := I)
  have hp : (φ product).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    change (∑ j ∈ Finset.univ.erase i, ‖(product i j : ℝ)‖) < ‖(product i i : ℝ)‖
    simp only [Real.norm_eq_abs]
    exact_mod_cast dominant i
  have hn : (φ numerator).det ≠ 0 := by
    intro z
    apply hp
    change (φ (preconditioner * numerator)).det = 0
    rw [map_mul, Matrix.det_mul, z, mul_zero]
  rw [frozen, Matrix.det_smul]
  apply mul_ne_zero _ hn
  exact pow_ne_zero _ (inv_ne_zero (by norm_num [denominator]))

abbrev Interior := Matrix (Fin 5) (Fin 5) ℝ
abbrev Phase := Matrix (Fin 6) (Fin 6) ℝ

noncomputable def horizontal (q : Phase) : Phase := fun i j =>
  q i j - (∑ k, q i k)/6 - (∑ k, q k j)/6 + (∑ k, ∑ l, q k l)/36

noncomputable def dephase (q : Phase) : Interior := fun i j =>
  q i.succ j.succ - q i.succ 0 - q 0 j.succ + q 0 0

noncomputable def pad (q : Interior) : Phase :=
  fun i => Fin.cases (fun _ => 0) (fun k => Fin.cases 0 (q k)) i

@[simp] theorem dephase_horizontal (q : Phase) : dephase (horizontal q) = dephase q := by
  ext i j
  simp only [dephase, horizontal]
  ring

@[simp] theorem dephase_pad (q : Interior) : dephase (pad q) = q := by
  ext i j
  simp [dephase, pad]

noncomputable def coordinate (p : C) : Phase :=
  horizontal (pad fun i j => if (i,j) = p then 1 else 0)

private theorem coordinate_read (p q : C) :
    dephase (coordinate p) q.1 q.2 = if q = p then 1 else 0 := by
  rw [coordinate,dephase_horizontal]
  exact congrFun (congrFun (dephase_pad _) q.1) q.2

/-- The 21 columns of the release's `X = horizontal_basis(FREE) * T`. -/
noncomputable def normalColumn (k : I) : Phase := fun i j =>
  ∑ a, coordinate (freeCell a) i j * frozen a k

private theorem read_col (q : C) (k : I) : dephase (normalColumn k) q.1 q.2 =
    ∑ a, dephase (coordinate (freeCell a)) q.1 q.2 * frozen a k := by
  simp only [dephase, normalColumn, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem free_inj : Function.Injective freeCell := by decide +kernel
private theorem seed_inj : Function.Injective seedCell := by decide +kernel
private theorem separate : ∀ i k, seedCell i ≠ freeCell k := by decide +kernel
theorem coordinates_exhaust (p : C) : (∃ j, seedCell j = p) ∨ (∃ j, freeCell j = p) := by
  have h : ∀ q : C, (∃ j, seedCell j = q) ∨ (∃ j, freeCell j = q) := by decide +kernel
  exact h p

/-- The four columns of V give the identity on the four dephased seed phases. -/
theorem seed_columns (i j : Fin 4) :
    dephase (coordinate (seedCell j)) (seedCell i).1 (seedCell i).2 = if i=j then 1 else 0 := by
  simp only [coordinate_read, seed_inj.eq_iff]

theorem normal_seed_zero (i : Fin 4) (k : I) :
    dephase (normalColumn k) (seedCell i).1 (seedCell i).2 = 0 := by
  simp [read_col, coordinate_read, separate]

theorem normal_free (i k : I) :
    dephase (normalColumn k) (freeCell i).1 (freeCell i).2 = frozen i k := by
  simp [read_col, coordinate_read, free_inj.eq_iff]

/-- Evaluating the 21 real columns at the 21 free dephased coordinates has nonzero determinant. -/
theorem normal_free_det_ne_zero :
    (Matrix.of (fun i k : I => dephase (normalColumn k) (freeCell i).1 (freeCell i).2)).det ≠ 0 := by
  have e : Matrix.of (fun i k : I => dephase (normalColumn k) (freeCell i).1 (freeCell i).2) = frozen := by
    ext i k
    exact normal_free i k
  rw [e]
  exact frozen_det_ne_zero

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
