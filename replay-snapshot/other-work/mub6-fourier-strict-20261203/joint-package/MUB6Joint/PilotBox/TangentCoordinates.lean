import MUB6Joint.PilotBox.TangentIntervals
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceChartCoordinates
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentCoordinates
open QatlibOpenQuestions.MUB6.SeedAtlas
open NormalBasis (Phase seedCell coordinate normalCombination normalCoordinates
  reconstruct horizontalLinear horizontal_idempotent normalCombination_fixed)
open SourceChartCoordinates (SeedMatrix TangentNormal tangentColumn seedRead tangent_seed)
open TangentArithmetic (Grid corners reading)

/-- Treat a checked integer tangent as the corresponding real horizontal phase directions. -/
noncomputable def ofScaled (x : Grid 4) (d : ℤ) (k : Fin 4) : Phase :=
  fun i j => (x i j k : ℝ) / (d : ℝ)

theorem scaled_horizontal (x : Grid 4) (d : ℤ)
    (rows : ∀ i k, (∑ j : Fin 6, x i j k) = 0)
    (cols : ∀ j k, (∑ i : Fin 6, x i j k) = 0) (k : Fin 4) :
    NormalBasis.horizontal (ofScaled x d k) = ofScaled x d k := by
  have r (i : Fin 6) : (∑ j : Fin 6, ofScaled x d k i j) = 0 := by
    simp only [ofScaled, ← Finset.sum_div, ← Int.cast_sum, rows, Int.cast_zero, zero_div]
  have c (j : Fin 6) : (∑ i : Fin 6, ofScaled x d k i j) = 0 := by
    simp only [ofScaled, ← Finset.sum_div, ← Int.cast_sum, cols, Int.cast_zero, zero_div]
  ext i j
  simp only [NormalBasis.horizontal, r, c, Finset.sum_const_zero, zero_div, sub_zero, add_zero]

private theorem corner_cells : ∀ a : Fin 4,
    corners a = ((seedCell a).1.succ, (seedCell a).2.succ) := by decide +kernel

theorem scaled_reads (x : Grid 4) (d : ℤ) (hd : d ≠ 0) (m : Matrix (Fin 4) (Fin 4) ℚ)
    (given : ∀ a k, (reading x (corners a).1 (corners a).2 k : ℚ) = (d : ℚ) * m a k)
    (a k : Fin 4) : seedRead a (ofScaled x d k) = (m a k : ℝ) := by
  have hnz : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have equality := congrArg (fun z : ℚ => (z : ℝ)) (given a k)
  simp only [Rat.cast_intCast, Rat.cast_mul] at equality
  rw [corner_cells] at equality
  change (x (seedCell a).1.succ (seedCell a).2.succ k : ℝ) / (d : ℝ) -
    (x (seedCell a).1.succ 0 k : ℝ) / (d : ℝ) -
    (x 0 (seedCell a).2.succ k : ℝ) / (d : ℝ) + (x 0 0 k : ℝ) / (d : ℝ) = _
  rw [← sub_div, ← sub_div, ← add_div]
  apply (div_eq_iff hnz).mpr
  simpa only [reading, Int.cast_sub, Int.cast_add, mul_comm] using equality

/-- A horizontal phase tangent with the original seed readings has the chart's normal coordinates. -/
theorem realize (m : SeedMatrix) (u : Fin 4 → Phase)
    (horizontal : ∀ j, NormalBasis.horizontal (u j) = u j)
    (readings : ∀ i j, seedRead i (u j) = m i j) :
    ∃ a : TangentNormal, ∀ j, tangentColumn m a j = u j := by
  let base := tangentColumn m (0 : TangentNormal)
  let v := fun j => u j - base j
  let a : TangentNormal := fun i j => normalCoordinates (v j) i
  have fixed (j : Fin 4) : horizontalLinear (base j) = base j := by
    have hc (i : Fin 4) : horizontalLinear (coordinate (seedCell i)) = coordinate (seedCell i) :=
      horizontal_idempotent _
    have hn (b : Fin 21 → ℝ) : horizontalLinear (normalCombination b) = normalCombination b :=
      normalCombination_fixed b
    simp only [base, tangentColumn, map_add, map_sum, map_smul, hc, hn]
  have scale (j : Fin 4) : NormalBasis.horizontal (v j) = v j := by
    change horizontalLinear (u j - base j) = _
    rw [map_sub, fixed]
    exact congrArg (fun q => q - base j) (horizontal j)
  have zero (j i : Fin 4) : seedRead i (v j) = 0 := by
    simp only [v, map_sub, readings, base, tangent_seed, sub_self]
  refine ⟨a, fun j => ?_⟩
  have from_basis : normalCombination (fun i => a i j) = v j := reconstruct (scale j) (zero j)
  have split : tangentColumn m a j = base j + normalCombination (fun i => a i j) := by
    simp [base, tangentColumn, normalCombination]
  rw [split, from_basis]
  dsimp [v]
  abel

run_cmd do
  for nm in [``scaled_horizontal, ``scaled_reads, ``realize] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentCoordinates
