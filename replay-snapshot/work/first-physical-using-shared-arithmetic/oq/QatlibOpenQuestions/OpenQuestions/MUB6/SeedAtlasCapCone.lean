module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring

/-!
# Exact boundary cap tests on coordinate faces
oq_supports: mub6

Use the Euclidean norm for the atlas. The input of the linear maps is a
coordinate vector, whose ambient function-space norm need not be Euclidean.
-/

public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas

/-- A cap of nonnegative height is a convex cone in homogeneous coordinates. -/
theorem convex_cap_inequality {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin 4 → ℝ) →ₗ[ℝ] E) (L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Convex ℝ {x | h * ‖T x‖ ≤ L x} := by
  intro x hx y hy a b ha hb hab
  change h * ‖T x‖ ≤ L x at hx
  change h * ‖T y‖ ≤ L y at hy
  change h * ‖T (a • x + b • y)‖ ≤ L (a • x + b • y)
  have hn := (convexOn_univ_norm (E := E)).2 (Set.mem_univ (T x))
    (Set.mem_univ (T y)) ha hb hab
  simp only [smul_eq_mul] at hn
  simp only [map_add, LinearMap.map_smul, smul_eq_mul]
  calc
    _ ≤ h * (a * ‖T x‖ + b * ‖T y‖) := mul_le_mul_of_nonneg_left hn hh
    _ = a * (h * ‖T x‖) + b * (h * ‖T y‖) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- The whole coordinate box satisfies a cap if all its vertices satisfy that cap.
The fixed coordinate on a face is represented by equal lower and upper bounds. -/
theorem cap_on_box_of_vertices {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin 4 → ℝ) →ₗ[ℝ] E) (L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) {h : ℝ} (hh : 0 ≤ h)
    (lo hi : Fin 4 → ℝ)
    (vertices : ∀ z : Fin 4 → ℝ, (∀ i, z i = lo i ∨ z i = hi i) → h * ‖T z‖ ≤ L z)
    (x : Fin 4 → ℝ) (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) : h * ‖T x‖ ≤ L x := by
  let ends : Fin 4 → Set ℝ := fun i => {lo i, hi i}
  have corners : Set.univ.pi ends ⊆ {z | h * ‖T z‖ ≤ L z} := by
    intro z hz
    apply vertices
    intro i
    exact hz i (Set.mem_univ i)
  apply convexHull_min corners (convex_cap_inequality T L hh)
  apply mem_convexHull_pi
  intro i _
  change x i ∈ convexHull ℝ {lo i, hi i}
  rw [convexHull_pair, segment_eq_Icc ((hx i).1.trans (hx i).2)]
  exact hx i

end QatlibOpenQuestions.MUB6.SeedAtlas
