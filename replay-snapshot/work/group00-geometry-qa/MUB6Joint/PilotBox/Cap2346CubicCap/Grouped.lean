import MUB6Joint.PilotBox.CapBoxCubic
import MUB6Joint.PilotBox.TensorColumns
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346CubicCap
open scoped BigOperators
open TensorColumns CapBoxCubic

/-- The monomial index of each ordered column of the physical cubic tensor. -/
def classOf : Fin 64 → Fin 20 :=
  ![0, 1, 2, 3, 1, 4, 5, 6, 2, 5, 7, 8, 3, 6, 8, 9, 1, 4, 5, 6, 4, 10, 11, 12, 5, 11, 13, 14, 6, 12, 14, 15,
    2, 5, 7, 8, 5, 11, 13, 14, 7, 13, 16, 17, 8, 14, 17, 18, 3, 6, 8, 9, 6, 12, 14, 15, 8, 14, 17, 18, 9, 15, 18, 19]

/-- The ordered tensor columns with the same commutative monomial. -/
def columns : Fin 20 → Finset (Fin 64) :=
  ![{0},
    {1, 4, 16},
    {2, 8, 32},
    {3, 12, 48},
    {5, 17, 20},
    {6, 9, 18, 24, 33, 36},
    {7, 13, 19, 28, 49, 52},
    {10, 34, 40},
    {11, 14, 35, 44, 50, 56},
    {15, 51, 60},
    {21},
    {22, 25, 37},
    {23, 29, 53},
    {26, 38, 41},
    {27, 30, 39, 45, 54, 57},
    {31, 55, 61},
    {42},
    {43, 46, 58},
    {47, 59, 62},
    {63}]

/-- The displayed column groups form the fibers of the monomial index. -/
theorem columns_eq (k : Fin 20) :
    columns k = Finset.univ.filter (fun j => classOf j = k) := by
  fin_cases k <;> decide +kernel

/-- A column and its canonical monomial use the same indices up to permutation. -/
private theorem monomial_permutation : ∀ a b c : Fin 4,
    let m := monomial (classOf (cubeIndex 4 (a, b, c)))
    (m.1 = a ∧ m.2.1 = b ∧ m.2.2 = c) ∨
    (m.1 = a ∧ m.2.1 = c ∧ m.2.2 = b) ∨
    (m.1 = b ∧ m.2.1 = a ∧ m.2.2 = c) ∨
    (m.1 = b ∧ m.2.1 = c ∧ m.2.2 = a) ∨
    (m.1 = c ∧ m.2.1 = a ∧ m.2.2 = b) ∨
    (m.1 = c ∧ m.2.1 = b ∧ m.2.2 = a) := by
  decide +kernel

/-- The value of a column on repeated input is its grouped monomial. -/
theorem cube_group (x : EuclideanSpace ℝ (Fin 4)) (j : Fin 64) :
    cube x j = x (monomial (classOf j)).1 *
      x (monomial (classOf j)).2.1 * x (monomial (classOf j)).2.2 := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (cubeIndex 4).surjective j
  rw [cube_apply]
  rcases monomial_permutation a b c with h | h | h | h | h | h
  all_goals
    rw [h.1, h.2.1, h.2.2]
    ring

/-- Grouping the ordered columns of the actual tensor preserves its action on one vector. -/
theorem grouped_action (A : Matrix (Fin 4) (Fin 64) ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    A.toEuclideanLin (cube x) i = eval (fun r k => ∑ j ∈ columns k, A r j) x i := by
  change (∑ j, A i j * cube x j) = _
  rw [eval, ← Finset.sum_fiberwise Finset.univ classOf (fun j => A i j * cube x j)]
  apply Finset.sum_congr rfl
  intro k _
  rw [columns_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cube_group, (Finset.mem_filter.mp hj).2]

#print axioms grouped_action
run_cmd do
  for decl in [``columns_eq, ``cube_group, ``grouped_action] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346CubicCap
