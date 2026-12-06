import MUB6Joint.SharpRawDirections
import MUB6Joint.ScalarNormalPhaseJets

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine
open PredictorJets (normalJet normalJet_first_at_zero normalJet_second_at_zero)

def part (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re
def linearWeight (imag : Bool) (z : ℂ) : ℝ := if imag then -z.im else -z.re
def quadraticWeight (imag : Bool) (z : ℂ) : ℝ := if imag then -z.re else z.im

theorem part_sum {α : Type*} [Fintype α] (imag : Bool) (x : α → ℂ) :
    part imag (∑ k, x k) = ∑ k, part imag (x k) := by
  cases imag <;> simp [part]

theorem first_part (imag : Bool) (z : ℂ) (a b d : ℝ) :
    part imag (normalJet z a b d 1 0) = linearWeight imag z * a * d := by
  rw [normalJet_first_at_zero]
  cases imag <;> simp [part,linearWeight,Complex.mul_re,Complex.mul_im]

theorem second_part (imag : Bool) (z : ℂ) (a b d : ℝ) :
    part imag (normalJet z a b d 2 0) =
      linearWeight imag z * b * d + quadraticWeight imag z * a^2 * d := by
  rw [normalJet_second_at_zero]
  cases imag <;> simp [part,linearWeight,quadraticWeight,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

/-- A scalar coefficient contracts two independent factors through their complete index sets. -/
theorem factor_two {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (s p : α → ℝ) (x v : β → ℝ) :
    (∑ i, ∑ l, (c*s i*x l)*(p i*v l)) = c*(∑ i, s i*p i)*(∑ l, x l*v l) := by
  calc
    _ = ∑ i, ∑ l, (c*(s i*p i))*(x l*v l) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The first term keeps the full ordered curvature matrix. The second term gives
    the square of the first derivative because the two parameter factors coincide. -/
theorem factor_three {α β : Type*} [Fintype α] [Fintype β]
    (c e : ℝ) (s p : α → ℝ) (h : α → α → ℝ) (x v : β → ℝ) :
    (∑ i, ∑ j, ∑ l, (c*h i j*x l+e*s i*s j*x l)*(p i*p j*v l)) =
      c*(∑ i, ∑ j, h i j*p i*p j)*(∑ l, x l*v l) +
      e*(∑ i, s i*p i)^2*(∑ l, x l*v l) := by
  calc
    _ = ∑ i, ∑ j, ∑ l,
        (c*(h i j*p i*p j)*(x l*v l) + e*(s i*p i)*(s j*p j)*(x l*v l)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring

run_cmd do
  for n in [``part_sum,``first_part,``second_part,``factor_two,``factor_three] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine
