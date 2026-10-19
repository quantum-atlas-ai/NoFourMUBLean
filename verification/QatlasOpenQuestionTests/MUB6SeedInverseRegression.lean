import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SeedColumnFrameInverse

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix
open QuantumAlgorithm.OpenQuestions.MUB6
namespace QuantumAlgorithm.Tests.MUB6SeedInverseRegression
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

example : ∀ (p : Fin 4 → ℂ),
  (∀ i, Complex.normSq (p i) = 1) →
  ‖(∑ i : Fin 4, p i)‖ < 4 →
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
  0 < d ∧
  (Mᴴ * M).det = (d : ℂ) ∧
  IsUnit (Mᴴ * M).det ∧
  G = M * (Mᴴ * M)⁻¹ ∧
  Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := @seed_column_frame_explicit_inverse
example : ∀ (p : Fin 4 → ℂ),
  (∀ i, Complex.normSq (p i) = 1) →
  ‖(∑ i : Fin 4, p i)‖ ≤ (4 : ℝ) := @seed_unit_phase_sum_norm_le_four

def p0 : Fin 4 → ℂ := ![1, -1, 1, -1]
def pi : Fin 4 → ℂ := ![1, 1, 1, Complex.I]
def M (p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  fun i j => if j = 0 then 1 else p i

theorem p0_unit (i : Fin 4) : Complex.normSq (p0 i) = 1 := by
  fin_cases i <;> norm_num [p0, Complex.normSq]
theorem pi_unit (i : Fin 4) : Complex.normSq (pi i) = 1 := by
  fin_cases i <;> norm_num [pi, Complex.normSq]
theorem p0_gap : ‖∑ i : Fin 4, p0 i‖ < 4 := by
  norm_num [p0, Fin.sum_univ_four]
theorem pi_gap : ‖∑ i : Fin 4, pi i‖ < 4 := by
  have hSq : ‖∑ i : Fin 4, pi i‖ ^ 2 = 10 := by
    rw [Complex.sq_norm]
    norm_num [pi, Fin.sum_univ_four, Complex.normSq]
  nlinarith [norm_nonneg (∑ i : Fin 4, pi i)]

/-- Both a zero sum and a genuinely nonreal nonzero sum consume every output. -/
example :
  let p := p0
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
  0 < d ∧
  (Mᴴ * M).det = (d : ℂ) ∧
  IsUnit (Mᴴ * M).det ∧
  G = M * (Mᴴ * M)⁻¹ ∧
  Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := seed_column_frame_explicit_inverse p0 p0_unit p0_gap
example :
  let p := pi
  let S : ℂ := ∑ i : Fin 4, p i
  let M : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then 1 else p i
  let d : ℝ := 16 - ‖S‖ ^ 2
  let G : Matrix (Fin 4) (Fin 2) ℂ :=
    fun i j => if j = 0 then
      ((4 : ℂ) - p i * (starRingEnd ℂ) S) / (d : ℂ)
    else ((4 : ℂ) * p i - S) / (d : ℂ)
  Mᴴ * M = !![4, S; (starRingEnd ℂ) S, 4] ∧
  0 < d ∧
  (Mᴴ * M).det = (d : ℂ) ∧
  IsUnit (Mᴴ * M).det ∧
  G = M * (Mᴴ * M)⁻¹ ∧
  Mᴴ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  Gᴴ * M = (1 : Matrix (Fin 2) (Fin 2) ℂ) := seed_column_frame_explicit_inverse pi pi_unit pi_gap

/-- The actual Gram inverse in the zero-sum case gives G=M/4. -/
theorem p0_inverse_frame : M p0 * ((M p0)ᴴ * M p0)⁻¹ = (1 / 4 : ℝ) • M p0 := by
  have hG := (seed_column_frame_explicit_inverse p0 p0_unit p0_gap).2.2.2.2.1
  change _ = M p0 * ((M p0)ᴴ * M p0)⁻¹ at hG
  rw [← hG]
  ext i j
  fin_cases j
  all_goals norm_num [p0, M, Fin.sum_univ_four, Matrix.smul_apply, Complex.real_smul]
  all_goals ring

/-- Actual inverse entries at p=(1,1,1,i), d=6 detect both conjugation columns. -/
theorem pi_inverse_entries : (M pi * ((M pi)ᴴ * M pi)⁻¹) 3 0 = (1 - Complex.I) / 2 ∧
    (M pi * ((M pi)ᴴ * M pi)⁻¹) 3 1 = (-1 + Complex.I) / 2 ∧
    (M pi * ((M pi)ᴴ * M pi)⁻¹) 0 0 = (1 + Complex.I) / 6 ∧
    (M pi * ((M pi)ᴴ * M pi)⁻¹) 0 1 = (1 - Complex.I) / 6 := by
  have hG := (seed_column_frame_explicit_inverse pi pi_unit pi_gap).2.2.2.2.1
  change _ = M pi * ((M pi)ᴴ * M pi)⁻¹ at hG
  rw [← hG]
  norm_num [pi, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq]
  norm_num [show (starRingEnd ℂ) (3 : ℂ) = 3 from map_ofNat _ _, Complex.I_sq]
  constructor
  · ring_nf
    norm_num [Complex.I_sq]
    ring
  · repeat' constructor
    all_goals ring

/-- Constant phases attain the norm-four boundary and only use the global sum helper. -/
example : ‖∑ _i : Fin 4, (1 : ℂ)‖ = (4 : ℝ) ∧
    ‖∑ _i : Fin 4, (1 : ℂ)‖ ≤ (4 : ℝ) := by
  refine ⟨by norm_num, seed_unit_phase_sum_norm_le_four (fun _ => 1) ?_⟩
  intro i
  norm_num

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_column_frame_explicit_inverse
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.seed_unit_phase_sum_norm_le_four
end QuantumAlgorithm.Tests.MUB6SeedInverseRegression
