module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRoundedSupport
import Lean.Util.CollectAxioms

/-! A rational certificate for any rejected orthogonality or unbiasedness
edge of the scalar Stage C support graph.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCSupport

open TaoQuadratic

structure EdgeWitness where
  indices : Fin 6 → Fin 576
  lower : ℚ
  upper : ℚ
  gradient : ℚ
  angle : ℚ

def EdgeWitness.check (w : EdgeWitness) : Bool := decide (
  0 ≤ w.lower ∧ (w.lower = 0 ∨ (w.lower+12/10^8)^2 ≤ roundedScore w.indices) ∧
  12/10^8 ≤ w.upper ∧ roundedScore w.indices ≤ (w.upper-12/10^8)^2 ∧
  0 ≤ w.gradient ∧ gradUpperSq w.indices ≤ w.gradient^2 ∧ 0 ≤ w.angle)

private theorem EdgeWitness.bounds (w : EdgeWitness) (h : w.check = true) :
    let m := gridPhase w.indices
    (0 : ℝ) ≤ w.lower ∧ (w.lower : ℝ) ≤ ‖∑ i, m i‖ ∧
    ‖∑ i, m i‖ ≤ (w.upper : ℝ) ∧ grad m ≤ (w.gradient : ℝ) ∧ (0 : ℝ) ≤ w.angle := by
  simp only [EdgeWitness.check, decide_eq_true_eq] at h
  obtain ⟨pos,lo,delta,hi,ng,gu,nt⟩ := h
  obtain ⟨hn,hg⟩ := rounded_bounds w.indices w.upper w.gradient delta hi ng gu
  exact ⟨by exact_mod_cast pos, rounded_lower w.indices w.lower pos lo, hn, hg, by exact_mod_cast nt⟩

def EdgeWitness.rejectsO (w : EdgeWitness) : Bool := decide (
  244948975/10^8*w.angle < w.lower ∨ w.gradient*w.angle + w.upper*(w.angle^2/2) < w.lower^2)

def EdgeWitness.rejectsU (w : EdgeWitness) : Bool := decide (
  244948975/10^8*(1+w.angle) < w.lower ∨
  w.upper + 244948975/10^8*w.angle < 244948974/10^8 ∨
  let error := 2*w.gradient*w.angle + (6+w.upper)*w.angle^2
  error < 6-w.upper^2 ∨ error < w.lower^2-6)

private theorem root_bounds :
    (244948974/10^8 : ℝ) ≤ Real.sqrt 6 ∧ Real.sqrt 6 ≤ 244948975/10^8 :=
  ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num), Real.sqrt_le_iff.mpr (by norm_num)⟩

theorem EdgeWitness.no_orthogonal (w : EdgeWitness) (h : w.check = true) (reject : w.rejectsO = true)
    (z : Fin 6 → ℝ) (hz : Real.sqrt (∑ i, z i^2) ≤ (w.angle : ℝ)) :
    ∑ i, gridPhase w.indices i * rot (z i) ≠ 0 := by
  intro orth
  obtain ⟨lo0,lo,hi,hg,t0⟩ := w.bounds h
  let m := gridPhase w.indices
  have unit (i : Fin 6) : ‖m i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change (∑ i, m i * rot (z i)) = 0 at orth
  change (w.lower : ℝ) ≤ ‖∑ i, m i‖ at lo
  change ‖∑ i, m i‖ ≤ (w.upper : ℝ) at hi
  change grad m ≤ (w.gradient : ℝ) at hg
  simp only [EdgeWitness.rejectsO, decide_eq_true_eq] at reject
  rcases reject with direct | support
  · have bound := magnitude_change m unit z w.angle hz
    rw [orth, norm_zero, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at bound
    have outward := mul_le_mul_of_nonneg_right root_bounds.2 t0
    have d := (Rat.cast_lt (K := ℝ)).mpr direct
    push_cast at d
    linarith
  · have bound := necessary_orthogonal m unit z w.angle hz orth
    have g := mul_le_mul_of_nonneg_right hg t0
    have n := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (w.angle:ℝ)^2/2)
    have lower := (sq_le_sq₀ lo0 (norm_nonneg _)).mpr lo
    rw [Complex.normSq_eq_norm_sq] at bound
    have d := (Rat.cast_lt (K := ℝ)).mpr support
    push_cast at d
    linarith only [g,n,lower,bound,d]

theorem EdgeWitness.no_unbiased (w : EdgeWitness) (h : w.check = true) (reject : w.rejectsU = true)
    (z : Fin 6 → ℝ) (hz : Real.sqrt (∑ i, z i^2) ≤ (w.angle : ℝ)) :
    Complex.normSq (∑ i, gridPhase w.indices i * rot (z i)) ≠ 6 := by
  intro unbiased
  obtain ⟨lo0,lo,hi,hg,t0⟩ := w.bounds h
  let m := gridPhase w.indices
  have unit (i : Fin 6) : ‖m i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change Complex.normSq (∑ i, m i * rot (z i)) = 6 at unbiased
  change (w.lower : ℝ) ≤ ‖∑ i, m i‖ at lo
  change ‖∑ i, m i‖ ≤ (w.upper : ℝ) at hi
  change grad m ≤ (w.gradient : ℝ) at hg
  have direct := magnitude_change m unit z w.angle hz
  have root : ‖∑ i, m i * rot (z i)‖ = Real.sqrt 6 := by
    rw [← unbiased, Complex.norm_def]
  rw [root] at direct
  have dUp := mul_le_mul_of_nonneg_right root_bounds.2 t0
  have upper0 := (norm_nonneg _).trans hi
  have lower := (sq_le_sq₀ lo0 (norm_nonneg _)).mpr lo
  have upper := (sq_le_sq₀ (norm_nonneg _) upper0).mpr hi
  have support := necessary_unbiased m unit z w.angle hz unbiased
  rw [Complex.normSq_eq_norm_sq] at support
  have g := mul_le_mul_of_nonneg_right hg t0
  have n := mul_le_mul_of_nonneg_right (add_le_add_right hi 6) (sq_nonneg (w.angle : ℝ))
  simp only [EdgeWitness.rejectsU, decide_eq_true_eq] at reject
  rcases reject with above | below | nearZero | far
  · have d := (Rat.cast_lt (K := ℝ)).mpr above
    push_cast at d
    linarith [(abs_le.mp direct).1,root_bounds.2]
  · have d := (Rat.cast_lt (K := ℝ)).mpr below
    push_cast at d
    linarith [(abs_le.mp direct).2,root_bounds.1]
  · have d := (Rat.cast_lt (K := ℝ)).mpr nearZero
    push_cast at d
    nlinarith only [(abs_le.mp support).2, upper,g,n,d]
  · have d := (Rat.cast_lt (K := ℝ)).mpr far
    push_cast at d
    nlinarith only [(abs_le.mp support).1, lower,g,n,d]

run_cmd
  for decl in #[``EdgeWitness.no_unbiased, ``EdgeWitness.no_orthogonal] do
    for a in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in the general scalar edge verifier: {a}"

end QatlibOpenQuestions.MUB6.StageCSupport
