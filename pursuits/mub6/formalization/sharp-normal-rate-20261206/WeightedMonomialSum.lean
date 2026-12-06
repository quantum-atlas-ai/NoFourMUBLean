module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
public import Mathlib.Analysis.Complex.Basic
import Lean.Util.CollectAxioms

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0

theorem length_complex_re_im (z : ℂ) : length ![z.re, z.im] = ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [length,energy,Fin.sum_univ_two]

theorem weighted_monomial_taylor_bound {m : ℕ}
    (A : Fin 90 → Matrix (Fin m) (Fin 2) ℝ) (v : Fin 90 → Fin 2 → ℝ)
    (a b : Fin 90 → ℝ) (hA : ∀ i, Op (A i) (a i)) (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ i, length (v i) ≤ b i) :
    length (∑ i, A i *ᵥ v i) ≤ ∑ i, a i * b i := by
  have sum_triangle (s : Finset (Fin 90)) :
      length (∑ i ∈ s, A i *ᵥ v i) ≤ ∑ i ∈ s, length (A i *ᵥ v i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [length, energy]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (length_add _ _).trans (add_le_add_right ih _)
  calc
    length (∑ i, A i *ᵥ v i) ≤ ∑ i, length (A i *ᵥ v i) := sum_triangle Finset.univ
    _ ≤ ∑ i, a i * length (v i) := Finset.sum_le_sum fun i _ => hA i (v i)
    _ ≤ ∑ i, a i * b i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (ha i)

#print axioms weighted_monomial_taylor_bound
run_cmd do
  for n in [``length_complex_re_im,``weighted_monomial_taylor_bound] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0
