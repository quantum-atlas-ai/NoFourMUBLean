module

public import QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineApproxGram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

/-- The affine axis indicator, instantiated directly in the integers. -/
def axisInt (i : Fin 5) : ℤ := axis i

/-- The integer form of twice the affine Gram entry defect. -/
def packedDefect (D : ℤ) (K : Fin 4 → Fin 5 → ℤ) (F : Fin 5 → Fin 5 → ℤ)
    (A : Fin 5 → ℤ) (M L S _E : ℤ) (i j : Fin 5) : ℤ :=
  2 * ((∑ r, K r i * K r j) + (∑ n, F n i * F n j)) +
    M * (A i * axisInt j + axisInt i * A j) -
  2 * D * (L * (if i = j then 1 else 0) +
    (S - 2 * L) * (axisInt i * axisInt j))

/-- An exact, denominator-free certificate for the common case `p = 1`. -/
def PackedApproxGramCheck (D : ℤ) (K : Fin 4 → Fin 5 → ℤ)
    (F : Fin 5 → Fin 5 → ℤ) (A : Fin 5 → ℤ) (M L S E : ℤ) : Prop :=
  0 < D ∧ 0 ≤ M ∧ 0 ≤ E ∧ S + 10 * E < D ∧
  ∀ i j, |packedDefect D K F A M L S E i j| ≤ 2 * D * E

instance (D : ℤ) (K : Fin 4 → Fin 5 → ℤ) (F : Fin 5 → Fin 5 → ℤ)
    (A : Fin 5 → ℤ) (M L S E : ℤ) : Decidable (PackedApproxGramCheck D K F A M L S E) := by
  unfold PackedApproxGramCheck
  infer_instance

/-- Decoding the packed certificate gives the original rational check. -/
theorem approx_of_packed (D : ℤ) (K : Fin 4 → Fin 5 → ℤ)
    (F : Fin 5 → Fin 5 → ℤ) (A : Fin 5 → ℤ) (M L S E : ℤ)
    (h : PackedApproxGramCheck D K F A M L S E) :
    ApproxGramCheck (fun r i => (K r i : ℚ) / D)
      (fun n i => (F n i : ℚ) / D) (fun _ => 1)
      (fun i => (A i : ℚ) / D) ((M : ℚ) / D) ((L : ℚ) / D) ((S : ℚ) / D) ((E : ℚ) / D) := by
  obtain ⟨hD, hM, hE, hS, hdef⟩ := h
  have hposD : (0 : ℚ) < D := by exact_mod_cast hD
  have hposden : (0 : ℚ) < 2 * D ^ 2 := by positivity
  have haxis (i : Fin 5) : ((axisInt i : ℚ)) = axis i := by
    simp [axis, axisInt]
  refine ⟨?_, fun _ => by norm_num, ?_, ?_, ?_⟩
  · intro i j
    have hK : 2 * (D : ℚ) ^ 2 *
        (∑ r, ((K r i : ℚ) / D) * ((K r j : ℚ) / D)) =
        2 * ∑ r, (K r i : ℚ) * (K r j : ℚ) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      field_simp [ne_of_gt hposD]
    have hF : 2 * (D : ℚ) ^ 2 *
        (∑ n, ((F n i : ℚ) / D) * ((F n j : ℚ) / D)) =
        2 * ∑ n, (F n i : ℚ) * (F n j : ℚ) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      field_simp [ne_of_gt hposD]
    have hMterm : 2 * (D : ℚ) ^ 2 * (((M : ℚ) / D / 2) *
        (((A i : ℚ) / D) * axis j + axis i * ((A j : ℚ) / D))) =
        (M : ℚ) * ((A i : ℚ) * axisInt j + axisInt i * (A j : ℚ)) := by
      rw [← haxis i, ← haxis j]
      field_simp [ne_of_gt hposD]
    have hRterm : 2 * (D : ℚ) ^ 2 * (((L : ℚ) / D *
        (if i = j then 1 else 0) +
        ((S : ℚ) / D - 2 * (L : ℚ) / D) * (axis i * axis j))) =
        2 * (D : ℚ) * ((L : ℚ) * (if i = j then 1 else 0) +
        ((S : ℚ) - 2 * (L : ℚ)) * (axisInt i * axisInt j)) := by
      rw [← haxis i, ← haxis j]
      field_simp [ne_of_gt hposD]
    have hscaled : 2 * (D : ℚ) ^ 2 *
        ((∑ r, ((K r i : ℚ) / D) * ((K r j : ℚ) / D)) +
        (∑ n, ((F n i : ℚ) / D) * ((F n j : ℚ) / D)) +
        ((M : ℚ) / D / 2) *
        (((A i : ℚ) / D) * axis j + axis i * ((A j : ℚ) / D)) -
        ((L : ℚ) / D * (if i = j then 1 else 0) +
        ((S : ℚ) / D - 2 * (L : ℚ) / D) * (axis i * axis j))) =
        ((packedDefect D K F A M L S E i j : ℚ)) := by
      calc
        2 * (D : ℚ) ^ 2 * ((∑ r, ((K r i : ℚ) / D) * ((K r j : ℚ) / D)) +
            (∑ n, ((F n i : ℚ) / D) * ((F n j : ℚ) / D)) +
            ((M : ℚ) / D / 2) *
            (((A i : ℚ) / D) * axis j + axis i * ((A j : ℚ) / D)) -
            ((L : ℚ) / D * (if i = j then 1 else 0) +
            ((S : ℚ) / D - 2 * (L : ℚ) / D) * (axis i * axis j))) =
            2 * (D : ℚ) ^ 2 *
              (∑ r, ((K r i : ℚ) / D) * ((K r j : ℚ) / D)) +
            2 * (D : ℚ) ^ 2 *
              (∑ n, ((F n i : ℚ) / D) * ((F n j : ℚ) / D)) +
            2 * (D : ℚ) ^ 2 *
              (((M : ℚ) / D / 2) *
              (((A i : ℚ) / D) * axis j + axis i * ((A j : ℚ) / D))) -
            2 * (D : ℚ) ^ 2 *
              ((L : ℚ) / D * (if i = j then 1 else 0) +
              ((S : ℚ) / D - 2 * (L : ℚ) / D) * (axis i * axis j)) := by
          ring
        _ = ((packedDefect D K F A M L S E i j : ℚ)) := by
          rw [hK, hF, hMterm, hRterm]
          unfold packedDefect
          push_cast
          split <;> simp_all <;> ring
    have hentry : ((∑ r, ((K r i : ℚ) / D) * ((K r j : ℚ) / D)) +
        (∑ n, ((F n i : ℚ) / D) * ((F n j : ℚ) / D)) +
        ((M : ℚ) / D / 2) *
        (((A i : ℚ) / D) * axis j + axis i * ((A j : ℚ) / D)) -
        ((L : ℚ) / D * (if i = j then 1 else 0) +
        ((S : ℚ) / D - 2 * (L : ℚ) / D) * (axis i * axis j))) =
        ((packedDefect D K F A M L S E i j : ℚ) / (2 * (D : ℚ) ^ 2)) := by
      exact (eq_div_iff (ne_of_gt hposden)).mpr (by rw [mul_comm]; exact hscaled)
    have hdefq : |((packedDefect D K F A M L S E i j : ℚ))| ≤
        2 * (D : ℚ) * (E : ℚ) := by
      exact_mod_cast hdef i j
    simp only [one_mul]
    simp only [mul_div_assoc] at hentry
    rw [hentry, abs_div, abs_of_pos hposden, div_le_div_iff₀ hposden hposD]
    calc
      |((packedDefect D K F A M L S E i j : ℚ))| * (D : ℚ) ≤
          (2 * (D : ℚ) * (E : ℚ)) * (D : ℚ) :=
        mul_le_mul_of_nonneg_right hdefq hposD.le
      _ = (E : ℚ) * (2 * (D : ℚ) ^ 2) := by ring
  · exact div_nonneg (by exact_mod_cast hM) hposD.le
  · exact div_nonneg (by exact_mod_cast hE) hposD.le
  · have hq : (S : ℚ) + 10 * E < D := by exact_mod_cast hS
    have hh : ((S : ℚ) + 10 * E) / D < 1 := (div_lt_iff₀ hposD).2 (by simpa using hq)
    rw [add_div, mul_div_assoc] at hh
    exact hh

#print axioms approx_of_packed
run_cmd do
  for name in [``approx_of_packed] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
