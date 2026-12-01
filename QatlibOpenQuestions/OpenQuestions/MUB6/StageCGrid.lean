module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A complete terminal grid for the four refinement levels of Stage C
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCGrid

noncomputable def mid {m : ℕ} (b : Fin m) : ℝ := (2 * (b.val : ℝ) + 1) / (2 * m)
noncomputable def half (m : ℕ) : ℝ := 1 / (2 * m)

private theorem bin_exists (m : ℕ) (hm : 0 < m) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ b : Fin m, |z - mid b| ≤ half m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbounds (b : Fin m) (lo : (b.val : ℝ) ≤ m*z) (hi : m*z ≤ b.val+1) :
      |z - mid b| ≤ half m := by
    rw [abs_le]
    simp only [half, mid]
    constructor <;> field_simp <;> linarith
  rcases eq_or_lt_of_le hz1 with he | hz'
  · let b : Fin m := ⟨m-1, by omega⟩
    have eqb : (b.val : ℝ) + 1 = m := by
      exact_mod_cast (show b.val + 1 = m by dsimp [b]; omega)
    exact ⟨b, hbounds b (by rw [he]; linarith) (by rw [he]; linarith)⟩
  · let n := ⌊(m : ℝ)*z⌋₊
    have h0 : (n : ℝ) ≤ m*z := Nat.floor_le (mul_nonneg hm'.le hz)
    have h1 : m*z < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn : n < m := by
      exact_mod_cast (h0.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hz' hm'] : (m:ℝ)*z < m))
    exact ⟨⟨n, hn⟩, hbounds ⟨n, hn⟩ h0 h1.le⟩

/-- The label index contains five effective digits when there are six phases
and one is fixed. The unused digit at j0 has no effect on the physical cell. -/
noncomputable def center {ι : Type*} [DecidableEq ι] {m : ℕ}
    (j0 : ι) (b : ι → Fin m) (j : ι) : ℝ := if j = j0 then 0 else mid (b j)

theorem grid_cover {ι : Type*} [DecidableEq ι] (j0 : ι) (m : ℕ) (hm : 0 < m)
    (β : ι → ℝ) (h0 : β j0 = 0) (hc : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ b : ι → Fin m, center j0 b j0 = 0 ∧ 0 ≤ half m ∧
      ∀ j, |β j - center j0 b j| ≤ half m := by
  choose b hb using fun j => bin_exists m hm (β j) (hc j).1 (hc j).2
  have hh : 0 ≤ half m := by unfold half; positivity
  refine ⟨b, by simp [center], hh, ?_⟩
  intro j
  by_cases hj : j = j0
  · simpa [center, hj, h0] using hh
  · simpa [center, hj] using hb j

def parent {m : ℕ} (b : Fin (2*m)) : Fin m := ⟨b.val/2, by have := b.isLt; omega⟩

theorem child_boundary {m : ℕ} (b : Fin (2*m)) :
    |mid b - mid (parent b)| + half (2*m) ≤ half m := by
  have hm : 0 < m := by have := b.isLt; omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hbit : b.val = 2*(parent b).val ∨ b.val = 2*(parent b).val+1 := by
    dsimp [parent]
    omega
  have hr : (b.val : ℝ) = 2*(parent b).val ∨ (b.val : ℝ) = 2*(parent b).val+1 := by
    rcases hbit with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hann : mid b - mid (parent b) = -half (2*m) ∨ mid b - mid (parent b) = half (2*m) := by
    rcases hr with h | h
    · left
      dsimp only [mid, half]
      push_cast
      rw [h]
      field_simp
      ring
    · right
      dsimp only [mid, half]
      push_cast
      rw [h]
      field_simp
      ring
  have hp : 0 ≤ half (2*m) := by unfold half; positivity
  have he : half (2*m) + half (2*m) = half m := by unfold half; push_cast; field_simp; ring
  rcases hann with h | h <;> rw [h] <;> simpa [abs_of_nonneg hp] using he.le

/-- A rejection on a parent box remains valid on the whole closed child.
This transports the quantified nonlinear predicate, so the refinement can
reuse a verified ancestor rejection at any of 12, 24 or 48 subdivisions. -/
theorem inherit_rejection {ι : Type*} [DecidableEq ι] {m : ℕ} (j0 : ι)
    (b : ι → Fin (2*m)) (P : (ι → ℝ) → Prop)
    (reject : ∀ t : ι → ℝ, t j0 = 0 → (∀ j, |t j| ≤ half m) →
      ¬ P (fun j => center j0 (fun i => parent (b i)) j + t j)) (x : ι → ℝ)
    (h0 : x j0 = 0) (hb : ∀ j, |x j| ≤ half (2*m)) :
    ¬ P (fun j => center j0 b j + x j) := by
  let t := fun j => center j0 b j - center j0 (fun i => parent (b i)) j + x j
  have ht0 : t j0 = 0 := by simp [t, center, h0]
  have ht : ∀ j, |t j| ≤ half m := by
    intro j
    by_cases hj : j = j0
    · subst j
      rw [ht0, abs_zero]
      unfold half
      positivity
    · dsimp only [t]
      simp only [center, hj, ite_false]
      exact (abs_add_le _ _).trans ((add_le_add_right (hb j) _).trans (child_boundary (b j)))
  have he : (fun j => center j0 (fun i => parent (b i)) j + t j) =
      (fun j => center j0 b j + x j) := by funext j; dsimp [t]; ring
  exact he ▸ reject t ht0 ht

/-- Concrete terminal grid in the source's sum-of-two-triples coordinates. -/
theorem stageC_terminal_tree (β : Fin 3 ⊕ Fin 3 → ℝ) (h0 : β (.inl 0) = 0)
    (hc : ∀ j, 0 ≤ β j ∧ β j ≤ 1) :
    ∃ b : Fin 3 ⊕ Fin 3 → Fin 96, center (.inl 0) b (.inl 0) = 0 ∧
      ∀ j, |β j - center (.inl 0) b j| ≤ 1/192 := by
  obtain ⟨b, hb, _, hdist⟩ := grid_cover (.inl 0) 96 (by decide) β h0 hc
  have hh : half 96 = (1 : ℝ) / 192 := by norm_num [half]
  exact ⟨b, hb, fun j => (hh ▸ hdist j)⟩

run_cmd
  for n in #[``stageC_terminal_tree, ``inherit_rejection] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the Stage C grid"
end QatlibOpenQuestions.MUB6.StageCGrid
