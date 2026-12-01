module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoPhaseGrid
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCoarseWitnesses
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoMatrixExponents
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Exclusion of all 264 actual first-level rejected boxes of the Tao sieve
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid

/-- The upstream enumeration orders its five base-six digits lexicographically. -/
def binDigits (rank : Nat) (j : Fin 5) : Fin 6 :=
  ⟨rank / 6 ^ (4 - j.val) % 6, Nat.mod_lt _ (by decide)⟩

def columnExponents (c : Fin 6) (j : Fin 5) : ℤ :=
  QatlibDev.OpenQuestions.MUB6.TaoGram.exponent j.succ c

def validBox (w : Nat × Fin 6) : Bool :=
  decide (w.1 < 6 ^ 5 ∧ 5080 ^ 2 ≤
    coarseScore (fun j => rotatedBin (binDigits w.1 j) (columnExponents w.2 j)))

set_option maxRecDepth 10000 in
theorem allCoarseScores : coarseWitnesses.all validBox = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem rejected_count : (coarseWitnesses.map Prod.fst).Nodup ∧
    coarseWitnesses.length = 264 := by decide +kernel

/-- Each one of the 264 listed boxes, at its specified actual Tao column, is
impossible for every continuum point of its closed five-dimensional box. -/
theorem rejected_coarse_box (rank : Nat) (col : Fin 6) (mem : (rank, col) ∈ coarseWitnesses)
    (θ : Fin 5 → ℝ) (hθ : ∀ j, |θ j - coarseAngle (binDigits rank j)| ≤ Real.pi / 6) :
    Complex.normSq (1 + ∑ j, Complex.exp (Complex.I *
      ((θ j - 2 * Real.pi * columnExponents col j / 3 : ℝ) : ℂ))) ≠ 6 := by
  have hv := List.all_eq_true.mp allCoarseScores _ mem
  have hs := (of_decide_eq_true hv).2
  exact unrotated_coarse_reject _ _ hs θ hθ

def retainedCoarse : Finset Nat :=
  Finset.range (6 ^ 5) \ (coarseWitnesses.map Prod.fst).toFinset

theorem retained_count : retainedCoarse.card = 7512 := by
  have sub : (coarseWitnesses.map Prod.fst).toFinset ⊆ Finset.range (6 ^ 5) := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    have hv := List.all_eq_true.mp allCoarseScores _ hw
    exact Finset.mem_range.mpr (of_decide_eq_true hv).1
  rw [retainedCoarse, Finset.card_sdiff_of_subset sub, Finset.card_range,
    List.toFinset_card_of_nodup rejected_count.1, List.length_map, rejected_count.2]
  norm_num

private def rankOf (b : Fin 5 → Fin 6) : Nat :=
  ((((b 0).val * 6 + (b 1).val) * 6 + (b 2).val) * 6 + (b 3).val) * 6 + (b 4).val

private theorem digits_rankOf (b : Fin 5 → Fin 6) (j : Fin 5) : binDigits (rankOf b) j = b j := by
  have h0 := (b 0).isLt
  have h1 := (b 1).isLt
  have h2 := (b 2).isLt
  have h3 := (b 3).isLt
  have h4 := (b 4).isLt
  apply Fin.ext
  fin_cases j <;> simp [rankOf, binDigits] <;> omega

private theorem covered_phase (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 2 * Real.pi) :
    ∃ b : Fin 6, |t - coarseAngle b| ≤ Real.pi / 6 := by
  have hpi := Real.pi_pos
  by_cases h1 : t ≤ Real.pi / 3
  · exact ⟨0, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩
  by_cases h2 : t ≤ 2 * Real.pi / 3
  · exact ⟨1, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩
  by_cases h3 : t ≤ Real.pi
  · exact ⟨2, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩
  by_cases h4 : t ≤ 4 * Real.pi / 3
  · exact ⟨3, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩
  by_cases h5 : t ≤ 5 * Real.pi / 3
  · exact ⟨4, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩
  exact ⟨5, by rw [abs_le]; norm_num [coarseAngle]; constructor <;> linarith⟩

/-- Each actually unbiased point on the entire closed five-dimensional torus
parameter cube belongs to one of the 7,512 retained first-level boxes. -/
theorem retained_cover (θ : Fin 5 → ℝ)
    (cube : ∀ j, 0 ≤ θ j ∧ θ j ≤ 2 * Real.pi)
    (unbiased : ∀ col : Fin 6, Complex.normSq (1 + ∑ j, Complex.exp (Complex.I *
      ((θ j - 2 * Real.pi * columnExponents col j / 3 : ℝ) : ℂ))) = 6) :
    ∃ rank ∈ retainedCoarse, ∀ j, |θ j - coarseAngle (binDigits rank j)| ≤ Real.pi / 6 := by
  choose b hb using fun j => covered_phase (θ j) (cube j).1 (cube j).2
  have inBox : ∀ j, |θ j - coarseAngle (binDigits (rankOf b) j)| ≤ Real.pi / 6 :=
    fun j => by simpa only [digits_rankOf] using hb j
  refine ⟨rankOf b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, inBox⟩
  · have h0 := (b 0).isLt
    have h1 := (b 1).isLt
    have h2 := (b 2).isLt
    have h3 := (b 3).isLt
    have h4 := (b 4).isLt
    unfold rankOf
    omega
  · intro hr
    obtain ⟨⟨r, col⟩, hc, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    change r = rankOf b at h
    subst r
    exact rejected_coarse_box _ _ hc θ inBox (unbiased col)

run_cmd
  for decl in #[``rejected_coarse_box, ``rejected_count, ``retained_count, ``retained_cover] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the first-level Tao sieve"

end QatlibOpenQuestions.MUB6.TaoPhaseGrid
