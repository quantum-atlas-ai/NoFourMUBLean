module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementGeometry
import Lean.Util.CollectAxioms

/-!
# From true column profiles to universal original-box classifications

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined

open TaoPhaseGrid

/-- Supply the actual checked numerical template with the correct five canonical digits. -/
def HasProfiles (s : Level) : Prop :=
  ∀ j, j < s.profiles → ∃ cell : QuadraticCell, cell.level = s.m ∧
    (∀ i, cell.digits i = profileDigit s j i) ∧
    (cell.linearCheck = true ∨ cell.check = true)

abbrev CertifiedCell := {c : QuadraticCell // c.linearCheck = true ∨ c.check = true}

/-- The finite source condition is exactly the integer contract of the continuous theorem. -/
theorem original_box_excluded_of_cell {s : Level} (hm : 0 < s.m)
    {n j : Nat} (hc : ∃ cell : QuadraticCell, cell.level = s.m ∧
      (∀ i, cell.digits i = profileDigit s j i) ∧ (cell.linearCheck = true ∨ cell.check = true)) {c : Fin 6} {p : Fin 5 ≃ Fin 5}
    {neg : Bool} {wind : Fin 5 → ℤ} (h : OriginalMatch s n j c p neg wind) :
    TaoBoxes.Excluded (fun i => TaoBoxes.middle s.m (originalDigit s n i) -
      (TaoM12.sourceExponent c i : ℝ)/3) (1/(2*(s.m : ℝ))) := by
  obtain ⟨cell, levelOk, digitsOk, valid⟩ := hc
  have hmatch : TaoBoxes.Matches cell.level (originalDigit s n) (TaoM12.sourceExponent c)
      cell.digits p neg wind := by
    rw [levelOk, funext digitsOk]
    exact h
  have out := TaoBoxes.original_of_matches cell (by omega) valid (originalDigit s n)
    (TaoM12.sourceExponent c) p neg wind hmatch
  simpa only [levelOk] using out

theorem original_box_excluded {s : Level} (hm : 0 < s.m) (hc : HasProfiles s)
    {n j : Nat} (hj : j < s.profiles) {c : Fin 6} {p : Fin 5 ≃ Fin 5}
    {neg : Bool} {wind : Fin 5 → ℤ} (h : OriginalMatch s n j c p neg wind) :
    TaoBoxes.Excluded (fun i => TaoBoxes.middle s.m (originalDigit s n i) -
      (TaoM12.sourceExponent c i : ℝ)/3) (1/(2*(s.m : ℝ))) :=
  original_box_excluded_of_cell hm (hc j hj) h

theorem physical_classification {s : Level} (hm : 0 < s.m) (profiles : HasProfiles s)
    (inputs : ∀ n, n < 32*s.parents → Classified s n) : PhysicalClassification s := by
  intro n hn
  rcases inputs n hn with hit | ⟨j, hj, c, p, neg, w, he⟩
  · exact Or.inl hit
  · exact Or.inr ⟨c, original_box_excluded hm profiles hj he⟩

run_cmd do
  for n in [``original_box_excluded, ``physical_classification] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
