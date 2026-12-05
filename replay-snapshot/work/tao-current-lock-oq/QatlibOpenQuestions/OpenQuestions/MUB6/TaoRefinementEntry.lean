module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementCube
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCoarsePhaseCover
import Lean.Util.CollectAxioms

/-!
# Entry to the true retained Tao list from the full unbiased phase cube

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.TaoRefined

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-- The typed matrix entry in the coarse theorem is the exponent used by every later transport. -/
theorem exponent_agrees : ∀ c : Fin 6, ∀ i : Fin 5,
    TaoM12.sourceExponent c i = TaoPhaseGrid.columnExponents c i := by decide +kernel

/-- Translate the continuously certified coarse retained cover from radians to cycles. -/
theorem coarse_cover : CoarseCover := by
  intro u cube hu
  let a := 2*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have cube' (i : Fin 5) : 0 ≤ a * u i ∧ a * u i ≤ 2 * Real.pi := by
    refine ⟨mul_nonneg ha.le (cube i).1, ?_⟩
    refine (mul_le_mul_of_nonneg_left (cube i).2 ha.le).trans_eq ?_
    simp [a]
  have eqangle (i : Fin 5) (c : Fin 6) :
      a*u i - 2*Real.pi*(TaoPhaseGrid.columnExponents c i : ℝ)/3 =
      2*Real.pi*(u i - (TaoM12.sourceExponent c i : ℝ)/3) := by
    rw [exponent_agrees]
    dsimp [a]
    ring
  have ub (c : Fin 6) : Complex.normSq (1 + ∑ i, Complex.exp (Complex.I *
      ((a*u i - 2*Real.pi*(TaoPhaseGrid.columnExponents c i : ℝ)/3 : ℝ) : ℂ))) = 6 := by
    simpa only [eqangle, TaoLinearEdge.phasor] using hu c
  obtain ⟨r, hr, h⟩ := TaoPhaseGrid.retained_cover (fun i => a*u i) cube' ub
  obtain ⟨hbound, hnot⟩ := Finset.mem_sdiff.mp hr
  refine ⟨r, Finset.mem_range.mp hbound, fun hmem => hnot (List.mem_toFinset.mpr hmem), ?_⟩
  intro i
  have scale : a*(u i - TaoBoxes.middle 6 (component 6 r i)) =
      a*u i - TaoPhaseGrid.coarseAngle (TaoPhaseGrid.binDigits r i) := by
    unfold TaoBoxes.middle TaoPhaseGrid.coarseAngle
    change a * (u i - (2*(component 6 r i : ℝ)+1)/(2*(6:ℝ))) =
      a*u i - (2*(component 6 r i : ℝ)+1)*Real.pi/6
    dsimp [a]; ring
  have hbig := h i
  rw [← scale, abs_mul, abs_of_pos ha] at hbig
  have small : Real.pi/6 = a * (1/(2*(6:ℝ))) := by dsimp [a]; ring
  rw [small] at hbig
  exact le_of_mul_le_mul_left hbig ha

/-- The entire actual phase cube first reaches an actual retained M=12 box. -/
theorem twelve_cover (verified : PhysicalTwelve) (u : Fin 5 → ℝ)
    (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :
    ∃ k : Fin 24240, InBox 12 (component 12 (TaoM12.retainedId k)) u :=
  twelve_cover_of_coarse coarse_cover verified u cube hu

/-- All verified source levels carry each unbiased point of the closed cube to a specific terminal cell. -/
theorem cube_to_terminal (h12 : PhysicalTwelve) (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    (u : Fin 5 → ℝ) (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :
    ∃ j : Fin 6270, InBox 96 (component 96 (level96.keptCode j.val)) u :=
  cube_to_terminal_of_coarse coarse_cover h12 h24 h48 h96 u cube hu

run_cmd do
  for n in [``coarse_cover, ``cube_to_terminal] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
