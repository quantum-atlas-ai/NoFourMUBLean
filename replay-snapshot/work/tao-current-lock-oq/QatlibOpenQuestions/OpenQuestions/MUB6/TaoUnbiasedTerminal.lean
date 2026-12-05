module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementEntry
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoFlatPhases
import Lean.Util.CollectAxioms

/-!
# Arbitrary flat vectors unbiased to the Tao columns and the genuine terminal list

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined

open TaoLinearEdge
open QatlibDev.OpenQuestions.MUB6.TaoGram

/-- Every actual unnormalized flat unbiased vector, including arbitrary global phase, is represented
    in a particular one of the 6,270 M=96 terminal boxes when the finite level certificates hold. -/
theorem vector_to_terminal (h12 : PhysicalTwelve) (h24 : PhysicalClassification level24)
    (h48 : PhysicalClassification level48) (h96 : PhysicalClassification level96)
    (w : Fin 6 → ℂ) (flat : ∀ i, ‖w i‖ = 1) (ub : ColumnUnbiased w) :
    ∃ j : Fin 6270, ∃ u : Fin 5 → ℝ, InBox 96 (component 96 (level96.keptCode j.val)) u ∧
      (∀ i : Fin 5, w i.succ = w 0 * phasor (u i)) := by
  obtain ⟨u, cube, hu, coords⟩ := phases_of_vector w flat ub
  obtain ⟨j, hj⟩ := cube_to_terminal h12 h24 h48 h96 u cube hu
  exact ⟨j, u, hj, coords⟩

run_cmd do
  for n in [``phases_of_vector, ``vector_to_terminal] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
