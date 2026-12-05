module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12FullPhysical
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoUnbiasedTerminal
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All24
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All48
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All96
import Lean.Util.CollectAxioms

/-!
# Every unbiased Tao phase vector lies in a specific one of the 6,270 actual terminal boxes

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

theorem terminal_original_cover (u : Fin 5 → ℝ)
    (cube : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hu : UnbiasedPhases u) :
    ∃ j : Fin 6270, InBox 96 (component 96 (level96.keptCode j.val)) u :=
  cube_to_terminal TaoM12.all_originals_physical All24.physical All48.physical All96.physical u cube hu

theorem terminal_flat_vector (w : Fin 6 → ℂ) (flat : ∀ i, ‖w i‖ = 1) (hu : ColumnUnbiased w) :
    ∃ j : Fin 6270, ∃ u : Fin 5 → ℝ, InBox 96 (component 96 (level96.keptCode j.val)) u ∧
      (∀ i : Fin 5, w i.succ = w 0 * TaoLinearEdge.phasor (u i)) :=
  vector_to_terminal TaoM12.all_originals_physical All24.physical All48.physical All96.physical w flat hu

run_cmd do
  for a in ← Lean.collectAxioms ``terminal_flat_vector do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end QatlibOpenQuestions.MUB6.TaoRefined
