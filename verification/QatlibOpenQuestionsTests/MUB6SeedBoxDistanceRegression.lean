import QatlibOpenQuestions.OpenQuestions.MUB6.SeedBoxDistance
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! The strict nine-coordinate consumer used by the 112-grid distance test. -/

namespace QatlibOpenQuestionsTests

open scoped BigOperators
open Qatlib.MUB.SeedBox

example (u v q : Fin 9 → ℝ) (k : Fin 9 → ℤ)
    (hk : ∀ j, (k j : ℝ) = 112 * (u j - v j))
    (hq : ∀ j, |112 * (q j - u j)| ≤ 1 / 2)
    (hc : boxCert k = true) :
    ∑ j, (q j - v j) ^ 2 < (0.032 : ℝ) ^ 2 :=
  boxCert_sound u v q k hk hq hc

open Lean in
run_cmd do
  for target in #[``boxCert_sound, ``box_bound_sound, ``coord_bound] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end QatlibOpenQuestionsTests
