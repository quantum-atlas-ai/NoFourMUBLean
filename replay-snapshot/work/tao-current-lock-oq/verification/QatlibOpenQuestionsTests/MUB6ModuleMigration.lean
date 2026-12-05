module

import QatlibOpenQuestions.OpenQuestions.MUB6.BasisColumnsBridge
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAnchorOriginData
import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectAllChecks

/-! Ordinary module imports can use declarations and unfold definitions re-exported by MUB6. -/

namespace QatlibOpenQuestionsTests.MUB6ModuleMigration

open QatlibDev.OpenQuestions.MUB6

example (a b : Basis6) :
    BasisUnbiased a b =
      (∀ i j : Fin 6, Complex.normSq (inner ℂ (a i) (b j)) = (1 / 6 : ℝ)) :=
  rfl

open Qatlib.MUB6Phase.Exact in
example (a : Fin 48) : RowPass a :=
  all_rows a

open Qatlib.MUB.FourierAnchorOrigin.Data in
example (i : Fin 31) : twiceRealCoefficients (residualWeights.get i) = (0, 0) :=
  all_31_residuals_vanish i

end QatlibOpenQuestionsTests.MUB6ModuleMigration
