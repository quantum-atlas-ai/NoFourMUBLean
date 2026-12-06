module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch00
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch05
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch10
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch15
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch20
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedTwoRawCubicBatch25
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
theorem all_round : ∀ (i : Fin 30) (j : Fin 64), roundCheck i j = true := by
  intro i j
  fin_cases i
  · exact round00 0 j
  · exact round00 1 j
  · exact round00 2 j
  · exact round00 3 j
  · exact round00 4 j
  · exact round05 0 j
  · exact round05 1 j
  · exact round05 2 j
  · exact round05 3 j
  · exact round05 4 j
  · exact round10 0 j
  · exact round10 1 j
  · exact round10 2 j
  · exact round10 3 j
  · exact round10 4 j
  · exact round15 0 j
  · exact round15 1 j
  · exact round15 2 j
  · exact round15 3 j
  · exact round15 4 j
  · exact round20 0 j
  · exact round20 1 j
  · exact round20 2 j
  · exact round20 3 j
  · exact round20 4 j
  · exact round25 0 j
  · exact round25 1 j
  · exact round25 2 j
  · exact round25 3 j
  · exact round25 4 j
theorem all_gram : ∀ (i : Fin 30) (j : Fin 30), gramCheck i j = true := by
  intro i j
  fin_cases i
  · exact gram00 0 j
  · exact gram00 1 j
  · exact gram00 2 j
  · exact gram00 3 j
  · exact gram00 4 j
  · exact gram05 0 j
  · exact gram05 1 j
  · exact gram05 2 j
  · exact gram05 3 j
  · exact gram05 4 j
  · exact gram10 0 j
  · exact gram10 1 j
  · exact gram10 2 j
  · exact gram10 3 j
  · exact gram10 4 j
  · exact gram15 0 j
  · exact gram15 1 j
  · exact gram15 2 j
  · exact gram15 3 j
  · exact gram15 4 j
  · exact gram20 0 j
  · exact gram20 1 j
  · exact gram20 2 j
  · exact gram20 3 j
  · exact gram20 4 j
  · exact gram25 0 j
  · exact gram25 1 j
  · exact gram25 2 j
  · exact gram25 3 j
  · exact gram25 4 j
#print axioms all_round
#print axioms all_gram
run_cmd do
  for n in [``all_round,``all_gram] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.FirstHessian.Seed2.CubicData
