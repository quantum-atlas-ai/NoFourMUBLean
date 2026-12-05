module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows434To436
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows436To438
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows438To440
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows440To442
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows442To444
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows444To446
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows446To448
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows448To450
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows450To451
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows451To452
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch012 : RowRange 434 18 :=
  (join_rows 434 16 2 (join_rows 434 8 8 (join_rows 434 4 4 (join_rows 434 2 2 rows434To436 rows436To438) (join_rows 438 2 2 rows438To440 rows440To442)) (join_rows 442 4 4 (join_rows 442 2 2 rows442To444 rows444To446) (join_rows 446 2 2 rows446To448 rows448To450))) (join_rows 450 1 1 rows450To451 rows451To452))

run_cmd do
  for n in #[``physicalBatch012] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
