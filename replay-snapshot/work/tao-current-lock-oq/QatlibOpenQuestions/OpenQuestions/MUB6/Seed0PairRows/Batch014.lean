module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows466To467
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows467To468
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows468To469
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows469To470
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows470To471
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows471To472
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows472To473
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows473To474
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows474To475
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows475To476
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows476To477
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows477To478
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows478To479
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows479To480
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch014 : RowRange 466 14 :=
  (join_rows 466 8 6 (join_rows 466 4 4 (join_rows 466 2 2 (join_rows 466 1 1 rows466To467 rows467To468) (join_rows 468 1 1 rows468To469 rows469To470)) (join_rows 470 2 2 (join_rows 470 1 1 rows470To471 rows471To472) (join_rows 472 1 1 rows472To473 rows473To474))) (join_rows 474 4 2 (join_rows 474 2 2 (join_rows 474 1 1 rows474To475 rows475To476) (join_rows 476 1 1 rows476To477 rows477To478)) (join_rows 478 1 1 rows478To479 rows479To480)))

run_cmd do
  for n in #[``physicalBatch014] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
