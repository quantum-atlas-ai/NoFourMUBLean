module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows494To495
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows495To496
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows496To497
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows497To498
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows498To499
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows499To500
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows500To501
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows501To502
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows502To503
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows503To504
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows504To505
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows505To506
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows506To507
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows507To508
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch016 : RowRange 494 14 :=
  (join_rows 494 8 6 (join_rows 494 4 4 (join_rows 494 2 2 (join_rows 494 1 1 rows494To495 rows495To496) (join_rows 496 1 1 rows496To497 rows497To498)) (join_rows 498 2 2 (join_rows 498 1 1 rows498To499 rows499To500) (join_rows 500 1 1 rows500To501 rows501To502))) (join_rows 502 4 2 (join_rows 502 2 2 (join_rows 502 1 1 rows502To503 rows503To504) (join_rows 504 1 1 rows504To505 rows505To506)) (join_rows 506 1 1 rows506To507 rows507To508)))

run_cmd do
  for n in #[``physicalBatch016] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
