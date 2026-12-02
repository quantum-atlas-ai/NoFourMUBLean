module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows376To378
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows378To380
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows380To382
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows382To384
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows384To386
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows386To388
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows388To390
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows390To392
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows392To394
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows394To396
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch009 : RowRange 376 20 :=
  (join_rows 376 16 4 (join_rows 376 8 8 (join_rows 376 4 4 (join_rows 376 2 2 rows376To378 rows378To380) (join_rows 380 2 2 rows380To382 rows382To384)) (join_rows 384 4 4 (join_rows 384 2 2 rows384To386 rows386To388) (join_rows 388 2 2 rows388To390 rows390To392))) (join_rows 392 2 2 rows392To394 rows394To396))

run_cmd do
  for n in #[``physicalBatch009] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
