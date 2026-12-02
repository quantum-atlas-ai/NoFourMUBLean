module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows332To334
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows334To336
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows336To338
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows338To340
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows340To342
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows342To344
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows344To346
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows346To348
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows348To350
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows350To352
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows352To354
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch007 : RowRange 332 22 :=
  (join_rows 332 16 6 (join_rows 332 8 8 (join_rows 332 4 4 (join_rows 332 2 2 rows332To334 rows334To336) (join_rows 336 2 2 rows336To338 rows338To340)) (join_rows 340 4 4 (join_rows 340 2 2 rows340To342 rows342To344) (join_rows 344 2 2 rows344To346 rows346To348))) (join_rows 348 4 2 (join_rows 348 2 2 rows348To350 rows350To352) rows352To354))

run_cmd do
  for n in #[``physicalBatch007] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
