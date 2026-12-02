module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows308To310
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows310To312
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows312To314
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows314To316
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows316To318
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows318To320
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows320To322
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows322To324
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows324To326
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows326To328
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows328To330
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows330To332
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch006 : RowRange 308 24 :=
  (join_rows 308 16 8 (join_rows 308 8 8 (join_rows 308 4 4 (join_rows 308 2 2 rows308To310 rows310To312) (join_rows 312 2 2 rows312To314 rows314To316)) (join_rows 316 4 4 (join_rows 316 2 2 rows316To318 rows318To320) (join_rows 320 2 2 rows320To322 rows322To324))) (join_rows 324 4 4 (join_rows 324 2 2 rows324To326 rows326To328) (join_rows 328 2 2 rows328To330 rows330To332)))

run_cmd do
  for n in #[``physicalBatch006] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
