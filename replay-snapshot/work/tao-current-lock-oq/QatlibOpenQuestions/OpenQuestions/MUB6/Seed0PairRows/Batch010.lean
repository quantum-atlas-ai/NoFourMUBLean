module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows396To398
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows398To400
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows400To402
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows402To404
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows404To406
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows406To408
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows408To410
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows410To412
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows412To414
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows414To416
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch010 : RowRange 396 20 :=
  (join_rows 396 16 4 (join_rows 396 8 8 (join_rows 396 4 4 (join_rows 396 2 2 rows396To398 rows398To400) (join_rows 400 2 2 rows400To402 rows402To404)) (join_rows 404 4 4 (join_rows 404 2 2 rows404To406 rows406To408) (join_rows 408 2 2 rows408To410 rows410To412))) (join_rows 412 2 2 rows412To414 rows414To416))

run_cmd do
  for n in #[``physicalBatch010] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
