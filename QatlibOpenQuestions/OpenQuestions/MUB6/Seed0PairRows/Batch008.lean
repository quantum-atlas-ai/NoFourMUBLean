module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows354To356
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows356To358
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows358To360
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows360To362
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows362To364
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows364To366
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows366To368
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows368To370
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows370To372
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows372To374
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows374To376
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch008 : RowRange 354 22 :=
  (join_rows 354 16 6 (join_rows 354 8 8 (join_rows 354 4 4 (join_rows 354 2 2 rows354To356 rows356To358) (join_rows 358 2 2 rows358To360 rows360To362)) (join_rows 362 4 4 (join_rows 362 2 2 rows362To364 rows364To366) (join_rows 366 2 2 rows366To368 rows368To370))) (join_rows 370 4 2 (join_rows 370 2 2 rows370To372 rows372To374) rows374To376))

run_cmd do
  for n in #[``physicalBatch008] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
