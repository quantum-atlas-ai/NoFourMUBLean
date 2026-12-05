module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows416To418
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows418To420
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows420To422
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows422To424
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows424To426
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows426To428
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows428To430
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows430To432
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows432To434
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch011 : RowRange 416 18 :=
  (join_rows 416 16 2 (join_rows 416 8 8 (join_rows 416 4 4 (join_rows 416 2 2 rows416To418 rows418To420) (join_rows 420 2 2 rows420To422 rows422To424)) (join_rows 424 4 4 (join_rows 424 2 2 rows424To426 rows426To428) (join_rows 428 2 2 rows428To430 rows430To432))) rows432To434)

run_cmd do
  for n in #[``physicalBatch011] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
