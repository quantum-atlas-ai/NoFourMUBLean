module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows452To453
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows453To454
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows454To455
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows455To456
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows456To457
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows457To458
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows458To459
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows459To460
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows460To461
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows461To462
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows462To463
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows463To464
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows464To465
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows465To466
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch013 : RowRange 452 14 :=
  (join_rows 452 8 6 (join_rows 452 4 4 (join_rows 452 2 2 (join_rows 452 1 1 rows452To453 rows453To454) (join_rows 454 1 1 rows454To455 rows455To456)) (join_rows 456 2 2 (join_rows 456 1 1 rows456To457 rows457To458) (join_rows 458 1 1 rows458To459 rows459To460))) (join_rows 460 4 2 (join_rows 460 2 2 (join_rows 460 1 1 rows460To461 rows461To462) (join_rows 462 1 1 rows462To463 rows463To464)) (join_rows 464 1 1 rows464To465 rows465To466)))

run_cmd do
  for n in #[``physicalBatch013] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
