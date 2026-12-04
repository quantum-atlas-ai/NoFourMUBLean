module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows480To481
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows481To482
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows482To483
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows483To484
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows484To485
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows485To486
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows486To487
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows487To488
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows488To489
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows489To490
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows490To491
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows491To492
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows492To493
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows493To494
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch015 : RowRange 480 14 :=
  (join_rows 480 8 6 (join_rows 480 4 4 (join_rows 480 2 2 (join_rows 480 1 1 rows480To481 rows481To482) (join_rows 482 1 1 rows482To483 rows483To484)) (join_rows 484 2 2 (join_rows 484 1 1 rows484To485 rows485To486) (join_rows 486 1 1 rows486To487 rows487To488))) (join_rows 488 4 2 (join_rows 488 2 2 (join_rows 488 1 1 rows488To489 rows489To490) (join_rows 490 1 1 rows490To491 rows491To492)) (join_rows 492 1 1 rows492To493 rows493To494)))

run_cmd do
  for n in #[``physicalBatch015] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
