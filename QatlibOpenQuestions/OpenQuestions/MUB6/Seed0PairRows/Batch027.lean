module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows648To649
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows649To650
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows650To651
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows651To652
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows652To653
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows653To654
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows654To655
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows655To656
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows656To657
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows657To658
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows658To659
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows659To660
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows660To661
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows661To662
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch027 : RowRange 648 14 :=
  (join_rows 648 8 6 (join_rows 648 4 4 (join_rows 648 2 2 (join_rows 648 1 1 rows648To649 rows649To650) (join_rows 650 1 1 rows650To651 rows651To652)) (join_rows 652 2 2 (join_rows 652 1 1 rows652To653 rows653To654) (join_rows 654 1 1 rows654To655 rows655To656))) (join_rows 656 4 2 (join_rows 656 2 2 (join_rows 656 1 1 rows656To657 rows657To658) (join_rows 658 1 1 rows658To659 rows659To660)) (join_rows 660 1 1 rows660To661 rows661To662)))

run_cmd do
  for n in #[``physicalBatch027] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
