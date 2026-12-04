module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows634To635
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows635To636
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows636To637
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows637To638
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows638To639
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows639To640
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows640To641
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows641To642
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows642To643
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows643To644
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows644To645
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows645To646
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows646To647
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows647To648
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch026 : RowRange 634 14 :=
  (join_rows 634 8 6 (join_rows 634 4 4 (join_rows 634 2 2 (join_rows 634 1 1 rows634To635 rows635To636) (join_rows 636 1 1 rows636To637 rows637To638)) (join_rows 638 2 2 (join_rows 638 1 1 rows638To639 rows639To640) (join_rows 640 1 1 rows640To641 rows641To642))) (join_rows 642 4 2 (join_rows 642 2 2 (join_rows 642 1 1 rows642To643 rows643To644) (join_rows 644 1 1 rows644To645 rows645To646)) (join_rows 646 1 1 rows646To647 rows647To648)))

run_cmd do
  for n in #[``physicalBatch026] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
