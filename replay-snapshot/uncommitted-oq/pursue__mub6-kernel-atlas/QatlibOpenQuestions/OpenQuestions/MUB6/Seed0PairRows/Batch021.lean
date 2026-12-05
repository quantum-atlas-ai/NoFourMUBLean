module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows564To565
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows565To566
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows566To567
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows567To568
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows568To569
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows569To570
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows570To571
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows571To572
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows572To573
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows573To574
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows574To575
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows575To576
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows576To577
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows577To578
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch021 : RowRange 564 14 :=
  (join_rows 564 8 6 (join_rows 564 4 4 (join_rows 564 2 2 (join_rows 564 1 1 rows564To565 rows565To566) (join_rows 566 1 1 rows566To567 rows567To568)) (join_rows 568 2 2 (join_rows 568 1 1 rows568To569 rows569To570) (join_rows 570 1 1 rows570To571 rows571To572))) (join_rows 572 4 2 (join_rows 572 2 2 (join_rows 572 1 1 rows572To573 rows573To574) (join_rows 574 1 1 rows574To575 rows575To576)) (join_rows 576 1 1 rows576To577 rows577To578)))

run_cmd do
  for n in #[``physicalBatch021] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
