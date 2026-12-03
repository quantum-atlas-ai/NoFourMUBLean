module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows686To687
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows687To688
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows688To689
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows689To690
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows690To691
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows691To692
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows692To693
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows693To694
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows694To695
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows695To696
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows696To697
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch030 : RowRange 686 11 :=
  (join_rows 686 8 3 (join_rows 686 4 4 (join_rows 686 2 2 (join_rows 686 1 1 rows686To687 rows687To688) (join_rows 688 1 1 rows688To689 rows689To690)) (join_rows 690 2 2 (join_rows 690 1 1 rows690To691 rows691To692) (join_rows 692 1 1 rows692To693 rows693To694))) (join_rows 694 2 1 (join_rows 694 1 1 rows694To695 rows695To696) rows696To697))

run_cmd do
  for n in #[``physicalBatch030] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
