module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows606To607
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows607To608
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows608To609
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows609To610
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows610To611
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows611To612
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows612To613
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows613To614
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows614To615
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows615To616
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows616To617
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows617To618
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows618To619
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows619To620
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch024 : RowRange 606 14 :=
  (join_rows 606 8 6 (join_rows 606 4 4 (join_rows 606 2 2 (join_rows 606 1 1 rows606To607 rows607To608) (join_rows 608 1 1 rows608To609 rows609To610)) (join_rows 610 2 2 (join_rows 610 1 1 rows610To611 rows611To612) (join_rows 612 1 1 rows612To613 rows613To614))) (join_rows 614 4 2 (join_rows 614 2 2 (join_rows 614 1 1 rows614To615 rows615To616) (join_rows 616 1 1 rows616To617 rows617To618)) (join_rows 618 1 1 rows618To619 rows619To620)))

run_cmd do
  for n in #[``physicalBatch024] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
