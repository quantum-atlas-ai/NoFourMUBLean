module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows522To523
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows523To524
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows524To525
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows525To526
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows526To527
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows527To528
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows528To529
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows529To530
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows530To531
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows531To532
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows532To533
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows533To534
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows534To535
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows535To536
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch018 : RowRange 522 14 :=
  (join_rows 522 8 6 (join_rows 522 4 4 (join_rows 522 2 2 (join_rows 522 1 1 rows522To523 rows523To524) (join_rows 524 1 1 rows524To525 rows525To526)) (join_rows 526 2 2 (join_rows 526 1 1 rows526To527 rows527To528) (join_rows 528 1 1 rows528To529 rows529To530))) (join_rows 530 4 2 (join_rows 530 2 2 (join_rows 530 1 1 rows530To531 rows531To532) (join_rows 532 1 1 rows532To533 rows533To534)) (join_rows 534 1 1 rows534To535 rows535To536)))

run_cmd do
  for n in #[``physicalBatch018] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
