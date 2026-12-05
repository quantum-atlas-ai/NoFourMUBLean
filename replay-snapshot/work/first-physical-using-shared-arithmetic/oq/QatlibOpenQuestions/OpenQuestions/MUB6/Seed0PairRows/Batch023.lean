import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows592To593
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows593To594
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows594To595
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows595To596
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows596To597
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows597To598
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows598To599
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows599To600
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows600To601
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows601To602
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows602To603
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows603To604
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows604To605
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows605To606
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch023 : RowRange 592 14 :=
  (join_rows 592 8 6 (join_rows 592 4 4 (join_rows 592 2 2 (join_rows 592 1 1 rows592To593 rows593To594) (join_rows 594 1 1 rows594To595 rows595To596)) (join_rows 596 2 2 (join_rows 596 1 1 rows596To597 rows597To598) (join_rows 598 1 1 rows598To599 rows599To600))) (join_rows 600 4 2 (join_rows 600 2 2 (join_rows 600 1 1 rows600To601 rows601To602) (join_rows 602 1 1 rows602To603 rows603To604)) (join_rows 604 1 1 rows604To605 rows605To606)))

run_cmd do
  for n in #[``physicalBatch023] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
