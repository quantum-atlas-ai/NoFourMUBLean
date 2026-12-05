import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows720To721
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows721To722
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows722To723
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows723To724
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows724To725
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows725To726
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows726To727
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows727To728
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows728To729
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows729To730
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch033 : RowRange 720 10 :=
  (join_rows 720 8 2 (join_rows 720 4 4 (join_rows 720 2 2 (join_rows 720 1 1 rows720To721 rows721To722) (join_rows 722 1 1 rows722To723 rows723To724)) (join_rows 724 2 2 (join_rows 724 1 1 rows724To725 rows725To726) (join_rows 726 1 1 rows726To727 rows727To728))) (join_rows 728 1 1 rows728To729 rows729To730))

run_cmd do
  for n in #[``physicalBatch033] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
