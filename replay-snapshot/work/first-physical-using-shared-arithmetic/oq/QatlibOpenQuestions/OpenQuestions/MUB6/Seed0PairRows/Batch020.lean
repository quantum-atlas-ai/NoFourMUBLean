import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows550To551
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows551To552
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows552To553
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows553To554
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows554To555
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows555To556
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows556To557
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows557To558
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows558To559
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows559To560
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows560To561
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows561To562
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows562To563
import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows563To564
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch020 : RowRange 550 14 :=
  (join_rows 550 8 6 (join_rows 550 4 4 (join_rows 550 2 2 (join_rows 550 1 1 rows550To551 rows551To552) (join_rows 552 1 1 rows552To553 rows553To554)) (join_rows 554 2 2 (join_rows 554 1 1 rows554To555 rows555To556) (join_rows 556 1 1 rows556To557 rows557To558))) (join_rows 558 4 2 (join_rows 558 2 2 (join_rows 558 1 1 rows558To559 rows559To560) (join_rows 560 1 1 rows560To561 rows561To562)) (join_rows 562 1 1 rows562To563 rows563To564)))

run_cmd do
  for n in #[``physicalBatch020] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
