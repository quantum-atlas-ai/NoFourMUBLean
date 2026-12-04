module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows536To537
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows537To538
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows538To539
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows539To540
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows540To541
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows541To542
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows542To543
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows543To544
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows544To545
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows545To546
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows546To547
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows547To548
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows548To549
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows549To550
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch019 : RowRange 536 14 :=
  (join_rows 536 8 6 (join_rows 536 4 4 (join_rows 536 2 2 (join_rows 536 1 1 rows536To537 rows537To538) (join_rows 538 1 1 rows538To539 rows539To540)) (join_rows 540 2 2 (join_rows 540 1 1 rows540To541 rows541To542) (join_rows 542 1 1 rows542To543 rows543To544))) (join_rows 544 4 2 (join_rows 544 2 2 (join_rows 544 1 1 rows544To545 rows545To546) (join_rows 546 1 1 rows546To547 rows547To548)) (join_rows 548 1 1 rows548To549 rows549To550)))

run_cmd do
  for n in #[``physicalBatch019] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
