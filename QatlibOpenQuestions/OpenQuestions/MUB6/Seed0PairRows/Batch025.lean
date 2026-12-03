module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows620To621
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows621To622
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows622To623
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows623To624
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows624To625
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows625To626
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows626To627
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows627To628
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows628To629
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows629To630
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows630To631
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows631To632
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows632To633
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows633To634
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch025 : RowRange 620 14 :=
  (join_rows 620 8 6 (join_rows 620 4 4 (join_rows 620 2 2 (join_rows 620 1 1 rows620To621 rows621To622) (join_rows 622 1 1 rows622To623 rows623To624)) (join_rows 624 2 2 (join_rows 624 1 1 rows624To625 rows625To626) (join_rows 626 1 1 rows626To627 rows627To628))) (join_rows 628 4 2 (join_rows 628 2 2 (join_rows 628 1 1 rows628To629 rows629To630) (join_rows 630 1 1 rows630To631 rows631To632)) (join_rows 632 1 1 rows632To633 rows633To634)))

run_cmd do
  for n in #[``physicalBatch025] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
