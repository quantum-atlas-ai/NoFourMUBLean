module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows578To579
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows579To580
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows580To581
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows581To582
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows582To583
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows583To584
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows584To585
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows585To586
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows586To587
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows587To588
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows588To589
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows589To590
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows590To591
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows591To592
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch022 : RowRange 578 14 :=
  (join_rows 578 8 6 (join_rows 578 4 4 (join_rows 578 2 2 (join_rows 578 1 1 rows578To579 rows579To580) (join_rows 580 1 1 rows580To581 rows581To582)) (join_rows 582 2 2 (join_rows 582 1 1 rows582To583 rows583To584) (join_rows 584 1 1 rows584To585 rows585To586))) (join_rows 586 4 2 (join_rows 586 2 2 (join_rows 586 1 1 rows586To587 rows587To588) (join_rows 588 1 1 rows588To589 rows589To590)) (join_rows 590 1 1 rows590To591 rows591To592)))

run_cmd do
  for n in #[``physicalBatch022] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
