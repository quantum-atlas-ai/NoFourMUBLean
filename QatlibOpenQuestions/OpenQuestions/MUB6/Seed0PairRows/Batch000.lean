module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows0To42
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows42To59
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows59To72
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows72To83
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows83To93
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows93To102
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows102To110
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows110To117
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows117To124
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch000 : RowRange 0 124 :=
  (join_rows 0 117 7 (join_rows 0 83 34 (join_rows 0 59 24 (join_rows 0 42 17 rows0To42 rows42To59) (join_rows 59 13 11 rows59To72 rows72To83)) (join_rows 83 19 15 (join_rows 83 10 9 rows83To93 rows93To102) (join_rows 102 8 7 rows102To110 rows110To117))) rows117To124)

run_cmd do
  for n in #[``physicalBatch000] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
