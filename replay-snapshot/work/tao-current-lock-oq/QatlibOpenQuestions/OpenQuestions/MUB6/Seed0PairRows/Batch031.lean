module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows697To698
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows698To699
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows699To700
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows700To701
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows701To702
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows702To703
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows703To704
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows704To705
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows705To706
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows706To707
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows707To708
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows708To709
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch031 : RowRange 697 12 :=
  (join_rows 697 8 4 (join_rows 697 4 4 (join_rows 697 2 2 (join_rows 697 1 1 rows697To698 rows698To699) (join_rows 699 1 1 rows699To700 rows700To701)) (join_rows 701 2 2 (join_rows 701 1 1 rows701To702 rows702To703) (join_rows 703 1 1 rows703To704 rows704To705))) (join_rows 705 2 2 (join_rows 705 1 1 rows705To706 rows706To707) (join_rows 707 1 1 rows707To708 rows708To709)))

run_cmd do
  for n in #[``physicalBatch031] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
