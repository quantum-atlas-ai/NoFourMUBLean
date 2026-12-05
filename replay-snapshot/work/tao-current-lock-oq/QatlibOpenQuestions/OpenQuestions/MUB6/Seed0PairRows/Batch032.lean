module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows709To710
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows710To711
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows711To712
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows712To713
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows713To714
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows714To715
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows715To716
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows716To717
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows717To718
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows718To719
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows719To720
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch032 : RowRange 709 11 :=
  (join_rows 709 8 3 (join_rows 709 4 4 (join_rows 709 2 2 (join_rows 709 1 1 rows709To710 rows710To711) (join_rows 711 1 1 rows711To712 rows712To713)) (join_rows 713 2 2 (join_rows 713 1 1 rows713To714 rows714To715) (join_rows 715 1 1 rows715To716 rows716To717))) (join_rows 717 2 1 (join_rows 717 1 1 rows717To718 rows718To719) rows719To720))

run_cmd do
  for n in #[``physicalBatch032] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
