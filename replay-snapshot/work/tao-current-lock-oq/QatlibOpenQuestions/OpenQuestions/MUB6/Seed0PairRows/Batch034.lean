module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows730To731
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows731To732
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows732To733
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows733To734
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows734To735
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows735To736
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows736To737
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows737To738
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows738To739
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows739To740
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows740To741
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch034 : RowRange 730 11 :=
  (join_rows 730 8 3 (join_rows 730 4 4 (join_rows 730 2 2 (join_rows 730 1 1 rows730To731 rows731To732) (join_rows 732 1 1 rows732To733 rows733To734)) (join_rows 734 2 2 (join_rows 734 1 1 rows734To735 rows735To736) (join_rows 736 1 1 rows736To737 rows737To738))) (join_rows 738 2 1 (join_rows 738 1 1 rows738To739 rows739To740) rows740To741))

run_cmd do
  for n in #[``physicalBatch034] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
