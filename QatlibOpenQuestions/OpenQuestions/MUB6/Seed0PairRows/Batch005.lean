module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows281To284
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows284To287
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows287To290
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows290To293
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows293To296
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows296To299
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows299To302
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows302To304
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows304To306
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows306To308
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch005 : RowRange 281 27 :=
  (join_rows 281 23 4 (join_rows 281 12 11 (join_rows 281 6 6 (join_rows 281 3 3 rows281To284 rows284To287) (join_rows 287 3 3 rows287To290 rows290To293)) (join_rows 293 6 5 (join_rows 293 3 3 rows293To296 rows296To299) (join_rows 299 3 2 rows299To302 rows302To304))) (join_rows 304 2 2 rows304To306 rows306To308))

run_cmd do
  for n in #[``physicalBatch005] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
