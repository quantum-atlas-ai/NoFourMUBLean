module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows251To254
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows254To257
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows257To260
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows260To263
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows263To266
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows266To269
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows269To272
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows272To275
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows275To278
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows278To281
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch004 : RowRange 251 30 :=
  (join_rows 251 24 6 (join_rows 251 12 12 (join_rows 251 6 6 (join_rows 251 3 3 rows251To254 rows254To257) (join_rows 257 3 3 rows257To260 rows260To263)) (join_rows 263 6 6 (join_rows 263 3 3 rows263To266 rows266To269) (join_rows 269 3 3 rows269To272 rows272To275))) (join_rows 275 3 3 rows275To278 rows278To281))

run_cmd do
  for n in #[``physicalBatch004] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
