module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows219To223
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows223To227
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows227To230
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows230To233
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows233To236
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows236To239
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows239To242
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows242To245
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows245To248
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows248To251
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch003 : RowRange 219 32 :=
  (join_rows 219 26 6 (join_rows 219 14 12 (join_rows 219 8 6 (join_rows 219 4 4 rows219To223 rows223To227) (join_rows 227 3 3 rows227To230 rows230To233)) (join_rows 233 6 6 (join_rows 233 3 3 rows233To236 rows236To239) (join_rows 239 3 3 rows239To242 rows242To245))) (join_rows 245 3 3 rows245To248 rows248To251))

run_cmd do
  for n in #[``physicalBatch003] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
