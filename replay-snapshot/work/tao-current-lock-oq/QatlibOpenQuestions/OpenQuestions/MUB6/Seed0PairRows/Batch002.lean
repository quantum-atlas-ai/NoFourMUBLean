module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows179To183
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows183To187
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows187To191
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows191To195
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows195To199
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows199To203
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows203To207
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows207To211
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows211To215
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows215To219
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch002 : RowRange 179 40 :=
  (join_rows 179 32 8 (join_rows 179 16 16 (join_rows 179 8 8 (join_rows 179 4 4 rows179To183 rows183To187) (join_rows 187 4 4 rows187To191 rows191To195)) (join_rows 195 8 8 (join_rows 195 4 4 rows195To199 rows199To203) (join_rows 203 4 4 rows203To207 rows207To211))) (join_rows 211 4 4 rows211To215 rows215To219))

run_cmd do
  for n in #[``physicalBatch002] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
