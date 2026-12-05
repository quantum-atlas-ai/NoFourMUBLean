module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows124To131
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows131To137
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows137To143
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows143To149
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows149To154
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows154To159
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows159To164
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows164To169
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows169To174
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows174To179
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch001 : RowRange 124 55 :=
  (join_rows 124 45 10 (join_rows 124 25 20 (join_rows 124 13 12 (join_rows 124 7 6 rows124To131 rows131To137) (join_rows 137 6 6 rows137To143 rows143To149)) (join_rows 149 10 10 (join_rows 149 5 5 rows149To154 rows154To159) (join_rows 159 5 5 rows159To164 rows164To169))) (join_rows 169 5 5 rows169To174 rows174To179))

run_cmd do
  for n in #[``physicalBatch001] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
