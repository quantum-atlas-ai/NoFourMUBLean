module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows675To676
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows676To677
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows677To678
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows678To679
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows679To680
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows680To681
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows681To682
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows682To683
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows683To684
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows684To685
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows685To686
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch029 : RowRange 675 11 :=
  (join_rows 675 8 3 (join_rows 675 4 4 (join_rows 675 2 2 (join_rows 675 1 1 rows675To676 rows676To677) (join_rows 677 1 1 rows677To678 rows678To679)) (join_rows 679 2 2 (join_rows 679 1 1 rows679To680 rows680To681) (join_rows 681 1 1 rows681To682 rows682To683))) (join_rows 683 2 1 (join_rows 683 1 1 rows683To684 rows684To685) rows685To686))

run_cmd do
  for n in #[``physicalBatch029] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
