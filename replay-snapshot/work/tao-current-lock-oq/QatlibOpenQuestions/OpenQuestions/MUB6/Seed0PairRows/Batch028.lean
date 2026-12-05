module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows662To663
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows663To664
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows664To665
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows665To666
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows666To667
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows667To668
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows668To669
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows669To670
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows670To671
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows671To672
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows672To673
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows673To674
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows674To675
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch028 : RowRange 662 13 :=
  (join_rows 662 8 5 (join_rows 662 4 4 (join_rows 662 2 2 (join_rows 662 1 1 rows662To663 rows663To664) (join_rows 664 1 1 rows664To665 rows665To666)) (join_rows 666 2 2 (join_rows 666 1 1 rows666To667 rows667To668) (join_rows 668 1 1 rows668To669 rows669To670))) (join_rows 670 4 1 (join_rows 670 2 2 (join_rows 670 1 1 rows670To671 rows671To672) (join_rows 672 1 1 rows672To673 rows673To674)) rows674To675))

run_cmd do
  for n in #[``physicalBatch028] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
