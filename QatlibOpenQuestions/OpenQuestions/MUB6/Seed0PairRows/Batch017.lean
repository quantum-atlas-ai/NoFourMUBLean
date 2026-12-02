module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows508To509
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows509To510
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows510To511
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows511To512
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows512To513
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows513To514
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows514To515
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows515To516
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows516To517
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows517To518
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows518To519
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows519To520
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows520To521
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Rows521To522
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem physicalBatch017 : RowRange 508 14 :=
  (join_rows 508 8 6 (join_rows 508 4 4 (join_rows 508 2 2 (join_rows 508 1 1 rows508To509 rows509To510) (join_rows 510 1 1 rows510To511 rows511To512)) (join_rows 512 2 2 (join_rows 512 1 1 rows512To513 rows513To514) (join_rows 514 1 1 rows514To515 rows515To516))) (join_rows 516 4 2 (join_rows 516 2 2 (join_rows 516 1 1 rows516To517 rows517To518) (join_rows 518 1 1 rows518To519 rows519To520)) (join_rows 520 1 1 rows520To521 rows521To522)))

run_cmd do
  for n in #[``physicalBatch017] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
