module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch000
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch001
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch002
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch003
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch004
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch005
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch006
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch007
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch008
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch009
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch010
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch011
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch012
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch013
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch014
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch015
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch016
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch017
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch018
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch019
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch020
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch021
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch022
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch023
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch024
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch025
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch026
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch027
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch028
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch029
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch030
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch031
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch032
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch033
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0PairRows.Batch034
import Lean.Util.CollectAxioms

/-! Fixed original seed-0 physical rows.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support

theorem all_rows : RowRange 0 741 :=
  (join_rows 0 709 32 (join_rows 0 494 215 (join_rows 0 354 140 (join_rows 0 251 103 (join_rows 0 179 72 (join_rows 0 124 55 physicalBatch000 physicalBatch001) (join_rows 179 40 32 physicalBatch002 physicalBatch003)) (join_rows 251 57 46 (join_rows 251 30 27 physicalBatch004 physicalBatch005) (join_rows 308 24 22 physicalBatch006 physicalBatch007))) (join_rows 354 80 60 (join_rows 354 42 38 (join_rows 354 22 20 physicalBatch008 physicalBatch009) (join_rows 396 20 18 physicalBatch010 physicalBatch011)) (join_rows 434 32 28 (join_rows 434 18 14 physicalBatch012 physicalBatch013) (join_rows 466 14 14 physicalBatch014 physicalBatch015)))) (join_rows 494 112 103 (join_rows 494 56 56 (join_rows 494 28 28 (join_rows 494 14 14 physicalBatch016 physicalBatch017) (join_rows 522 14 14 physicalBatch018 physicalBatch019)) (join_rows 550 28 28 (join_rows 550 14 14 physicalBatch020 physicalBatch021) (join_rows 578 14 14 physicalBatch022 physicalBatch023))) (join_rows 606 56 47 (join_rows 606 28 28 (join_rows 606 14 14 physicalBatch024 physicalBatch025) (join_rows 634 14 14 physicalBatch026 physicalBatch027)) (join_rows 662 24 23 (join_rows 662 13 11 physicalBatch028 physicalBatch029) (join_rows 686 11 12 physicalBatch030 physicalBatch031))))) (join_rows 709 21 11 (join_rows 709 11 10 physicalBatch032 physicalBatch033) physicalBatch034))

theorem all_actual_pairs (a b : Fin 741) : labelsPhysical a b :=
  labels_of_complete_range all_rows a b

run_cmd do
  for n in #[``all_rows, ``all_actual_pairs] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.Seed0Support
