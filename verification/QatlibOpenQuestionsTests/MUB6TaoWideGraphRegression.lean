module

import QatlibOpenQuestions.OpenQuestions.MUB6.TaoWideGraph
import Lean.Util.CollectAxioms

/-! # Numerical pair checks on both sides of the Tao 13/10 cutoff. -/

open QatlibOpenQuestions.MUB6.TaoWideGraph

example : pairSum 86 46 = (112195801, -65155375) := by decide +kernel
example : Threshold 86 46 := by decide +kernel
example : pairSum 105 4 = (-121543080, 46185298) := by decide +kernel
example : ¬ Threshold 105 4 := by decide +kernel

example (f : Fin 6 → Fin 155) : ¬ ∀ i j, i ≠ j → Threshold (f i) (f j) :=
  no_six_threshold_any f

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``centre_lt, ``basis_sum_re, ``basis_sum_im, ``adjacent_iff,
      ``independent, ``covered, ``no_six_bits, ``threshold_irrefl, ``no_six_threshold_any] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ permitted do throwError "{n} uses {a}"
