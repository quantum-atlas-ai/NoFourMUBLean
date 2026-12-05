module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasis
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

example (i : Fin 4) (k : Fin 21) :
    dephase (normalColumn k) (seedCell i).1 (seedCell i).2 = 0 := normal_seed_zero i k

example : (Matrix.of (fun i k : Fin 21 => dephase (normalColumn k) (freeCell i).1 (freeCell i).2)).det ≠ 0 :=
  normal_free_det_ne_zero

run_cmd
  for n in #[``coordinates_exhaust,``dephase_horizontal,``seed_columns,``frozen_det_ne_zero,``normal_seed_zero,``normal_free_det_ne_zero] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the actual frozen basis {n}"
#print axioms normal_free_det_ne_zero
