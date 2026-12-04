module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameNorm
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open Matrix QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

example (v : Fin 21→ℝ) :
    Real.sqrt (∑ p : Fin 6 × Fin 6, ((frame*ᵥv) p)^2) ≤
      (frameBound:ℝ)*Real.sqrt (∑ i, (v i)^2) := frame_operator_bound v

run_cmd
  for n in #[``bindingX,``frame_int,``gram_entry_close,``frame_energy,``frame_operator_bound] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the entire frozen normal frame {n}"
#print axioms frame_operator_bound
