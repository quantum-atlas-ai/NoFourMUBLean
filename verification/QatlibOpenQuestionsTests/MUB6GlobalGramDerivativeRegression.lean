module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation

/-- The actual four smooth directions and all fifteen complex overlaps use the release's
squared Euclidean normalization, including both real and imaginary parts once. -/
example (q v w t : Phase) :
    (∑ p, ‖trilinear (fun p k => -Complex.I*phasor q p k) v w t p‖^2) ≤ 24*energy v*energy w*energy t :=
  gram_d3_bound q v w t

run_cmd
  for n in #[``sum_pair_energy,``d2_gram,``d3_gram,``gram_d2_bound,``gram_d3_bound,``output_energy,``gram_d2_norm,``gram_d3_norm] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the global Gram derivative {n}"
#print axioms gram_d3_bound
