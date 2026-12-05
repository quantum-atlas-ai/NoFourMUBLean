module

import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStoredJacobianFirst
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalGramData
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6.SeedAtlas
open Matrix StoredJacobian StoredJacobian.Seed0 NormalGram

example (i : K) (j : N) :
    HasDerivAt (gramCurve (lift stored) i (fun k =>
      NormalBasis.normalColumn j (rows (rowIndex i)).1 k -
      NormalBasis.normalColumn j (rows (rowIndex i)).2 k))
      (frozenJac (lift stored) i j) 0 := gramCurve_frozen _ i j

example : let a := frozenJac (lift stored); ((aᵀ*a)⁻¹*aᵀ)*a=1 := first_stored_normal_gram.2.2

run_cmd
  for n in #[``NormalGram.Seed0.enclosed_gram,``Short.sound,``gramCurve_frozen,``first_normal_gram,``first_stored_normal_gram] do
    for ax in (← Lean.collectAxioms n) do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in the stored normal Gram proof {n}"
#print axioms first_normal_gram
