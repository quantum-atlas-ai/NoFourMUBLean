import NoFourMUBs.SeedAtlas.Cert
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2

/-- An exclusion for a representative transfers to any Hadamard matched to the same strict seed. -/
theorem excludes_of_rep {p : Seed} {o : ℤˣ} {K H : Mat6} (strict : 0 < seedR p)
    (had : Hadamard6.IsHadamard K) (rep : RepO o p H) (matched : MatchedO o p K)
    (exclude : ¬ QuartetEdge H) : ¬ QuartetEdge K := by
  have equivalent : Equivalent K H := rep.equivalent_of_matched strict had matched
  exact fun quartet => exclude (quartetEdge_of_equivalent equivalent quartet)

#print axioms excludes_of_rep
run_cmd do
  for ax in ← Lean.collectAxioms ``excludes_of_rep do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier
