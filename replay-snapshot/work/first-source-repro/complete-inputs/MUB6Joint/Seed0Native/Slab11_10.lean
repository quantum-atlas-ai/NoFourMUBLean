import MUB6Joint.FirstArithmetic.Parts.Slab11_10.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

def hints : List ℕ := suffix0

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_11 T2_10 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab11_10
