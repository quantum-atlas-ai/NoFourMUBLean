import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2346
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusRowsMixed2346

abbrev columns : Nat := FrobeniusRowDataMixed2346.columns
abbrev scale : Int := FrobeniusRowDataMixed2346.scale
abbrev midpointData : Array (Array Int) := FrobeniusRowDataMixed2346.midpointData
abbrev widthData : Array (Array Int) := FrobeniusRowDataMixed2346.widthData
abbrev entry : Array (Array Int) → Nat → Nat → Int := FrobeniusRowDataMixed2346.entry
abbrev rowWeights : Array Int → Array Int → Int := FrobeniusRowDataMixed2346.rowWeights
abbrev rowMass : Nat → Int := FrobeniusRowDataMixed2346.rowMass
abbrev mass : Int := FrobeniusRowDataMixed2346.mass


/-- Assemble the exact norm check from the independently checked rows. -/
theorem checked : mass * (65536 : Int)^2 ≤ (scale*1387377)^2 := FrobeniusSplitRowsMixed2346.checked

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusRowsMixed2346
