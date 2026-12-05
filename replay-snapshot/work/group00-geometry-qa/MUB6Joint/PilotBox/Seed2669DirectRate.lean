import MUB6Joint.PilotBox.QuadraticScalars
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group02
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Seed2669DirectRate
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def r : ℚ := (1080863910568919/72057594037927936)
private def z : ℚ := (1285959/65536)
private def tau : ℚ := (437/524288)
private def x : ℚ := 1 + 1/10^10
private def q : ℚ := x*z
private def speed : ℚ := 1 + 1/10^8 + r*q

/-- Use the independently checked projection cap 20 in both physical remainder estimates. -/
def entry : QuadraticNumeric.Entry :=
  let j3 := 20*x*(7*speed^3+15*speed*q)
  let j5 := 20*(70*speed^3*q+10*speed^5+75*q^2*speed)
  ⟨r, (3510495570701797/1152921504606846976), tau, z,
    1/2048 + (909553/32768)*r + (10545747/32768)*r^2/2 + j3*r^3/6 + (7/2)*20*x^2*tau,
    (1/65536)*r + (5/65536)*r^2/2 + (43464113/65536)*r^3/6 + (5410885/8192)*r^4/24 + j5*r^5/120⟩

/-- The enlarged projection cap preserves the published radius and phase error budget. -/
theorem at_published : (QuadraticScalars.ofDirect entry).passes = true ∧
    (QuadraticScalars.ofDirect entry).r = Group02.seed2669.radius ∧
    (QuadraticScalars.ofDirect entry).budget = Group02.seed2669.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms at_published
run_cmd do
  for ax in ← Lean.collectAxioms ``at_published do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Seed2669DirectRate
