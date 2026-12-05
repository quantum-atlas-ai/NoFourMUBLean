import MUB6Joint.SideSigns.Physical
import MUB6Joint.SideSigns.Seed2346Right
import MUB6Joint.SideSigns.Seed2346Lower
import MUB6Joint.SideSigns.Seed2569Right
import MUB6Joint.SideSigns.Seed2569Lower
import MUB6Joint.SideSigns.Seed2598Right
import MUB6Joint.SideSigns.Seed2598Lower
import MUB6Joint.SideSigns.Seed2634Right
import MUB6Joint.SideSigns.Seed2634Lower
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Pilot
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Both signs are strict on the entire affine enclosure stored at each of the four original positions. -/
theorem signs (i : Fin 4) (lower : Bool) (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ)
    (hw : ∀ j, |w j| ≤ ((Group00.records.get i).2.val.radius : ℝ))
    (hn : ∀ h, |ν h| ≤ ((Group00.records.get i).2.val.normal : ℝ)) :
    let x := freeAngles (physical (Group00.records.get i).2.val lower w ν)
    (1:ℝ)/20 < (if lower then -1 else 1) *
      (dephasedSignature (fun j => Complex.exp ((x j:ℂ)*Complex.I))).im := by
  apply physical_sign _ _ _ _ _ hw hn
  fin_cases i <;> cases lower
  · exact Seed2346Right.bound
  · exact Seed2346Lower.bound
  · exact Seed2569Right.bound
  · exact Seed2569Lower.bound
  · exact Seed2598Right.bound
  · exact Seed2598Lower.bound
  · exact Seed2634Right.bound
  · exact Seed2634Lower.bound

#print axioms signs
run_cmd do
  for ax in ← Lean.collectAxioms ``signs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.SideSigns.Pilot
