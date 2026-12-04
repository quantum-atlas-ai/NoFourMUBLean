import MUB6Joint.SideSigns.Physical
import MUB6Joint.SideSigns.Seed2346Right
import MUB6Joint.SideSigns.Seed2346Lower
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The actual two side orientations throughout the original affine phase tube of seed 2346. -/
theorem physical2346 (lower : Bool) (w : Fin 4 → ℝ) (ν : Fin 9 → ℝ)
    (hw : ∀ j, |w j| ≤ (Group00.seed2346.radius : ℝ))
    (hn : ∀ j, |ν j| ≤ (Group00.seed2346.normal : ℝ)) :
    let x := freeAngles (physical Group00.seed2346 lower w ν)
    (1:ℝ)/20 < (if lower then -1 else 1) *
      (dephasedSignature (fun j => Complex.exp ((x j:ℂ)*Complex.I))).im := by
  apply physical_sign _ _ _ _ _ hw hn
  cases lower
  · exact Seed2346Right.bound
  · exact Seed2346Lower.bound

#print axioms physical2346
run_cmd do
  for ax in ← Lean.collectAxioms ``physical2346 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns
