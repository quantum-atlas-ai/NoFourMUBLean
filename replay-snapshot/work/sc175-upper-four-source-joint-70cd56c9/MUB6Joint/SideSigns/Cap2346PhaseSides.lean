import MUB6Joint.SideSigns.Cap2346Right
import MUB6Joint.SideSigns.Cap2346Lower
import MUB6Joint.SideSigns.Physical
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Cap2346Sides
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open scoped BigOperators

/-- The exact affine tube of the released source in its original row and column order. -/
def InTube (Q : Square ℝ) (w : Fin 4 → ℝ) : Prop :=
  let s := Group00.seed2346
  ∀ i j, |Q i j - (s.phases i j : ℝ) -
    ∑ k, (((s.frame.u i j k : ℚ) / s.frame.den : ℚ) : ℝ) * w k| ≤ (s.normal : ℝ)

/-- Each cap side is read from the same physical matrix using the published corner. -/
def side (Q : Square ℝ) (lower : Bool) (h : Fin 9) : ℝ :=
  Q (rows (rowIdx lower h)) (cols (colIdx lower h))

/-- The claimed right and lower orientations hold throughout the entire affine
enclosure of 2346 when using the specific target corner of cap 1. -/
theorem signed (Q : Square ℝ) (w : Fin 4 → ℝ) (lower : Bool)
    (hw : ∀ i, |w i| ≤ (Group00.seed2346.radius : ℝ)) (tube : InTube Q w) :
    (1 : ℝ)/20 < (if lower then -1 else 1) *
      (dephasedSignature (fun i => Complex.exp ((freeAngles (side Q lower) i : ℂ) * Complex.I))).im := by
  let ν (h : Fin 9) : ℝ :=
    let i := rows (rowIdx lower h)
    let j := cols (colIdx lower h)
    Q i j - (Group00.seed2346.phases i j : ℝ) -
      ∑ k, (((Group00.seed2346.frame.u i j k : ℚ) / Group00.seed2346.frame.den : ℚ) : ℝ) * w k
  have hn (h : Fin 9) : |ν h| ≤ (reordered.normal : ℝ) :=
    tube (rows (rowIdx lower h)) (cols (colIdx lower h))
  have same : physical reordered lower w ν = side Q lower := by
    funext h
    unfold physical reordered ν side
    ring
  rw [← same]
  apply physical_sign reordered lower _ w ν hw hn
  cases lower
  · exact Cap2346Right.bound
  · exact Cap2346Lower.bound

#print axioms signed
run_cmd do
  for ax in ← Lean.collectAxioms ``signed do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
