module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12AllOriginals
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12PhysicalProfiles
import Lean.Util.CollectAxioms

/-!
# Physical M=12 alternative for every original Tao source box

oq_supports: mub6
-/

public section
namespace QatlibOpenQuestions.MUB6.TaoM12

/-- Every original child of a surviving M=6 parent is actually retained or excluded throughout
    its original closed box by one of the six original Tao columns. -/
theorem all_originals_physical (n : Fin 248832) (hp : survivingParent n.val = true) :
    (∃ k : Fin 24240, retainedId k = n.val) ∨ ∃ c : Fin 6,
      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n.val i) - (sourceExponent c i : ℝ)/3)
        (1/(2*(12 : ℝ))) :=
  physical_of_classification (all_originals n hp)

run_cmd do
  for ax in ← Lean.collectAxioms ``all_originals_physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"

end QatlibOpenQuestions.MUB6.TaoM12
