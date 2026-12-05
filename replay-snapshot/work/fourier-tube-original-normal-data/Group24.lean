module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group24
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group24

/-- Dyadic Fourier tangent coordinates of source seed 2774. -/
def fit2774 : Fit where
  base := ![(-15541/524288), (-5799/1048576), (45653/1048576), (-30651/1048576)]
  slope := ![![(-730333/1048576), (9583/524288), (-19141/1048576), (-25437/1048576)], ![(-346821/1048576), (-663217/1048576), (221169/524288), (-5841/131072)], ![(235471/1048576), (53939/131072), (142289/1048576), (-69575/131072)], ![(-148071/1048576), (-323443/1048576), (-718587/1048576), (-648081/1048576)]]
  baseError := (1001/500000)
  slopeError := ![(51851/1000000), (22521/500000), (5829/200000), (7029/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2774 fit the SC175 normal budget. -/
theorem valid2774 : checks FourierSeedReuse.Group24.seed2774 fit2774 = true := by decide +kernel

#print axioms valid2774
run_cmd do
  for a in ← Lean.collectAxioms ``valid2774 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group24
