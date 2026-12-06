module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group11
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group11

/-- Dyadic Fourier tangent coordinates of source seed 2722. -/
def fit2722 : Fit where
  base := ![(-44665/524288), (-33483/1048576), (-3719/131072), (16445/524288)]
  slope := ![![(34233/1048576), (-7171/524288), (-366901/524288), (5039/524288)], ![(-190601/524288), (471243/1048576), (-18519/524288), (6629/1048576)], ![(764851/1048576), (356727/524288), (10747/524288), (20341/1048576)], ![(14511/1048576), (10023/524288), (-217941/524288), (-854243/1048576)]]
  baseError := (4463/1000000)
  slopeError := ![(14797/250000), (44129/1000000), (21211/500000), (30597/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2722 fit the SC175 normal budget. -/
theorem valid2722 : checks FourierSeedReuse.Group11.seed2722 fit2722 = true := by decide +kernel

#print axioms valid2722
run_cmd do
  for a in ← Lean.collectAxioms ``valid2722 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2723. -/
def fit2723 : Fit where
  base := ![(-25559/262144), (-13031/262144), (-4993/524288), (4735/524288)]
  slope := ![![(5149/131072), (-21765/1048576), (-11449/16384), (2435/262144)], ![(411949/1048576), (-441635/1048576), (28563/524288), (3143/524288)], ![(749045/1048576), (732935/1048576), (10111/524288), (9807/524288)], ![(5083/262144), (13145/1048576), (-849/2048), (-853821/1048576)]]
  baseError := (157/100000)
  slopeError := ![(34081/500000), (15789/1000000), (1337/100000), (69023/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2723 fit the SC175 normal budget. -/
theorem valid2723 : checks FourierSeedReuse.Group11.seed2723 fit2723 = true := by decide +kernel

#print axioms valid2723
run_cmd do
  for a in ← Lean.collectAxioms ``valid2723 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2724. -/
def fit2724 : Fit where
  base := ![(45279/1048576), (-2087/1048576), (50777/524288), (18085/524288)]
  slope := ![![(358471/524288), (-41305/1048576), (43361/1048576), (37415/1048576)], ![(374739/1048576), (661443/1048576), (-115363/262144), (10413/1048576)], ![(229307/1048576), (205807/524288), (38123/262144), (-558981/1048576)], ![(-149871/1048576), (-173809/524288), (-702835/1048576), (-10103/16384)]]
  baseError := (4349/1000000)
  slopeError := ![(71029/1000000), (57803/1000000), (46349/1000000), (41429/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2724 fit the SC175 normal budget. -/
theorem valid2724 : checks FourierSeedReuse.Group11.seed2724 fit2724 = true := by decide +kernel

#print axioms valid2724
run_cmd do
  for a in ← Lean.collectAxioms ``valid2724 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2725. -/
def fit2725 : Fit where
  base := ![(-76951/1048576), (-40649/1048576), (-14679/524288), (971/32768)]
  slope := ![![(14785/524288), (-2187/131072), (-92029/131072), (6201/1048576)], ![(-95807/262144), (469475/1048576), (-36733/1048576), (2983/524288)], ![(191047/262144), (44673/65536), (13703/1048576), (12923/1048576)], ![(8159/1048576), (6731/524288), (-432961/1048576), (-427431/524288)]]
  baseError := (3671/1000000)
  slopeError := ![(50763/1000000), (4191/100000), (20439/500000), (52151/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2725 fit the SC175 normal budget. -/
theorem valid2725 : checks FourierSeedReuse.Group11.seed2725 fit2725 = true := by decide +kernel

#print axioms valid2725
run_cmd do
  for a in ← Lean.collectAxioms ``valid2725 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group11
