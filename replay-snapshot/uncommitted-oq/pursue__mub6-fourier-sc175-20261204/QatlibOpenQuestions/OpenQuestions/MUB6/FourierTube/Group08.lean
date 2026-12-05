module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group08
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group08

/-- Dyadic Fourier tangent coordinates of source seed 2709. -/
def fit2709 : Fit where
  base := ![(11571/262144), (20847/524288), (9873/131072), (19981/262144)]
  slope := ![![(-89/131072), (368765/524288), (-33701/1048576), (31449/1048576)], ![(6545/1048576), (59631/1048576), (429697/1048576), (-423437/1048576)], ![(-1469/524288), (-625/524288), (92395/131072), (742853/1048576)], ![(106811/131072), (106857/262144), (-2205/1048576), (4379/1048576)]]
  baseError := (923/250000)
  slopeError := ![(7717/125000), (34661/1000000), (8583/250000), (61941/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2709 fit the SC175 normal budget. -/
theorem valid2709 : checks FourierSeedReuse.Group08.seed2709 fit2709 = true := by decide +kernel

#print axioms valid2709
run_cmd do
  for a in ← Lean.collectAxioms ``valid2709 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2711. -/
def fit2711 : Fit where
  base := ![(-27427/524288), (-27089/524288), (40307/524288), (6643/262144)]
  slope := ![![(721635/1048576), (-543/16384), (35509/1048576), (3623/131072)], ![(-365769/1048576), (-660965/1048576), (226191/524288), (-7145/262144)], ![(-231473/1048576), (-26503/65536), (-74675/524288), (555407/1048576)], ![(-37611/262144), (-167971/524288), (-354777/524288), (-649269/1048576)]]
  baseError := (4081/1000000)
  slopeError := ![(27323/500000), (33439/500000), (37739/1000000), (29549/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2711 fit the SC175 normal budget. -/
theorem valid2711 : checks FourierSeedReuse.Group08.seed2711 fit2711 = true := by decide +kernel

#print axioms valid2711
run_cmd do
  for a in ← Lean.collectAxioms ``valid2711 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2712. -/
def fit2712 : Fit where
  base := ![(-49275/1048576), (-4157/262144), (48729/524288), (24587/524288)]
  slope := ![![(-1065/131072), (733765/1048576), (-37657/1048576), (10667/524288)], ![(3769/524288), (54405/1048576), (402645/1048576), (-450531/1048576)], ![(10079/524288), (19731/1048576), (188453/262144), (727041/1048576)], ![(-853995/1048576), (-216843/524288), (9923/524288), (12025/1048576)]]
  baseError := (241/62500)
  slopeError := ![(32651/500000), (34233/1000000), (32739/1000000), (33247/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2712 fit the SC175 normal budget. -/
theorem valid2712 : checks FourierSeedReuse.Group08.seed2712 fit2712 = true := by decide +kernel

#print axioms valid2712
run_cmd do
  for a in ← Lean.collectAxioms ``valid2712 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2713. -/
def fit2713 : Fit where
  base := ![(-33017/524288), (-94813/1048576), (-11655/524288), (-159/1048576)]
  slope := ![![(26331/1048576), (-10071/262144), (-1689/262144), (367085/524288)], ![(-205379/524288), (221147/524288), (15871/1048576), (2059/32768)], ![(23455/32768), (731531/1048576), (1483/131072), (6065/524288)], ![(3187/1048576), (19563/1048576), (-854063/1048576), (-431703/1048576)]]
  baseError := (1029/500000)
  slopeError := ![(65627/1000000), (18371/1000000), (4669/250000), (65191/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2713 fit the SC175 normal budget. -/
theorem valid2713 : checks FourierSeedReuse.Group08.seed2713 fit2713 = true := by decide +kernel

#print axioms valid2713
run_cmd do
  for a in ← Lean.collectAxioms ``valid2713 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group08
