module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group16
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group16

/-- Dyadic Fourier tangent coordinates of source seed 2742. -/
def fit2742 : Fit where
  base := ![(35617/1048576), (4757/1048576), (32859/524288), (102877/1048576)]
  slope := ![![(-91709/131072), (3545/524288), (-13629/524288), (41597/1048576)], ![(-59733/1048576), (-1801/1048576), (56145/131072), (-403545/1048576)], ![(6959/524288), (6147/524288), (727963/1048576), (753511/1048576)], ![(27053/65536), (426963/524288), (-9429/1048576), (-12237/1048576)]]
  baseError := (159/50000)
  slopeError := ![(34531/500000), (14193/500000), (1351/50000), (35081/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2742 fit the SC175 normal budget. -/
theorem valid2742 : checks FourierSeedReuse.Group16.seed2742 fit2742 = true := by decide +kernel

#print axioms valid2742
run_cmd do
  for a in ← Lean.collectAxioms ``valid2742 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2743. -/
def fit2743 : Fit where
  base := ![(-31137/1048576), (1923/524288), (51459/524288), (16351/262144)]
  slope := ![![(1605/262144), (-367021/524288), (20139/524288), (-6995/262144)], ![(-5969/1048576), (-30753/524288), (-50093/131072), (451891/1048576)], ![(15083/1048576), (15027/1048576), (755027/1048576), (726259/1048576)], ![(213467/262144), (6749/16384), (-3797/262144), (-8663/1048576)]]
  baseError := (1577/500000)
  slopeError := ![(3473/50000), (3419/125000), (12731/500000), (70581/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2743 fit the SC175 normal budget. -/
theorem valid2743 : checks FourierSeedReuse.Group16.seed2743 fit2743 = true := by decide +kernel

#print axioms valid2743
run_cmd do
  for a in ← Lean.collectAxioms ``valid2743 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2744. -/
def fit2744 : Fit where
  base := ![(93291/1048576), (135/32768), (9385/524288), (-9675/524288)]
  slope := ![![(19303/524288), (77759/1048576), (39429/1048576), (-716015/1048576)], ![(114839/262144), (-394937/1048576), (-105/262144), (-7647/262144)], ![(57673/524288), (119363/1048576), (210419/262144), (58021/131072)], ![(-711841/1048576), (-745823/1048576), (139073/1048576), (3949/262144)]]
  baseError := (99/31250)
  slopeError := ![(35409/500000), (28049/1000000), (7111/100000), (23347/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2744 fit the SC175 normal budget. -/
theorem valid2744 : checks FourierSeedReuse.Group16.seed2744 fit2744 = true := by decide +kernel

#print axioms valid2744
run_cmd do
  for a in ← Lean.collectAxioms ``valid2744 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2745. -/
def fit2745 : Fit where
  base := ![(-243/8192), (-17563/524288), (12877/131072), (65629/1048576)]
  slope := ![![(7173/1048576), (-733535/1048576), (20703/524288), (-27/1024)], ![(-18669/1048576), (-69439/1048576), (-428605/1048576), (212131/524288)], ![(7921/524288), (15413/1048576), (369663/524288), (742791/1048576)], ![(-213415/262144), (-215785/524288), (22189/1048576), (869/262144)]]
  baseError := (633/200000)
  slopeError := ![(70663/1000000), (24897/1000000), (24673/1000000), (17697/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2745 fit the SC175 normal budget. -/
theorem valid2745 : checks FourierSeedReuse.Group16.seed2745 fit2745 = true := by decide +kernel

#print axioms valid2745
run_cmd do
  for a in ← Lean.collectAxioms ``valid2745 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group16
