module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group00

/-- Dyadic Fourier tangent coordinates of source seed 2346. -/
def fit2346 : Fit where
  base := ![(57759/1048576), (93/262144), (8133/131072), (-8905/1048576)]
  slope := ![![(363281/524288), (-12877/524288), (1687/65536), (30063/1048576)], ![(358063/1048576), (83111/131072), (-57295/131072), (12917/1048576)], ![(-7089/32768), (-207363/524288), (-4939/32768), (138429/262144)], ![(-4767/32768), (-340725/1048576), (-704081/1048576), (-651045/1048576)]]
  baseError := (1059/250000)
  slopeError := ![(5507/100000), (49759/1000000), (12081/250000), (11517/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2346 fit the SC175 normal budget. -/
theorem valid2346 : checks FourierSeedReuse.Group00.seed2346 fit2346 = true := by decide +kernel

#print axioms valid2346
run_cmd do
  for a in ← Lean.collectAxioms ``valid2346 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2569. -/
def fit2569 : Fit where
  base := ![(87931/1048576), (42221/1048576), (74227/1048576), (85177/1048576)]
  slope := ![![(-17/131072), (737783/1048576), (-33507/1048576), (15807/524288)], ![(6353/524288), (62717/1048576), (457923/1048576), (-196667/524288)], ![(-5777/1048576), (-4341/1048576), (90103/131072), (379027/524288)], ![(26699/32768), (426453/1048576), (-4493/1048576), (8053/1048576)]]
  baseError := (1609/250000)
  slopeError := ![(12507/200000), (14837/250000), (14771/250000), (15729/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2569 fit the SC175 normal budget. -/
theorem valid2569 : checks FourierSeedReuse.Group00.seed2569 fit2569 = true := by decide +kernel

#print axioms valid2569
run_cmd do
  for a in ← Lean.collectAxioms ``valid2569 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2598. -/
def fit2598 : Fit where
  base := ![(62225/1048576), (4545/1048576), (22307/262144), (2793/1048576)]
  slope := ![![(180071/262144), (-35503/1048576), (37375/1048576), (38701/1048576)], ![(368479/1048576), (331957/524288), (-230905/524288), (5879/1048576)], ![(228877/1048576), (102125/262144), (19621/131072), (-278509/524288)], ![(-75173/524288), (-173681/524288), (-701493/1048576), (-647763/1048576)]]
  baseError := (1389/250000)
  slopeError := ![(17409/250000), (57497/1000000), (27423/500000), (50963/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2598 fit the SC175 normal budget. -/
theorem valid2598 : checks FourierSeedReuse.Group00.seed2598 fit2598 = true := by decide +kernel

#print axioms valid2598
run_cmd do
  for a in ← Lean.collectAxioms ``valid2598 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2634. -/
def fit2634 : Fit where
  base := ![(-48265/524288), (-4977/131072), (-24035/524288), (14565/1048576)]
  slope := ![![(37571/1048576), (-16823/1048576), (-733149/1048576), (5191/524288)], ![(-380803/1048576), (471201/1048576), (-20469/524288), (8385/1048576)], ![(764843/1048576), (89169/131072), (20867/1048576), (18495/1048576)], ![(3183/262144), (4911/262144), (-436177/1048576), (-854019/1048576)]]
  baseError := (251/50000)
  slopeError := ![(12659/200000), (11627/250000), (11237/250000), (4097/62500)]

/-- Both π endpoints and all four tangent directions of source seed 2634 fit the SC175 normal budget. -/
theorem valid2634 : checks FourierSeedReuse.Group00.seed2634 fit2634 = true := by decide +kernel

#print axioms valid2634
run_cmd do
  for a in ← Lean.collectAxioms ``valid2634 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group00
