module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group01
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group01

/-- Dyadic Fourier tangent coordinates of source seed 2649. -/
def fit2649 : Fit where
  base := ![(123/524288), (-21/131072), (111287/1048576), (5751/262144)]
  slope := ![![(356877/524288), (-45855/1048576), (47071/1048576), (21579/524288)], ![(-376211/1048576), (-330291/524288), (56947/131072), (-22469/1048576)], ![(-118319/524288), (-414619/1048576), (-143593/1048576), (140891/262144)], ![(-73211/524288), (-343565/1048576), (-708959/1048576), (-642679/1048576)]]
  baseError := (39/1000000)
  slopeError := ![(15801/200000), (61509/1000000), (4817/125000), (6377/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2649 fit the SC175 normal budget. -/
theorem valid2649 : checks FourierSeedReuse.Group01.seed2649 fit2649 = true := by decide +kernel

#print axioms valid2649
run_cmd do
  for a in ← Lean.collectAxioms ``valid2649 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2656. -/
def fit2656 : Fit where
  base := ![(-49821/524288), (-50295/1048576), (-56597/1048576), (10689/524288)]
  slope := ![![(9551/262144), (-21613/1048576), (-366899/524288), (8391/1048576)], ![(-369439/1048576), (120229/262144), (-1383/32768), (11045/1048576)], ![(192489/262144), (706247/1048576), (8531/524288), (7159/524288)], ![(3837/524288), (4357/262144), (-108681/262144), (-853989/1048576)]]
  baseError := (317/50000)
  slopeError := ![(32451/500000), (56449/1000000), (1101/20000), (16841/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2656 fit the SC175 normal budget. -/
theorem valid2656 : checks FourierSeedReuse.Group01.seed2656 fit2656 = true := by decide +kernel

#print axioms valid2656
run_cmd do
  for a in ← Lean.collectAxioms ``valid2656 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2657. -/
def fit2657 : Fit where
  base := ![(-68863/1048576), (-35679/524288), (93001/1048576), (22577/1048576)]
  slope := ![![(358829/524288), (-40753/1048576), (41859/1048576), (17791/524288)], ![(-46469/131072), (-661093/1048576), (56915/131072), (-19361/1048576)], ![(-232819/1048576), (-417923/1048576), (-19139/131072), (555519/1048576)], ![(-585/4096), (-341323/1048576), (-705905/1048576), (-648515/1048576)]]
  baseError := (1551/250000)
  slopeError := ![(64481/1000000), (8279/100000), (22261/500000), (7907/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2657 fit the SC175 normal budget. -/
theorem valid2657 : checks FourierSeedReuse.Group01.seed2657 fit2657 = true := by decide +kernel

#print axioms valid2657
run_cmd do
  for a in ← Lean.collectAxioms ``valid2657 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2662. -/
def fit2662 : Fit where
  base := ![(749/131072), (16093/524288), (27831/524288), (-51667/1048576)]
  slope := ![![(-727459/1048576), (2795/131072), (-5585/262144), (-34355/1048576)], ![(-348767/1048576), (-664425/1048576), (442797/1048576), (-21815/524288)], ![(-29891/131072), (-53145/131072), (-70159/524288), (559993/1048576)], ![(18181/131072), (326267/1048576), (179645/262144), (322467/524288)]]
  baseError := (29/10000)
  slopeError := ![(72403/1000000), (8923/200000), (679/12500), (3681/100000)]

/-- Both π endpoints and all four tangent directions of source seed 2662 fit the SC175 normal budget. -/
theorem valid2662 : checks FourierSeedReuse.Group01.seed2662 fit2662 = true := by decide +kernel

#print axioms valid2662
run_cmd do
  for a in ← Lean.collectAxioms ``valid2662 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group01
