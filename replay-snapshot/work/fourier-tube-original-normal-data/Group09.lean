module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group09
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group09

/-- Dyadic Fourier tangent coordinates of source seed 2714. -/
def fit2714 : Fit where
  base := ![(187/524288), (-129/1048576), (38797/524288), (-3793/524288)]
  slope := ![![(722779/1048576), (-7953/262144), (32421/1048576), (17301/524288)], ![(-180709/524288), (-331525/524288), (28201/65536), (-29533/1048576)], ![(-234755/1048576), (-420557/1048576), (-72915/524288), (559555/1048576)], ![(-37003/262144), (-335461/1048576), (-356053/524288), (-646403/1048576)]]
  baseError := (39/1000000)
  slopeError := ![(63473/1000000), (49413/1000000), (31303/1000000), (3119/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2714 fit the SC175 normal budget. -/
theorem valid2714 : checks FourierSeedReuse.Group09.seed2714 fit2714 = true := by decide +kernel

#print axioms valid2714
run_cmd do
  for a in ← Lean.collectAxioms ``valid2714 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2715. -/
def fit2715 : Fit where
  base := ![(-24837/524288), (323/65536), (20971/262144), (1325/32768)]
  slope := ![![(-6987/1048576), (367735/524288), (-249/8192), (4627/262144)], ![(-895/1048576), (2643/65536), (96767/262144), (-465709/1048576)], ![(4179/262144), (8279/524288), (190521/262144), (717197/1048576)], ![(-854595/1048576), (-433223/1048576), (13135/1048576), (6771/524288)]]
  baseError := (501/125000)
  slopeError := ![(55669/1000000), (5227/125000), (20231/500000), (57119/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2715 fit the SC175 normal budget. -/
theorem valid2715 : checks FourierSeedReuse.Group09.seed2715 fit2715 = true := by decide +kernel

#print axioms valid2715
run_cmd do
  for a in ← Lean.collectAxioms ``valid2715 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2716. -/
def fit2716 : Fit where
  base := ![(-11889/1048576), (5635/524288), (91639/1048576), (10175/524288)]
  slope := ![![(719555/1048576), (-4691/131072), (9477/262144), (34275/1048576)], ![(-366351/1048576), (-329891/524288), (448301/1048576), (-20211/524288)], ![(-237435/1048576), (-426153/1048576), (-135683/1048576), (281663/524288)], ![(-73445/524288), (-167031/524288), (-715547/1048576), (-160601/262144)]]
  baseError := (1759/1000000)
  slopeError := ![(64289/1000000), (23487/500000), (37603/1000000), (2119/62500)]

/-- Both π endpoints and all four tangent directions of source seed 2716 fit the SC175 normal budget. -/
theorem valid2716 : checks FourierSeedReuse.Group09.seed2716 fit2716 = true := by decide +kernel

#print axioms valid2716
run_cmd do
  for a in ← Lean.collectAxioms ``valid2716 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2717. -/
def fit2717 : Fit where
  base := ![(-49991/524288), (-8619/262144), (-11921/524288), (12109/524288)]
  slope := ![![(19509/524288), (-14605/1048576), (-91503/131072), (12269/1048576)], ![(-97853/262144), (230845/524288), (-43507/1048576), (2649/1048576)], ![(94959/131072), (719999/1048576), (25759/1048576), (12249/524288)], ![(20199/1048576), (10779/524288), (-437213/1048576), (-426853/524288)]]
  baseError := (3853/1000000)
  slopeError := ![(66877/1000000), (34869/1000000), (4083/125000), (34393/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2717 fit the SC175 normal budget. -/
theorem valid2717 : checks FourierSeedReuse.Group09.seed2717 fit2717 = true := by decide +kernel

#print axioms valid2717
run_cmd do
  for a in ← Lean.collectAxioms ``valid2717 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group09
