module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group06
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group06

/-- Dyadic Fourier tangent coordinates of source seed 2693. -/
def fit2693 : Fit where
  base := ![(73817/1048576), (33431/1048576), (2723/32768), (21717/1048576)]
  slope := ![![(180397/262144), (-34031/1048576), (35513/1048576), (16717/524288)], ![(366401/1048576), (662349/1048576), (-456735/1048576), (5179/262144)], ![(-230019/1048576), (-208297/524288), (-36661/262144), (560021/1048576)], ![(-149715/1048576), (-85457/262144), (-176743/262144), (-644989/1048576)]]
  baseError := (5293/1000000)
  slopeError := ![(62703/1000000), (21191/500000), (58313/1000000), (57867/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2693 fit the SC175 normal budget. -/
theorem valid2693 : checks FourierSeedReuse.Group06.seed2693 fit2693 = true := by decide +kernel

#print axioms valid2693
run_cmd do
  for a in ← Lean.collectAxioms ``valid2693 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2697. -/
def fit2697 : Fit where
  base := ![(55613/1048576), (72767/1048576), (38371/1048576), (10025/131072)]
  slope := ![![(-8011/1048576), (-371537/524288), (16421/1048576), (-31667/1048576)], ![(-2175/524288), (40375/1048576), (415293/1048576), (-438253/1048576)], ![(-23201/1048576), (-4895/262144), (93363/131072), (366661/524288)], ![(854539/1048576), (420341/1048576), (10857/524288), (1955/131072)]]
  baseError := (301/62500)
  slopeError := ![(11099/200000), (1007/20000), (50153/1000000), (10967/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2697 fit the SC175 normal budget. -/
theorem valid2697 : checks FourierSeedReuse.Group06.seed2697 fit2697 = true := by decide +kernel

#print axioms valid2697
run_cmd do
  for a in ← Lean.collectAxioms ``valid2697 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2700. -/
def fit2700 : Fit where
  base := ![(65077/1048576), (5125/524288), (12679/131072), (29347/1048576)]
  slope := ![![(717253/1048576), (-10143/262144), (10689/262144), (38891/1048576)], ![(374163/1048576), (662051/1048576), (-462259/1048576), (3955/524288)], ![(-229169/1048576), (-204775/524288), (-152919/1048576), (279617/524288)], ![(-149687/1048576), (-174417/524288), (-175441/262144), (-645795/1048576)]]
  baseError := (5767/1000000)
  slopeError := ![(1131/15625), (14139/250000), (55901/1000000), (53143/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2700 fit the SC175 normal budget. -/
theorem valid2700 : checks FourierSeedReuse.Group06.seed2700 fit2700 = true := by decide +kernel

#print axioms valid2700
run_cmd do
  for a in ← Lean.collectAxioms ``valid2700 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2701. -/
def fit2701 : Fit where
  base := ![(-5955/65536), (-31005/524288), (-53533/1048576), (1571/65536)]
  slope := ![![(18217/524288), (-26899/1048576), (-735413/1048576), (4951/1048576)], ![(-184567/524288), (240479/524288), (-48785/1048576), (4783/524288)], ![(770229/1048576), (176541/262144), (1351/131072), (4289/524288)], ![(719/262144), (183/16384), (-431923/1048576), (-854223/1048576)]]
  baseError := (767/125000)
  slopeError := ![(63651/1000000), (13903/250000), (54711/1000000), (16341/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2701 fit the SC175 normal budget. -/
theorem valid2701 : checks FourierSeedReuse.Group06.seed2701 fit2701 = true := by decide +kernel

#print axioms valid2701
run_cmd do
  for a in ← Lean.collectAxioms ``valid2701 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group06
