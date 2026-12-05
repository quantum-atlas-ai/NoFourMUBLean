module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group07
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group07

/-- Dyadic Fourier tangent coordinates of source seed 2702. -/
def fit2702 : Fit where
  base := ![(7/1048576), (977/32768), (21985/524288), (-73623/1048576)]
  slope := ![![(-91175/131072), (8907/524288), (-8853/524288), (-17075/524288)], ![(-21455/65536), (-665551/1048576), (440319/1048576), (-5669/131072)], ![(-119897/524288), (-212539/524288), (-142045/1048576), (558643/1048576)], ![(144717/1048576), (161511/524288), (719861/1048576), (645961/1048576)]]
  baseError := (3387/1000000)
  slopeError := ![(80313/1000000), (52589/1000000), (58539/1000000), (3701/100000)]

/-- Both π endpoints and all four tangent directions of source seed 2702 fit the SC175 normal budget. -/
theorem valid2702 : checks FourierSeedReuse.Group07.seed2702 fit2702 = true := by decide +kernel

#print axioms valid2702
run_cmd do
  for a in ← Lean.collectAxioms ``valid2702 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2703. -/
def fit2703 : Fit where
  base := ![(-41403/1048576), (-25145/1048576), (39851/524288), (225/524288)]
  slope := ![![(721825/1048576), (-33759/1048576), (8543/262144), (8413/262144)], ![(-362773/1048576), (-330929/524288), (112357/262144), (-4185/131072)], ![(-118007/524288), (-423583/1048576), (-144207/1048576), (279587/524288)], ![(-147867/1048576), (-167021/524288), (-713075/1048576), (-161535/262144)]]
  baseError := (3021/1000000)
  slopeError := ![(15329/250000), (61007/1000000), (29987/1000000), (29379/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2703 fit the SC175 normal budget. -/
theorem valid2703 : checks FourierSeedReuse.Group07.seed2703 fit2703 = true := by decide +kernel

#print axioms valid2703
run_cmd do
  for a in ← Lean.collectAxioms ``valid2703 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2706. -/
def fit2706 : Fit where
  base := ![(-51/1048576), (34867/1048576), (29829/524288), (-30679/524288)]
  slope := ![![(-362937/524288), (24097/1048576), (-23981/1048576), (-19113/524288)], ![(-349515/1048576), (-664689/1048576), (442145/1048576), (-43539/1048576)], ![(-241643/1048576), (-211641/524288), (-34879/262144), (560991/1048576)], ![(71919/524288), (326459/1048576), (718979/1048576), (643735/1048576)]]
  baseError := (77/20000)
  slopeError := ![(16343/200000), (25809/500000), (30437/500000), (41659/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2706 fit the SC175 normal budget. -/
theorem valid2706 : checks FourierSeedReuse.Group07.seed2706 fit2706 = true := by decide +kernel

#print axioms valid2706
run_cmd do
  for a in ← Lean.collectAxioms ``valid2706 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2708. -/
def fit2708 : Fit where
  base := ![(-50465/1048576), (-6167/131072), (89975/1048576), (14997/1048576)]
  slope := ![![(359413/524288), (-38737/1048576), (39641/1048576), (35553/1048576)], ![(-46149/131072), (-330753/524288), (226957/524288), (-23321/1048576)], ![(-116941/524288), (-419039/1048576), (-37481/262144), (557483/1048576)], ![(-74491/524288), (-42431/131072), (-354193/524288), (-647535/1048576)]]
  baseError := (877/200000)
  slopeError := ![(4019/62500), (36429/500000), (6731/200000), (471/15625)]

/-- Both π endpoints and all four tangent directions of source seed 2708 fit the SC175 normal budget. -/
theorem valid2708 : checks FourierSeedReuse.Group07.seed2708 fit2708 = true := by decide +kernel

#print axioms valid2708
run_cmd do
  for a in ← Lean.collectAxioms ``valid2708 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group07
