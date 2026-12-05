module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group13
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group13

/-- Dyadic Fourier tangent coordinates of source seed 2730. -/
def fit2730 : Fit where
  base := ![(-18707/1048576), (2373/131072), (89227/1048576), (-3689/1048576)]
  slope := ![![(359847/524288), (-36589/1048576), (36643/1048576), (38237/1048576)], ![(-90875/262144), (-330309/524288), (13937/32768), (-43097/1048576)], ![(-241257/1048576), (-13297/32768), (-133919/1048576), (564301/1048576)], ![(-145001/1048576), (-332435/1048576), (-5603/8192), (-640919/1048576)]]
  baseError := (313/100000)
  slopeError := ![(17589/250000), (1991/40000), (5869/125000), (20761/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2730 fit the SC175 normal budget. -/
theorem valid2730 : checks FourierSeedReuse.Group13.seed2730 fit2730 = true := by decide +kernel

#print axioms valid2730
run_cmd do
  for a in ← Lean.collectAxioms ``valid2730 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2731. -/
def fit2731 : Fit where
  base := ![(-65449/1048576), (37559/1048576), (30929/1048576), (17473/524288)]
  slope := ![![(-28203/1048576), (-4443/131072), (6945/262144), (-181157/262144)], ![(225103/524288), (-1605/65536), (-665045/1048576), (-178211/524288)], ![(152141/1048576), (-556447/1048576), (418467/1048576), (58893/262144)], ![(711259/1048576), (40551/65536), (166747/524288), (147555/1048576)]]
  baseError := (3147/1000000)
  slopeError := ![(439/6250), (68303/1000000), (2859/125000), (8249/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2731 fit the SC175 normal budget. -/
theorem valid2731 : checks FourierSeedReuse.Group13.seed2731 fit2731 = true := by decide +kernel

#print axioms valid2731
run_cmd do
  for a in ← Lean.collectAxioms ``valid2731 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2732. -/
def fit2732 : Fit where
  base := ![(9243/524288), (37949/1048576), (22655/262144), (-505/262144)]
  slope := ![![(-179975/262144), (4513/131072), (-18241/524288), (-38737/1048576)], ![(-364209/1048576), (-330717/524288), (448385/1048576), (-19131/524288)], ![(239241/1048576), (211237/524288), (135745/1048576), (-564387/1048576)], ![(145395/1048576), (83665/262144), (715345/1048576), (641115/1048576)]]
  baseError := (317/100000)
  slopeError := ![(14241/200000), (39187/1000000), (52861/1000000), (5713/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2732 fit the SC175 normal budget. -/
theorem valid2732 : checks FourierSeedReuse.Group13.seed2732 fit2732 = true := by decide +kernel

#print axioms valid2732
run_cmd do
  for a in ← Lean.collectAxioms ``valid2732 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2733. -/
def fit2733 : Fit where
  base := ![(2293/131072), (18519/524288), (90547/1048576), (-749/524288)]
  slope := ![![(-719921/1048576), (141/4096), (-36489/1048576), (-19303/524288)], ![(-45535/131072), (-165361/262144), (56065/131072), (-37979/1048576)], ![(-7471/32768), (-211207/524288), (-67989/524288), (282149/524288)], ![(145483/1048576), (334757/1048576), (22351/32768), (160309/262144)]]
  baseError := (1541/500000)
  slopeError := ![(14189/200000), (39361/1000000), (816/15625), (22587/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2733 fit the SC175 normal budget. -/
theorem valid2733 : checks FourierSeedReuse.Group13.seed2733 fit2733 = true := by decide +kernel

#print axioms valid2733
run_cmd do
  for a in ← Lean.collectAxioms ``valid2733 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group13
