module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group04

/-- Dyadic Fourier tangent coordinates of source seed 2681. -/
def fit2681 : Fit where
  base := ![(-67291/1048576), (-17887/524288), (1567/16384), (13807/1048576)]
  slope := ![![(89483/131072), (-43101/1048576), (21775/524288), (2479/65536)], ![(-185647/524288), (-329957/524288), (449813/1048576), (-16397/524288)], ![(-7479/32768), (-210779/524288), (-70439/524288), (280893/524288)], ![(-146525/1048576), (-168829/524288), (-356165/524288), (-160709/262144)]]
  baseError := (289/50000)
  slopeError := ![(71877/1000000), (77179/1000000), (44003/1000000), (5351/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2681 fit the SC175 normal budget. -/
theorem valid2681 : checks FourierSeedReuse.Group04.seed2681 fit2681 = true := by decide +kernel

#print axioms valid2681
run_cmd do
  for a in ← Lean.collectAxioms ``valid2681 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2683. -/
def fit2683 : Fit where
  base := ![(-101275/1048576), (-49597/1048576), (-16537/524288), (29667/1048576)]
  slope := ![![(9739/262144), (-10673/524288), (-733387/1048576), (8977/1048576)], ![(-190295/524288), (471105/1048576), (-48119/1048576), (311/65536)], ![(191237/262144), (356721/524288), (19517/1048576), (18201/1048576)], ![(6661/524288), (17153/1048576), (-217391/524288), (-53369/65536)]]
  baseError := (2509/500000)
  slopeError := ![(8311/125000), (44507/1000000), (42657/1000000), (34303/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2683 fit the SC175 normal budget. -/
theorem valid2683 : checks FourierSeedReuse.Group04.seed2683 fit2683 = true := by decide +kernel

#print axioms valid2683
run_cmd do
  for a in ← Lean.collectAxioms ``valid2683 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2685. -/
def fit2685 : Fit where
  base := ![(69003/1048576), (27911/524288), (35877/524288), (35589/524288)]
  slope := ![![(-1429/1048576), (368921/524288), (-15669/524288), (27359/1048576)], ![(4323/1048576), (52991/1048576), (435653/1048576), (-208681/524288)], ![(-3273/1048576), (-121/131072), (91893/131072), (93229/131072)], ![(213703/262144), (214193/524288), (-687/524288), (1547/524288)]]
  baseError := (4771/1000000)
  slopeError := ![(55613/1000000), (619/12500), (49351/1000000), (27899/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2685 fit the SC175 normal budget. -/
theorem valid2685 : checks FourierSeedReuse.Group04.seed2685 fit2685 = true := by decide +kernel

#print axioms valid2685
run_cmd do
  for a in ← Lean.collectAxioms ``valid2685 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2687. -/
def fit2687 : Fit where
  base := ![(72633/1048576), (4997/262144), (78785/1048576), (89/4096)]
  slope := ![![(361797/524288), (-15533/524288), (8145/262144), (29809/1048576)], ![(22751/65536), (662695/1048576), (-228975/524288), (4465/262144)], ![(-227489/1048576), (-104253/262144), (-75423/524288), (69655/131072)], ![(-151545/1048576), (-170869/524288), (-705403/1048576), (-647613/1048576)]]
  baseError := (4801/1000000)
  slopeError := ![(56329/1000000), (1789/40000), (13669/250000), (27191/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2687 fit the SC175 normal budget. -/
theorem valid2687 : checks FourierSeedReuse.Group04.seed2687 fit2687 = true := by decide +kernel

#print axioms valid2687
run_cmd do
  for a in ← Lean.collectAxioms ``valid2687 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group04
