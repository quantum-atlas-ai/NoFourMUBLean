module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group20
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group20

/-- Dyadic Fourier tangent coordinates of source seed 2758. -/
def fit2758 : Fit where
  base := ![(-102723/1048576), (-65967/1048576), (3423/1048576), (17503/524288)]
  slope := ![![(40159/1048576), (-14135/524288), (-183527/262144), (6257/1048576)], ![(403215/1048576), (-449479/1048576), (62645/1048576), (7719/1048576)], ![(376849/524288), (727749/1048576), (465/32768), (15175/1048576)], ![(1991/131072), (485/65536), (-215835/524288), (-26683/32768)]]
  baseError := (3171/1000000)
  slopeError := ![(1087/15625), (27167/1000000), (793/31250), (17649/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2758 fit the SC175 normal budget. -/
theorem valid2758 : checks FourierSeedReuse.Group20.seed2758 fit2758 = true := by decide +kernel

#print axioms valid2758
run_cmd do
  for a in ← Lean.collectAxioms ``valid2758 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2759. -/
def fit2759 : Fit where
  base := ![(69427/1048576), (31853/524288), (-80523/1048576), (-6165/262144)]
  slope := ![![(12429/1048576), (-14777/1048576), (317/524288), (-369879/524288)], ![(347265/1048576), (262503/524288), (-333091/524288), (-339383/1048576)], ![(-62319/131072), (336981/1048576), (9499/65536), (26629/524288)], ![(-601193/1048576), (-584233/1048576), (-513931/1048576), (-128223/524288)]]
  baseError := (5019/1000000)
  slopeError := ![(52029/1000000), (14673/200000), (57253/1000000), (3943/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2759 fit the SC175 normal budget. -/
theorem valid2759 : checks FourierSeedReuse.Group20.seed2759 fit2759 = true := by decide +kernel

#print axioms valid2759
run_cmd do
  for a in ← Lean.collectAxioms ``valid2759 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2760. -/
def fit2760 : Fit where
  base := ![(-47123/1048576), (-33193/524288), (59627/1048576), (44437/1048576)]
  slope := ![![(-20417/1048576), (25635/1048576), (1493/524288), (-184521/262144)], ![(-437923/1048576), (416059/1048576), (3275/262144), (5815/131072)], ![(11477/16384), (373437/524288), (8019/1048576), (7593/1048576)], ![(-247/262144), (11923/1048576), (-427553/524288), (-429489/1048576)]]
  baseError := (3339/1000000)
  slopeError := ![(11571/250000), (1659/40000), (20701/500000), (1863/40000)]

/-- Both π endpoints and all four tangent directions of source seed 2760 fit the SC175 normal budget. -/
theorem valid2760 : checks FourierSeedReuse.Group20.seed2760 fit2760 = true := by decide +kernel

#print axioms valid2760
run_cmd do
  for a in ← Lean.collectAxioms ``valid2760 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2761. -/
def fit2761 : Fit where
  base := ![(-69143/1048576), (-64017/1048576), (80953/1048576), (28125/524288)]
  slope := ![![(245/65536), (-736719/1048576), (31253/1048576), (-12239/524288)], ![(-4883/262144), (-58343/1048576), (-422599/1048576), (430359/1048576)], ![(4771/524288), (9335/1048576), (23201/32768), (738381/1048576)], ![(-427265/524288), (-107373/262144), (15907/1048576), (-3223/1048576)]]
  baseError := (1009/200000)
  slopeError := ![(14133/250000), (51227/1000000), (51403/1000000), (7093/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2761 fit the SC175 normal budget. -/
theorem valid2761 : checks FourierSeedReuse.Group20.seed2761 fit2761 = true := by decide +kernel

#print axioms valid2761
run_cmd do
  for a in ← Lean.collectAxioms ``valid2761 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group20
