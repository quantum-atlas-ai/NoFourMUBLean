module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group02
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group02

/-- Dyadic Fourier tangent coordinates of source seed 2666. -/
def fit2666 : Fit where
  base := ![(-49115/524288), (-38625/1048576), (-68117/1048576), (4801/1048576)]
  slope := ![![(4783/131072), (-8089/524288), (-732809/1048576), (5477/524288)], ![(-186547/524288), (477855/1048576), (-38023/1048576), (13141/1048576)], ![(768133/1048576), (708335/1048576), (20561/1048576), (16663/1048576)], ![(4777/524288), (653/32768), (-436875/1048576), (-853913/1048576)]]
  baseError := (3187/500000)
  slopeError := ![(16007/250000), (7169/125000), (28021/500000), (66803/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2666 fit the SC175 normal budget. -/
theorem valid2666 : checks FourierSeedReuse.Group02.seed2666 fit2666 = true := by decide +kernel

#print axioms valid2666
run_cmd do
  for a in ← Lean.collectAxioms ``valid2666 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2669. -/
def fit2669 : Fit where
  base := ![(-43333/524288), (-12197/524288), (-55767/1048576), (14985/524288)]
  slope := ![![(32719/1048576), (-10279/1048576), (-733489/1048576), (11277/1048576)], ![(-91105/262144), (243097/524288), (-26691/1048576), (15489/1048576)], ![(-772327/1048576), (-87801/131072), (-2809/131072), (-4959/262144)], ![(-10745/1048576), (-24707/1048576), (27323/65536), (427077/524288)]]
  baseError := (307/50000)
  slopeError := ![(57833/1000000), (60677/1000000), (59183/1000000), (3023/50000)]

/-- Both π endpoints and all four tangent directions of source seed 2669 fit the SC175 normal budget. -/
theorem valid2669 : checks FourierSeedReuse.Group02.seed2669 fit2669 = true := by decide +kernel

#print axioms valid2669
run_cmd do
  for a in ← Lean.collectAxioms ``valid2669 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2670. -/
def fit2670 : Fit where
  base := ![(4053/65536), (337/16384), (4883/65536), (4727/524288)]
  slope := ![![(361825/524288), (-15359/524288), (32039/1048576), (31993/1048576)], ![(90727/262144), (663307/1048576), (-456707/1048576), (19321/1048576)], ![(-114585/524288), (-52075/131072), (-150177/1048576), (278963/524288)], ![(-37659/262144), (-42593/131072), (-706675/1048576), (-647203/1048576)]]
  baseError := (1111/250000)
  slopeError := ![(11723/200000), (43029/1000000), (52781/1000000), (50243/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2670 fit the SC175 normal budget. -/
theorem valid2670 : checks FourierSeedReuse.Group02.seed2670 fit2670 = true := by decide +kernel

#print axioms valid2670
run_cmd do
  for a in ← Lean.collectAxioms ``valid2670 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2671. -/
def fit2671 : Fit where
  base := ![(-39933/1048576), (-243/65536), (90121/1048576), (4353/131072)]
  slope := ![![(359935/524288), (-37463/1048576), (37621/1048576), (30171/1048576)], ![(-366145/1048576), (-164511/262144), (445859/1048576), (-47179/1048576)], ![(-237045/1048576), (-431379/1048576), (-66415/524288), (17581/32768)], ![(-147613/1048576), (-331275/1048576), (-717293/1048576), (-160607/262144)]]
  baseError := (1579/500000)
  slopeError := ![(60017/1000000), (6659/125000), (9837/250000), (35939/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2671 fit the SC175 normal budget. -/
theorem valid2671 : checks FourierSeedReuse.Group02.seed2671 fit2671 = true := by decide +kernel

#print axioms valid2671
run_cmd do
  for a in ← Lean.collectAxioms ``valid2671 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group02
