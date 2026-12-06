module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group05
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group05

/-- Dyadic Fourier tangent coordinates of source seed 2688. -/
def fit2688 : Fit where
  base := ![(20633/262144), (5593/131072), (65293/1048576), (865/1048576)]
  slope := ![![(727217/1048576), (-24909/1048576), (6465/262144), (109/4096)], ![(356309/1048576), (20735/32768), (-452559/1048576), (28079/1048576)], ![(-229241/1048576), (-210643/524288), (-36537/262144), (557907/1048576)], ![(-150937/1048576), (-335817/1048576), (-709853/1048576), (-646453/1048576)]]
  baseError := (1221/250000)
  slopeError := ![(51373/1000000), (34499/1000000), (62427/1000000), (1501/25000)]

/-- Both π endpoints and all four tangent directions of source seed 2688 fit the SC175 normal budget. -/
theorem valid2688 : checks FourierSeedReuse.Group05.seed2688 fit2688 = true := by decide +kernel

#print axioms valid2688
run_cmd do
  for a in ← Lean.collectAxioms ``valid2688 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2689. -/
def fit2689 : Fit where
  base := ![(-91531/1048576), (-26107/1048576), (-28591/1048576), (26879/1048576)]
  slope := ![![(35425/1048576), (-1377/131072), (-732635/1048576), (383/32768)], ![(-386379/1048576), (233341/524288), (-17721/524288), (731/131072)], ![(95287/131072), (358307/524288), (6379/262144), (6031/262144)], ![(18435/1048576), (23007/1048576), (-218737/524288), (-853977/1048576)]]
  baseError := (129/31250)
  slopeError := ![(3869/62500), (39571/1000000), (9417/250000), (998/15625)]

/-- Both π endpoints and all four tangent directions of source seed 2689 fit the SC175 normal budget. -/
theorem valid2689 : checks FourierSeedReuse.Group05.seed2689 fit2689 = true := by decide +kernel

#print axioms valid2689
run_cmd do
  for a in ← Lean.collectAxioms ``valid2689 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2690. -/
def fit2690 : Fit where
  base := ![(-21551/262144), (-42233/1048576), (-45059/1048576), (7813/262144)]
  slope := ![![(32785/1048576), (-1141/65536), (-735181/1048576), (29/4096)], ![(-371281/1048576), (239939/524288), (-37325/1048576), (5221/524288)], ![(769455/1048576), (353603/524288), (247/16384), (1765/131072)], ![(3705/524288), (4219/262144), (-434043/1048576), (-26703/32768)]]
  baseError := (261/50000)
  slopeError := ![(56349/1000000), (53307/1000000), (10417/200000), (58361/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2690 fit the SC175 normal budget. -/
theorem valid2690 : checks FourierSeedReuse.Group05.seed2690 fit2690 = true := by decide +kernel

#print axioms valid2690
run_cmd do
  for a in ← Lean.collectAxioms ``valid2690 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2692. -/
def fit2692 : Fit where
  base := ![(-22715/1048576), (-60427/1048576), (41417/524288), (-45/16384)]
  slope := ![![(360255/524288), (-35553/1048576), (37015/1048576), (36795/1048576)], ![(-45949/131072), (-663847/1048576), (115071/262144), (-6161/1048576)], ![(-7183/32768), (-411257/1048576), (-162387/1048576), (34559/65536)], ![(-37713/262144), (-43077/131072), (-701541/1048576), (-325815/524288)]]
  baseError := (469/100000)
  slopeError := ![(13157/200000), (76641/1000000), (13687/500000), (32731/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2692 fit the SC175 normal budget. -/
theorem valid2692 : checks FourierSeedReuse.Group05.seed2692 fit2692 = true := by decide +kernel

#print axioms valid2692
run_cmd do
  for a in ← Lean.collectAxioms ``valid2692 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group05
