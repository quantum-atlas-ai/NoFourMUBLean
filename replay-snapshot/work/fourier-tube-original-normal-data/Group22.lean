module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group22
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group22

/-- Dyadic Fourier tangent coordinates of source seed 2766. -/
def fit2766 : Fit where
  base := ![(-24051/524288), (-355/16384), (56515/1048576), (38069/524288)]
  slope := ![![(-736815/1048576), (255/65536), (-1459/65536), (31149/1048576)], ![(58521/1048576), (21819/1048576), (-204501/524288), (111109/262144)], ![(-3837/524288), (-3803/524288), (-751257/1048576), (-365185/524288)], ![(214793/524288), (854619/1048576), (4369/1048576), (-2165/131072)]]
  baseError := (3001/1000000)
  slopeError := ![(53861/1000000), (253/8000), (6417/200000), (1673/31250)]

/-- Both π endpoints and all four tangent directions of source seed 2766 fit the SC175 normal budget. -/
theorem valid2766 : checks FourierSeedReuse.Group22.seed2766 fit2766 = true := by decide +kernel

#print axioms valid2766
run_cmd do
  for a in ← Lean.collectAxioms ``valid2766 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2767. -/
def fit2767 : Fit where
  base := ![(-8871/524288), (-16417/524288), (75047/1048576), (12553/262144)]
  slope := ![![(1265/262144), (-368277/524288), (3831/131072), (-20777/1048576)], ![(-17085/1048576), (-26707/524288), (-437423/1048576), (208359/524288)], ![(5115/524288), (5063/524288), (734897/1048576), (373685/524288)], ![(854773/1048576), (430805/1048576), (-1075/65536), (-145/1048576)]]
  baseError := (991/500000)
  slopeError := ![(1299/25000), (10651/500000), (21631/1000000), (25877/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2767 fit the SC175 normal budget. -/
theorem valid2767 : checks FourierSeedReuse.Group22.seed2767 fit2767 = true := by decide +kernel

#print axioms valid2767
run_cmd do
  for a in ← Lean.collectAxioms ``valid2767 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2768. -/
def fit2768 : Fit where
  base := ![(48027/1048576), (25099/1048576), (56015/1048576), (37815/524288)]
  slope := ![![(-1485/524288), (-23139/32768), (6025/262144), (-29299/1048576)], ![(-10017/1048576), (-51119/1048576), (-443373/1048576), (51301/131072)], ![(-8877/1048576), (-8063/1048576), (22859/32768), (375107/524288)], ![(-854849/1048576), (-424279/1048576), (-717/524288), (-1385/131072)]]
  baseError := (1487/500000)
  slopeError := ![(6611/125000), (8097/250000), (31939/1000000), (53313/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2768 fit the SC175 normal budget. -/
theorem valid2768 : checks FourierSeedReuse.Group22.seed2768 fit2768 = true := by decide +kernel

#print axioms valid2768
run_cmd do
  for a in ← Lean.collectAxioms ``valid2768 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2769. -/
def fit2769 : Fit where
  base := ![(-4091/131072), (-8797/524288), (4727/65536), (25593/524288)]
  slope := ![![(4319/1048576), (-736923/1048576), (29893/1048576), (-5427/262144)], ![(-4917/524288), (-49541/1048576), (-208027/524288), (27387/65536)], ![(325/32768), (10017/1048576), (373659/524288), (734953/1048576)], ![(-213717/262144), (-107649/262144), (13063/1048576), (3137/1048576)]]
  baseError := (997/500000)
  slopeError := ![(51983/1000000), (22089/1000000), (21531/1000000), (52357/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2769 fit the SC175 normal budget. -/
theorem valid2769 : checks FourierSeedReuse.Group22.seed2769 fit2769 = true := by decide +kernel

#print axioms valid2769
run_cmd do
  for a in ← Lean.collectAxioms ``valid2769 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group22
