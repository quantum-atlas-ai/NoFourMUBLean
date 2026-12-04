module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group03
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group03

/-- Dyadic Fourier tangent coordinates of source seed 2677. -/
def fit2677 : Fit where
  base := ![(56283/1048576), (11925/1048576), (45031/524288), (25343/1048576)]
  slope := ![![(720393/1048576), (-18001/524288), (37655/1048576), (34205/1048576)], ![(184413/524288), (662253/1048576), (-458849/1048576), (1987/131072)], ![(229279/1048576), (207377/524288), (150459/1048576), (-558777/1048576)], ![(-75105/524288), (-171927/524288), (-705147/1048576), (-646665/1048576)]]
  baseError := (1087/250000)
  slopeError := ![(32043/500000), (24421/500000), (6119/125000), (23291/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2677 fit the SC175 normal budget. -/
theorem valid2677 : checks FourierSeedReuse.Group03.seed2677 fit2677 = true := by decide +kernel

#print axioms valid2677
run_cmd do
  for a in ← Lean.collectAxioms ``valid2677 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2678. -/
def fit2678 : Fit where
  base := ![(-49753/1048576), (-953/1048576), (52461/524288), (25399/524288)]
  slope := ![![(357955/524288), (-21781/524288), (21811/524288), (32645/1048576)], ![(-185807/524288), (-655873/1048576), (111317/262144), (-50213/1048576)], ![(-119533/524288), (-432075/1048576), (-63917/524288), (565099/1048576)], ![(-18355/131072), (-83135/262144), (-179481/262144), (-639531/1048576)]]
  baseError := (2357/500000)
  slopeError := ![(34383/500000), (61483/1000000), (48477/1000000), (45947/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2678 fit the SC175 normal budget. -/
theorem valid2678 : checks FourierSeedReuse.Group03.seed2678 fit2678 = true := by decide +kernel

#print axioms valid2678
run_cmd do
  for a in ← Lean.collectAxioms ``valid2678 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2679. -/
def fit2679 : Fit where
  base := ![(74325/1048576), (3377/131072), (80103/1048576), (495/1048576)]
  slope := ![![(723147/1048576), (-15565/524288), (8139/262144), (34763/1048576)], ![(363293/1048576), (663959/1048576), (-114407/262144), (1997/131072)], ![(-229523/1048576), (-413725/1048576), (-37841/262144), (279053/524288)], ![(-75111/524288), (-342333/1048576), (-352747/524288), (-161665/262144)]]
  baseError := (1369/250000)
  slopeError := ![(63221/1000000), (45839/1000000), (60239/1000000), (56383/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2679 fit the SC175 normal budget. -/
theorem valid2679 : checks FourierSeedReuse.Group03.seed2679 fit2679 = true := by decide +kernel

#print axioms valid2679
run_cmd do
  for a in ← Lean.collectAxioms ``valid2679 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2680. -/
def fit2680 : Fit where
  base := ![(84849/1048576), (42403/1048576), (59369/1048576), (91997/1048576)]
  slope := ![![(2271/524288), (740363/1048576), (-3325/131072), (34157/1048576)], ![(11563/1048576), (3633/65536), (28521/65536), (-395485/1048576)], ![(-14825/1048576), (-13273/1048576), (11285/16384), (756831/1048576)], ![(854241/1048576), (211193/524288), (2265/524288), (15255/1048576)]]
  baseError := (6249/1000000)
  slopeError := ![(62943/1000000), (28537/500000), (11271/200000), (64021/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2680 fit the SC175 normal budget. -/
theorem valid2680 : checks FourierSeedReuse.Group03.seed2680 fit2680 = true := by decide +kernel

#print axioms valid2680
run_cmd do
  for a in ← Lean.collectAxioms ``valid2680 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group03
