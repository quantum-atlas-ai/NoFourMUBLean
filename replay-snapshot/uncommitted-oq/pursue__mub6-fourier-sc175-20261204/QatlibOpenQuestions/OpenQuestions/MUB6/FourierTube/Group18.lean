module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group18
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group18

/-- Dyadic Fourier tangent coordinates of source seed 2750. -/
def fit2750 : Fit where
  base := ![(-31067/1048576), (-36473/1048576), (103353/1048576), (65461/1048576)]
  slope := ![![(7305/1048576), (-91681/131072), (41587/1048576), (-27565/1048576)], ![(-9557/524288), (-69785/1048576), (-429561/1048576), (423269/1048576)], ![(8013/524288), (3903/262144), (738733/1048576), (46459/65536)], ![(-426817/524288), (-431633/1048576), (5647/262144), (3447/1048576)]]
  baseError := (3249/1000000)
  slopeError := ![(70897/1000000), (25419/1000000), (5057/200000), (70981/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2750 fit the SC175 normal budget. -/
theorem valid2750 : checks FourierSeedReuse.Group18.seed2750 fit2750 = true := by decide +kernel

#print axioms valid2750
run_cmd do
  for a in ← Lean.collectAxioms ``valid2750 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2751. -/
def fit2751 : Fit where
  base := ![(-41177/1048576), (-52559/1048576), (3393/65536), (69835/1048576)]
  slope := ![![(-738099/1048576), (2291/1048576), (-23327/1048576), (13587/524288)], ![(50871/1048576), (221/16384), (-54395/131072), (418745/1048576)], ![(-3069/524288), (-6621/1048576), (-368127/524288), (-745501/1048576)], ![(-428717/1048576), (-854965/1048576), (-2673/1048576), (11341/1048576)]]
  baseError := (1599/500000)
  slopeError := ![(49601/1000000), (7409/200000), (18479/500000), (24907/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2751 fit the SC175 normal budget. -/
theorem valid2751 : checks FourierSeedReuse.Group18.seed2751 fit2751 = true := by decide +kernel

#print axioms valid2751
run_cmd do
  for a in ← Lean.collectAxioms ``valid2751 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2752. -/
def fit2752 : Fit where
  base := ![(-5533/65536), (291/65536), (-4825/262144), (18725/1048576)]
  slope := ![![(9085/262144), (38141/1048576), (-36299/1048576), (359933/524288)], ![(445833/1048576), (-43343/1048576), (-660665/1048576), (-45395/131072)], ![(133889/1048576), (-282125/524288), (13301/32768), (241297/1048576)], ![(-717293/1048576), (-320473/524288), (-332231/1048576), (-144983/1048576)]]
  baseError := (3151/1000000)
  slopeError := ![(7023/100000), (24781/500000), (47129/1000000), (20793/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2752 fit the SC175 normal budget. -/
theorem valid2752 : checks FourierSeedReuse.Group18.seed2752 fit2752 = true := by decide +kernel

#print axioms valid2752
run_cmd do
  for a in ← Lean.collectAxioms ``valid2752 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2753. -/
def fit2753 : Fit where
  base := ![(-44277/524288), (67/1048576), (3539/1048576), (35969/1048576)]
  slope := ![![(-37207/1048576), (-37309/1048576), (4627/131072), (-719585/1048576)], ![(-447407/1048576), (1221/32768), (165209/262144), (91159/262144)], ![(-137681/1048576), (562679/1048576), (-212221/524288), (-239713/1048576)], ![(715519/1048576), (80327/131072), (333613/1048576), (145945/1048576)]]
  baseError := (2/625)
  slopeError := ![(68229/1000000), (58413/1000000), (39381/1000000), (7279/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2753 fit the SC175 normal budget. -/
theorem valid2753 : checks FourierSeedReuse.Group18.seed2753 fit2753 = true := by decide +kernel

#print axioms valid2753
run_cmd do
  for a in ← Lean.collectAxioms ``valid2753 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group18
