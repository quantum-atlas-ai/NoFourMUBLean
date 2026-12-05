module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group23
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group23

/-- Dyadic Fourier tangent coordinates of source seed 2770. -/
def fit2770 : Fit where
  base := ![(-28567/524288), (-38717/524288), (-9533/524288), (-44503/1048576)]
  slope := ![![(-23335/1048576), (3967/131072), (4043/1048576), (-368407/524288)], ![(445335/1048576), (-408403/1048576), (831/1048576), (-46859/1048576)], ![(730375/1048576), (46959/65536), (2543/524288), (3437/524288)], ![(5093/1048576), (4799/1048576), (-427439/524288), (-430953/1048576)]]
  baseError := (707/250000)
  slopeError := ![(10699/200000), (30989/1000000), (30607/1000000), (54067/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2770 fit the SC175 normal budget. -/
theorem valid2770 : checks FourierSeedReuse.Group23.seed2770 fit2770 = true := by decide +kernel

#print axioms valid2770
run_cmd do
  for a in ← Lean.collectAxioms ``valid2770 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2771. -/
def fit2771 : Fit where
  base := ![(-4091/131072), (-8797/524288), (4727/65536), (25593/524288)]
  slope := ![![(4319/1048576), (-736923/1048576), (29893/1048576), (-5427/262144)], ![(-4917/524288), (-49541/1048576), (-208027/524288), (27387/65536)], ![(325/32768), (10017/1048576), (373659/524288), (734953/1048576)], ![(-213717/262144), (-107649/262144), (13063/1048576), (3137/1048576)]]
  baseError := (997/500000)
  slopeError := ![(51983/1000000), (22089/1000000), (21531/1000000), (52357/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2771 fit the SC175 normal budget. -/
theorem valid2771 : checks FourierSeedReuse.Group23.seed2771 fit2771 = true := by decide +kernel

#print axioms valid2771
run_cmd do
  for a in ← Lean.collectAxioms ``valid2771 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2772. -/
def fit2772 : Fit where
  base := ![(-5653/1048576), (24943/1048576), (11341/262144), (-31035/1048576)]
  slope := ![![(730707/1048576), (-18457/1048576), (18357/1048576), (6359/262144)], ![(-43185/131072), (-662469/1048576), (440101/1048576), (-53047/1048576)], ![(-118341/524288), (-433857/1048576), (-68501/524288), (558535/1048576)], ![(36855/262144), (321875/1048576), (180253/262144), (322967/524288)]]
  baseError := (1973/1000000)
  slopeError := ![(25933/500000), (31779/1000000), (10341/250000), (30393/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2772 fit the SC175 normal budget. -/
theorem valid2772 : checks FourierSeedReuse.Group23.seed2772 fit2772 = true := by decide +kernel

#print axioms valid2772
run_cmd do
  for a in ← Lean.collectAxioms ``valid2772 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2773. -/
def fit2773 : Fit where
  base := ![(-15541/524288), (-5799/1048576), (45653/1048576), (-30651/1048576)]
  slope := ![![(-730333/1048576), (9583/524288), (-19141/1048576), (-25437/1048576)], ![(-346821/1048576), (-663217/1048576), (221169/524288), (-5841/131072)], ![(235471/1048576), (53939/131072), (142289/1048576), (-69575/131072)], ![(-148071/1048576), (-323443/1048576), (-718587/1048576), (-648081/1048576)]]
  baseError := (1001/500000)
  slopeError := ![(51851/1000000), (22521/500000), (5829/200000), (7029/250000)]

/-- Both π endpoints and all four tangent directions of source seed 2773 fit the SC175 normal budget. -/
theorem valid2773 : checks FourierSeedReuse.Group23.seed2773 fit2773 = true := by decide +kernel

#print axioms valid2773
run_cmd do
  for a in ← Lean.collectAxioms ``valid2773 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group23
