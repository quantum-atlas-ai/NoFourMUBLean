module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group15
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group15

/-- Dyadic Fourier tangent coordinates of source seed 2738. -/
def fit2738 : Fit where
  base := ![(1733/524288), (17391/524288), (65629/1048576), (-37273/1048576)]
  slope := ![![(-362691/524288), (825/32768), (-3295/131072), (-35491/1048576)], ![(-176403/524288), (-663187/1048576), (443309/1048576), (-45005/1048576)], ![(-240179/1048576), (-212993/524288), (-68529/524288), (561715/1048576)], ![(72553/524288), (5121/16384), (718689/1048576), (643201/1048576)]]
  baseError := (3151/1000000)
  slopeError := ![(70217/1000000), (10359/250000), (849/15625), (8011/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2738 fit the SC175 normal budget. -/
theorem valid2738 : checks FourierSeedReuse.Group15.seed2738 fit2738 = true := by decide +kernel

#print axioms valid2738
run_cmd do
  for a in ← Lean.collectAxioms ``valid2738 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2739. -/
def fit2739 : Fit where
  base := ![(-91671/1048576), (-245/524288), (18325/1048576), (37367/1048576)]
  slope := ![![(19585/524288), (38871/1048576), (-38661/1048576), (359245/524288)], ![(56323/131072), (-961/32768), (-330783/524288), (-91821/262144)], ![(143061/1048576), (-280677/524288), (210115/524288), (119041/524288)], ![(-44525/65536), (-644177/1048576), (-84239/262144), (-146591/1048576)]]
  baseError := (3113/1000000)
  slopeError := ![(70501/1000000), (65289/1000000), (3399/100000), (15903/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2739 fit the SC175 normal budget. -/
theorem valid2739 : checks FourierSeedReuse.Group15.seed2739 fit2739 = true := by decide +kernel

#print axioms valid2739
run_cmd do
  for a in ← Lean.collectAxioms ``valid2739 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2740. -/
def fit2740 : Fit where
  base := ![(37991/1048576), (19117/1048576), (88579/1048576), (-4743/1048576)]
  slope := ![![(720325/1048576), (-35291/1048576), (18191/524288), (19573/524288)], ![(182965/524288), (663429/1048576), (-113765/262144), (21267/1048576)], ![(116985/524288), (207291/524288), (36873/262144), (-280363/524288)], ![(36923/262144), (170343/524288), (708779/1048576), (645079/1048576)]]
  baseError := (197/62500)
  slopeError := ![(71229/1000000), (12027/250000), (47989/1000000), (8167/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2740 fit the SC175 normal budget. -/
theorem valid2740 : checks FourierSeedReuse.Group15.seed2740 fit2740 = true := by decide +kernel

#print axioms valid2740
run_cmd do
  for a in ← Lean.collectAxioms ``valid2740 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2741. -/
def fit2741 : Fit where
  base := ![(-69211/1048576), (-5471/1048576), (7095/131072), (-12361/524288)]
  slope := ![![(-727309/1048576), (24373/1048576), (-11975/524288), (-3593/131072)], ![(-5461/16384), (-330187/524288), (109401/262144), (-58477/1048576)], ![(241677/1048576), (218325/524288), (131721/1048576), (-560081/1048576)], ![(-36347/262144), (-321443/1048576), (-722225/1048576), (-642723/1048576)]]
  baseError := (2537/500000)
  slopeError := ![(56333/1000000), (1791/31250), (50413/1000000), (5251/100000)]

/-- Both π endpoints and all four tangent directions of source seed 2741 fit the SC175 normal budget. -/
theorem valid2741 : checks FourierSeedReuse.Group15.seed2741 fit2741 = true := by decide +kernel

#print axioms valid2741
run_cmd do
  for a in ← Lean.collectAxioms ``valid2741 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group15
