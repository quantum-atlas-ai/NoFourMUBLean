module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group10
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group10

/-- Dyadic Fourier tangent coordinates of source seed 2718. -/
def fit2718 : Fit where
  base := ![(-26113/1048576), (-52123/1048576), (75037/1048576), (-1865/131072)]
  slope := ![![(722549/1048576), (-16021/524288), (8277/262144), (35457/1048576)], ![(-363105/1048576), (-664505/1048576), (114273/262144), (-12355/1048576)], ![(-115593/524288), (-206935/524288), (-39909/262144), (69213/131072)], ![(-18767/131072), (-340629/1048576), (-704689/1048576), (-325615/524288)]]
  baseError := (1983/500000)
  slopeError := ![(64979/1000000), (1134/15625), (20809/1000000), (6357/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2718 fit the SC175 normal budget. -/
theorem valid2718 : checks FourierSeedReuse.Group10.seed2718 fit2718 = true := by decide +kernel

#print axioms valid2718
run_cmd do
  for a in ← Lean.collectAxioms ``valid2718 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2719. -/
def fit2719 : Fit where
  base := ![(-799/8192), (-19157/524288), (-14085/1048576), (15939/1048576)]
  slope := ![![(5089/131072), (-4025/262144), (-731729/1048576), (12327/1048576)], ![(404383/1048576), (-224671/524288), (24723/524288), (1239/524288)], ![(-23531/32768), (-728125/1048576), (-12833/524288), (-12351/524288)], ![(-11457/524288), (-9647/524288), (218473/524288), (426815/524288)]]
  baseError := (49/20000)
  slopeError := ![(13711/200000), (11427/500000), (20461/1000000), (69877/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2719 fit the SC175 normal budget. -/
theorem valid2719 : checks FourierSeedReuse.Group10.seed2719 fit2719 = true := by decide +kernel

#print axioms valid2719
run_cmd do
  for a in ← Lean.collectAxioms ``valid2719 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2720. -/
def fit2720 : Fit where
  base := ![(8357/131072), (33565/1048576), (34157/524288), (-81/1048576)]
  slope := ![![(726229/1048576), (-3311/131072), (27431/1048576), (7343/262144)], ![(22361/65536), (331775/524288), (-56635/131072), (6713/262144)], ![(-229921/1048576), (-210235/524288), (-147103/1048576), (279019/524288)], ![(-37627/262144), (-168177/524288), (-354909/524288), (-646935/1048576)]]
  baseError := (4163/1000000)
  slopeError := ![(53933/1000000), (7073/200000), (853/15625), (10209/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2720 fit the SC175 normal budget. -/
theorem valid2720 : checks FourierSeedReuse.Group10.seed2720 fit2720 = true := by decide +kernel

#print axioms valid2720
run_cmd do
  for a in ← Lean.collectAxioms ``valid2720 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2721. -/
def fit2721 : Fit where
  base := ![(-14077/524288), (-28871/1048576), (86253/1048576), (12577/1048576)]
  slope := ![![(720261/1048576), (-36411/1048576), (18613/524288), (34307/1048576)], ![(-366809/1048576), (-330881/524288), (453131/1048576), (-13147/524288)], ![(-233749/1048576), (-6567/16384), (-36937/262144), (558537/1048576)], ![(-37209/262144), (-84491/262144), (-710001/1048576), (-323579/524288)]]
  baseError := (2421/1000000)
  slopeError := ![(62431/1000000), (30787/500000), (3379/125000), (10731/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2721 fit the SC175 normal budget. -/
theorem valid2721 : checks FourierSeedReuse.Group10.seed2721 fit2721 = true := by decide +kernel

#print axioms valid2721
run_cmd do
  for a in ← Lean.collectAxioms ``valid2721 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group10
