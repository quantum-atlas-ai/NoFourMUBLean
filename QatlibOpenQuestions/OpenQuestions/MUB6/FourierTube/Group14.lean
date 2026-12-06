module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group14
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group14

/-- Dyadic Fourier tangent coordinates of source seed 2734. -/
def fit2734 : Fit where
  base := ![(-28755/524288), (-81037/1048576), (68873/1048576), (31679/524288)]
  slope := ![![(-3127/131072), (31275/1048576), (1833/524288), (-368403/524288)], ![(-215303/524288), (52791/131072), (19503/1048576), (14697/262144)], ![(369117/524288), (742611/1048576), (1141/131072), (8879/1048576)], ![(899/262144), (-15525/1048576), (854523/1048576), (429265/1048576)]]
  baseError := (1259/250000)
  slopeError := ![(11353/200000), (50929/1000000), (3193/62500), (28487/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2734 fit the SC175 normal budget. -/
theorem valid2734 : checks FourierSeedReuse.Group14.seed2734 fit2734 = true := by decide +kernel

#print axioms valid2734
run_cmd do
  for a in ← Lean.collectAxioms ``valid2734 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2735. -/
def fit2735 : Fit where
  base := ![(32901/1048576), (16519/524288), (16041/262144), (-38573/1048576)]
  slope := ![![(-726061/1048576), (12589/524288), (-25565/1048576), (-17633/524288)], ![(-5525/16384), (-664879/1048576), (14003/32768), (-16629/524288)], ![(235785/1048576), (420233/1048576), (72397/524288), (-559515/1048576)], ![(-147069/1048576), (-331855/1048576), (-357111/524288), (-645845/1048576)]]
  baseError := (1559/500000)
  slopeError := ![(69837/1000000), (5227/125000), (2709/50000), (19683/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2735 fit the SC175 normal budget. -/
theorem valid2735 : checks FourierSeedReuse.Group14.seed2735 fit2735 = true := by decide +kernel

#print axioms valid2735
run_cmd do
  for a in ← Lean.collectAxioms ``valid2735 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2736. -/
def fit2736 : Fit where
  base := ![(-38579/1048576), (-19535/1048576), (44441/524288), (-4591/1048576)]
  slope := ![![(719129/1048576), (-18771/524288), (19007/524288), (19369/524288)], ![(-183017/524288), (-661949/1048576), (450319/1048576), (-30625/1048576)], ![(-14883/65536), (-420153/1048576), (-35931/262144), (280481/524288)], ![(-18319/131072), (-336445/1048576), (-712475/1048576), (-644509/1048576)]]
  baseError := (3209/1000000)
  slopeError := ![(70449/1000000), (6577/100000), (8353/250000), (323/10000)]

/-- Both π endpoints and all four tangent directions of source seed 2736 fit the SC175 normal budget. -/
theorem valid2736 : checks FourierSeedReuse.Group14.seed2736 fit2736 = true := by decide +kernel

#print axioms valid2736
run_cmd do
  for a in ← Lean.collectAxioms ``valid2736 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2737. -/
def fit2737 : Fit where
  base := ![(37597/1048576), (18837/1048576), (-23283/262144), (-22217/262144)]
  slope := ![![(1019/524288), (-737861/1048576), (-10457/524288), (16459/1048576)], ![(168113/262144), (344377/1048576), (-510409/1048576), (-366445/1048576)], ![(-28939/262144), (-26507/1048576), (-43413/131072), (247777/524288)], ![(513547/1048576), (256105/1048576), (296209/524288), (593639/1048576)]]
  baseError := (39/12500)
  slopeError := ![(35407/500000), (71151/1000000), (13817/500000), (22297/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2737 fit the SC175 normal budget. -/
theorem valid2737 : checks FourierSeedReuse.Group14.seed2737 fit2737 = true := by decide +kernel

#print axioms valid2737
run_cmd do
  for a in ← Lean.collectAxioms ``valid2737 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group14
