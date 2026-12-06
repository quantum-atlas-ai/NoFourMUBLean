module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group12
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group12

/-- Dyadic Fourier tangent coordinates of source seed 2726. -/
def fit2726 : Fit where
  base := ![(60777/1048576), (21465/1048576), (80493/1048576), (16489/524288)]
  slope := ![![(180787/262144), (-31949/1048576), (33281/1048576), (3521/131072)], ![(364567/1048576), (330817/524288), (-227837/524288), (24439/1048576)], ![(-228443/1048576), (-420661/1048576), (-146787/1048576), (279257/524288)], ![(-150949/1048576), (-339245/1048576), (-22129/32768), (-323423/524288)]]
  baseError := (123/31250)
  slopeError := ![(3501/62500), (41017/1000000), (23793/500000), (48373/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2726 fit the SC175 normal budget. -/
theorem valid2726 : checks FourierSeedReuse.Group12.seed2726 fit2726 = true := by decide +kernel

#print axioms valid2726
run_cmd do
  for a in ← Lean.collectAxioms ``valid2726 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2727. -/
def fit2727 : Fit where
  base := ![(-51559/524288), (-51187/1048576), (2099/1048576), (-523/1048576)]
  slope := ![![(42547/1048576), (-5263/262144), (-732133/1048576), (2673/262144)], ![(427647/1048576), (-6657/16384), (15273/262144), (11907/1048576)], ![(185017/262144), (371113/524288), (21425/1048576), (10505/524288)], ![(-6183/262144), (-12071/1048576), (13595/32768), (426841/524288)]]
  baseError := (113/500000)
  slopeError := ![(69369/1000000), (469/100000), (1149/500000), (34719/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2727 fit the SC175 normal budget. -/
theorem valid2727 : checks FourierSeedReuse.Group12.seed2727 fit2727 = true := by decide +kernel

#print axioms valid2727
run_cmd do
  for a in ← Lean.collectAxioms ``valid2727 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2728. -/
def fit2728 : Fit where
  base := ![(-63361/1048576), (-8015/262144), (-51329/1048576), (21635/1048576)]
  slope := ![![(24315/1048576), (-3429/262144), (-368681/524288), (5379/1048576)], ![(93611/262144), (-119405/262144), (12669/524288), (-803/65536)], ![(768329/1048576), (708959/1048576), (10697/1048576), (8905/1048576)], ![(-1993/1048576), (-14201/1048576), (432675/1048576), (53451/65536)]]
  baseError := (1873/500000)
  slopeError := ![(829/20000), (5139/100000), (12699/250000), (42811/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2728 fit the SC175 normal budget. -/
theorem valid2728 : checks FourierSeedReuse.Group12.seed2728 fit2728 = true := by decide +kernel

#print axioms valid2728
run_cmd do
  for a in ← Lean.collectAxioms ``valid2728 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2729. -/
def fit2729 : Fit where
  base := ![(-18725/1048576), (4825/262144), (5533/65536), (-291/65536)]
  slope := ![![(359933/524288), (-36299/1048576), (9085/262144), (38141/1048576)], ![(-45395/131072), (-660665/1048576), (445833/1048576), (-43343/1048576)], ![(-241297/1048576), (-13301/32768), (-133889/1048576), (282125/524288)], ![(-144983/1048576), (-332231/1048576), (-717293/1048576), (-320473/524288)]]
  baseError := (3151/1000000)
  slopeError := ![(7023/100000), (24781/500000), (47129/1000000), (20793/500000)]

/-- Both π endpoints and all four tangent directions of source seed 2729 fit the SC175 normal budget. -/
theorem valid2729 : checks FourierSeedReuse.Group12.seed2729 fit2729 = true := by decide +kernel

#print axioms valid2729
run_cmd do
  for a in ← Lean.collectAxioms ``valid2729 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group12
