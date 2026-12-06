module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group17
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group17

/-- Dyadic Fourier tangent coordinates of source seed 2746. -/
def fit2746 : Fit where
  base := ![(17747/1048576), (18713/524288), (91503/1048576), (-29/131072)]
  slope := ![![(89961/131072), (-36485/1048576), (36871/1048576), (4841/131072)], ![(-91157/262144), (-41331/65536), (224233/524288), (-38295/1048576)], ![(-239235/1048576), (-422549/1048576), (-67783/524288), (564491/1048576)], ![(-145409/1048576), (-334799/1048576), (-715317/1048576), (-641031/1048576)]]
  baseError := (1563/500000)
  slopeError := ![(17793/250000), (19713/500000), (52391/1000000), (45639/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2746 fit the SC175 normal budget. -/
theorem valid2746 : checks FourierSeedReuse.Group17.seed2746 fit2746 = true := by decide +kernel

#print axioms valid2746
run_cmd do
  for a in ← Lean.collectAxioms ``valid2746 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2747. -/
def fit2747 : Fit where
  base := ![(-36951/1048576), (-6143/131072), (31571/524288), (24229/524288)]
  slope := ![![(1351/524288), (-369147/524288), (12639/524288), (-2543/131072)], ![(-18265/1048576), (-48877/1048576), (-435587/1048576), (418593/1048576)], ![(-1357/262144), (-5499/1048576), (-735925/1048576), (-186493/262144)], ![(-855091/1048576), (-53627/131072), (13145/1048576), (-4969/1048576)]]
  baseError := (2667/1000000)
  slopeError := ![(44919/1000000), (34031/1000000), (34261/1000000), (8967/200000)]

/-- Both π endpoints and all four tangent directions of source seed 2747 fit the SC175 normal budget. -/
theorem valid2747 : checks FourierSeedReuse.Group17.seed2747 fit2747 = true := by decide +kernel

#print axioms valid2747
run_cmd do
  for a in ← Lean.collectAxioms ``valid2747 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2748. -/
def fit2748 : Fit where
  base := ![(-30329/524288), (-46371/1048576), (46601/1048576), (65467/1048576)]
  slope := ![![(-184465/262144), (3467/1048576), (-19729/1048576), (13037/524288)], ![(25117/524288), (5093/262144), (-208487/524288), (436855/1048576)], ![(1709/262144), (1623/262144), (186645/262144), (734793/1048576)], ![(-429517/1048576), (-854999/1048576), (-5189/1048576), (14909/1048576)]]
  baseError := (3371/1000000)
  slopeError := ![(11509/250000), (8417/200000), (21227/500000), (5737/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2748 fit the SC175 normal budget. -/
theorem valid2748 : checks FourierSeedReuse.Group17.seed2748 fit2748 = true := by decide +kernel

#print axioms valid2748
run_cmd do
  for a in ← Lean.collectAxioms ``valid2748 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2749. -/
def fit2749 : Fit where
  base := ![(-3171/1048576), (247/8192), (65643/1048576), (-37203/1048576)]
  slope := ![![(90661/131072), (-26579/1048576), (13247/524288), (35463/1048576)], ![(-352771/1048576), (-20719/32768), (55361/131072), (-22957/524288)], ![(-240615/1048576), (-106637/262144), (-17075/131072), (561781/1048576)], ![(18119/131072), (327363/1048576), (179757/262144), (321539/524288)]]
  baseError := (1581/500000)
  slopeError := ![(35101/500000), (10799/250000), (53177/1000000), (199/5000)]

/-- Both π endpoints and all four tangent directions of source seed 2749 fit the SC175 normal budget. -/
theorem valid2749 : checks FourierSeedReuse.Group17.seed2749 fit2749 = true := by decide +kernel

#print axioms valid2749
run_cmd do
  for a in ← Lean.collectAxioms ``valid2749 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group17
