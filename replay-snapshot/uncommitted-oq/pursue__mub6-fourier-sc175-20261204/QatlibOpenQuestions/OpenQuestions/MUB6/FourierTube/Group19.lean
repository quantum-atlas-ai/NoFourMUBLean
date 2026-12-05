module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group19
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group19

/-- Dyadic Fourier tangent coordinates of source seed 2754. -/
def fit2754 : Fit where
  base := ![(-66059/1048576), (36771/1048576), (-1963/524288), (7777/262144)]
  slope := ![![(3443/131072), (35523/1048576), (-13799/524288), (181183/262144)], ![(221983/524288), (-42163/1048576), (-663251/1048576), (-354019/1048576)], ![(69993/524288), (-140139/262144), (425411/1048576), (30031/131072)], ![(89709/131072), (40275/65536), (82065/262144), (72641/524288)]]
  baseError := (3157/1000000)
  slopeError := ![(35129/500000), (56023/1000000), (843/20000), (4611/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2754 fit the SC175 normal budget. -/
theorem valid2754 : checks FourierSeedReuse.Group19.seed2754 fit2754 = true := by decide +kernel

#print axioms valid2754
run_cmd do
  for a in ← Lean.collectAxioms ``valid2754 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2755. -/
def fit2755 : Fit where
  base := ![(-32905/524288), (-102945/1048576), (-35497/1048576), (-30843/1048576)]
  slope := ![![(-6553/262144), (43679/1048576), (8359/1048576), (-366453/524288)], ![(-212081/524288), (214393/524288), (8445/1048576), (32269/524288)], ![(46429/65536), (739215/1048576), (13153/1048576), (14689/1048576)], ![(-7905/1048576), (-4371/262144), (426929/524288), (433423/1048576)]]
  baseError := (127/40000)
  slopeError := ![(17417/250000), (27627/1000000), (27347/1000000), (69797/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2755 fit the SC175 normal budget. -/
theorem valid2755 : checks FourierSeedReuse.Group19.seed2755 fit2755 = true := by decide +kernel

#print axioms valid2755
run_cmd do
  for a in ← Lean.collectAxioms ``valid2755 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2756. -/
def fit2756 : Fit where
  base := ![(-90975/1048576), (1137/1048576), (-301/16384), (18097/1048576)]
  slope := ![![(18679/524288), (9609/262144), (-18641/524288), (719283/1048576)], ![(446237/1048576), (-42853/1048576), (-660447/1048576), (-364277/1048576)], ![(66855/524288), (-564509/1048576), (425361/1048576), (241233/1048576)], ![(-358517/524288), (-640747/1048576), (-83207/262144), (-72505/524288)]]
  baseError := (3117/1000000)
  slopeError := ![(14129/200000), (12463/250000), (46959/1000000), (41783/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2756 fit the SC175 normal budget. -/
theorem valid2756 : checks FourierSeedReuse.Group19.seed2756 fit2756 = true := by decide +kernel

#print axioms valid2756
run_cmd do
  for a in ← Lean.collectAxioms ``valid2756 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2757. -/
def fit2757 : Fit where
  base := ![(-20289/1048576), (18123/1048576), (-90377/1048576), (-91/1024)]
  slope := ![![(-369131/524288), (9/8192), (8477/524288), (-10321/524288)], ![(-85851/262144), (-167217/262144), (44093/131072), (520631/1048576)], ![(36331/1048576), (8463/65536), (-505113/1048576), (333283/1048576)], ![(-254929/1048576), (-513367/1048576), (-296925/524288), (-36973/65536)]]
  baseError := (201/62500)
  slopeError := ![(7149/100000), (6471/100000), (28843/1000000), (37807/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2757 fit the SC175 normal budget. -/
theorem valid2757 : checks FourierSeedReuse.Group19.seed2757 fit2757 = true := by decide +kernel

#print axioms valid2757
run_cmd do
  for a in ← Lean.collectAxioms ``valid2757 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group19
