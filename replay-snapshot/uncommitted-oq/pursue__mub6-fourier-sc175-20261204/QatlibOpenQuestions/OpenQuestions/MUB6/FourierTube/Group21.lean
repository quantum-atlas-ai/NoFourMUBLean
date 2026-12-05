module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Core
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group21
import Lean.Util.CollectAxioms

/-! Source tangent approximations for the original Fourier chart enclosures.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 64000
set_option maxHeartbeats 0
namespace QatlibOpenQuestions.MUB6.FourierTube.Group21

/-- Dyadic Fourier tangent coordinates of source seed 2762. -/
def fit2762 : Fit where
  base := ![(-8471/262144), (32125/1048576), (-13329/524288), (24007/1048576)]
  slope := ![![(-13811/1048576), (-20851/1048576), (7037/524288), (-366673/524288)], ![(-434625/1048576), (32765/524288), (82597/131072), (169997/524288)], ![(65855/524288), (-557895/1048576), (441651/1048576), (29725/131072)], ![(-725061/1048576), (-161279/262144), (-315715/1048576), (-36753/262144)]]
  baseError := (2639/1000000)
  slopeError := ![(11193/250000), (7697/250000), (44771/1000000), (4591/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2762 fit the SC175 normal budget. -/
theorem valid2762 : checks FourierSeedReuse.Group21.seed2762 fit2762 = true := by decide +kernel

#print axioms valid2762
run_cmd do
  for a in ← Lean.collectAxioms ``valid2762 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2763. -/
def fit2763 : Fit where
  base := ![(-8471/262144), (32125/1048576), (-13329/524288), (24007/1048576)]
  slope := ![![(-13811/1048576), (-20851/1048576), (7037/524288), (-366673/524288)], ![(-434625/1048576), (32765/524288), (82597/131072), (169997/524288)], ![(65855/524288), (-557895/1048576), (441651/1048576), (29725/131072)], ![(-725061/1048576), (-161279/262144), (-315715/1048576), (-36753/262144)]]
  baseError := (2639/1000000)
  slopeError := ![(11193/250000), (7697/250000), (44771/1000000), (4591/125000)]

/-- Both π endpoints and all four tangent directions of source seed 2763 fit the SC175 normal budget. -/
theorem valid2763 : checks FourierSeedReuse.Group21.seed2763 fit2763 = true := by decide +kernel

#print axioms valid2763
run_cmd do
  for a in ← Lean.collectAxioms ``valid2763 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2764. -/
def fit2764 : Fit where
  base := ![(-25357/524288), (-24127/1048576), (16725/524288), (-33319/1048576)]
  slope := ![![(-733145/1048576), (14429/1048576), (-7185/524288), (-10399/524288)], ![(-342261/1048576), (-663361/1048576), (440727/1048576), (-49135/1048576)], ![(58465/262144), (434601/1048576), (36127/262144), (-553649/1048576)], ![(-148949/1048576), (-79995/262144), (-718901/1048576), (-650211/1048576)]]
  baseError := (2671/1000000)
  slopeError := ![(5659/125000), (9721/200000), (27167/1000000), (35371/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2764 fit the SC175 normal budget. -/
theorem valid2764 : checks FourierSeedReuse.Group21.seed2764 fit2764 = true := by decide +kernel

#print axioms valid2764
run_cmd do
  for a in ← Lean.collectAxioms ``valid2764 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

/-- Dyadic Fourier tangent coordinates of source seed 2765. -/
def fit2765 : Fit where
  base := ![(-58375/1048576), (495/16384), (-1423/524288), (4087/524288)]
  slope := ![![(-24187/1048576), (-31185/1048576), (11989/524288), (-363613/524288)], ![(-223285/524288), (37057/1048576), (664111/1048576), (11007/32768)], ![(-145093/1048576), (69755/131072), (-424591/1048576), (-235565/1048576)], ![(357737/524288), (80933/131072), (82285/262144), (147711/1048576)]]
  baseError := (33/40000)
  slopeError := ![(3077/50000), (23559/500000), (32441/1000000), (25327/1000000)]

/-- Both π endpoints and all four tangent directions of source seed 2765 fit the SC175 normal budget. -/
theorem valid2765 : checks FourierSeedReuse.Group21.seed2765 fit2765 = true := by decide +kernel

#print axioms valid2765
run_cmd do
  for a in ← Lean.collectAxioms ``valid2765 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.FourierTube.Group21
