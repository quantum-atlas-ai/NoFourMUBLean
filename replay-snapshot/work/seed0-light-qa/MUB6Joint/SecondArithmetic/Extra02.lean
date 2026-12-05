import MUB6Joint.SecondArithmetic.Tangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Check.Extra02
open NoFourMUBs.KernelAtlas

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 145, 15, 145). -/
theorem check052 : tang2B cfg t2cfg 0 211094141611802630 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_0.r.r.r.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.l T4_0.r.r.r T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check052

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 151, 15, 145). -/
theorem check053 : tang2B cfg t2cfg 0 4238770350604939262 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.l.r.r.v).add T4_0.r.r.r.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.l.r.r T4_0.r.r.r T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check053

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 147, 21, 145). -/
theorem check054 : tang2B cfg t2cfg 0 1922126652065792618 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.l.l.r.v).add T4_1.l.r.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.l.l.r T4_1.l.r.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check054

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 145, 9, 147). -/
theorem check055 : tang2B cfg t2cfg 0 2769722169210059746 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.l.l.l.v).add T4_0.r.l.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.l.l.l T4_0.r.l.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check055

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 145, 11, 147). -/
theorem check056 : tang2B cfg t2cfg 0 3071463413135563786 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_9.l.l.l.v).add T4_0.r.l.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_9.l.l.l T4_0.r.l.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check056

/-- Exact integer tangent check of the published seed-1 bin centred at (3, 1, 145, 13, 147). -/
theorem check057 : tang2B cfg t2cfg 0 3877607233895026094 (((((cfg.W0.add T1_0.l.l.r.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_0.r.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.l.r T2_0.l.l.l T3_9.l.l.l T4_0.r.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check057

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 5, 145, 13, 147). -/
theorem check058 : tang2B cfg t2cfg 0 3499304943092497626 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.l.v).add T4_0.r.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.l T3_9.l.l.l T4_0.r.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check058

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 7, 145, 13, 147). -/
theorem check059 : tang2B cfg t2cfg 0 3224585336013970454 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.r.v).add T3_9.l.l.l.v).add T4_0.r.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.r T3_9.l.l.l T4_0.r.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check059

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 3, 147, 13, 147). -/
theorem check060 : tang2B cfg t2cfg 0 4062255136457076478 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.r.v).add T3_9.l.l.r.v).add T4_0.r.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.r T3_9.l.l.r T4_0.r.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check060

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 5, 147, 13, 147). -/
theorem check061 : tang2B cfg t2cfg 0 3810053476005174842 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.r.v).add T4_0.r.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.l T3_9.l.l.r T4_0.r.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check061

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 1, 149, 15, 147). -/
theorem check062 : tang2B cfg t2cfg 0 4378109255740882870 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.l.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.l T3_9.l.r.l T4_0.r.r.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check062

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 151, 15, 147). -/
theorem check063 : tang2B cfg t2cfg 0 4297339075729698782 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_9.l.r.r.v).add T4_0.r.r.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_9.l.r.r T4_0.r.r.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check063

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 151, 15, 147). -/
theorem check064 : tang2B cfg t2cfg 0 4306095762544316414 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_9.l.r.r.v).add T4_0.r.r.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_9.l.r.r T4_0.r.r.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check064

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 153, 15, 147). -/
theorem check065 : tang2B cfg t2cfg 0 4005571811189714482 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_9.r.l.l.v).add T4_0.r.r.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_9.r.l.l T4_0.r.r.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check065

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 1, 153, 15, 147). -/
theorem check066 : tang2B cfg t2cfg 0 4058951550234615706 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.l.l.v).add T3_9.r.l.l.v).add T4_0.r.r.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.l.l T3_9.r.l.l T4_0.r.r.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check066

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 145, 17, 147). -/
theorem check067 : tang2B cfg t2cfg 0 161906342447067142 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_1.l.l.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.l T4_1.l.l.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check067

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 153, 17, 147). -/
theorem check068 : tang2B cfg t2cfg 0 4342673855698296770 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.r.l.l.v).add T4_1.l.l.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.r.l.l T4_1.l.l.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check068

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 5, 147, 19, 147). -/
theorem check069 : tang2B cfg t2cfg 0 630333132141608966 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.r.l T3_9.l.l.r T4_1.l.l.r T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check069

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 5, 149, 21, 147). -/
theorem check070 : tang2B cfg t2cfg 0 950009106724675590 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.r.l.v).add T3_9.l.r.l.v).add T4_1.l.r.l.v).add T5_9.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.r.l T3_9.l.r.l T4_1.l.r.l T5_9.l.l.r) = true := by
  decide +kernel

#print axioms check070

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 1, 147, 13, 149). -/
theorem check071 : tang2B cfg t2cfg 0 4318960353632788414 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.l.v).add T3_9.l.l.r.v).add T4_0.r.r.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.l T3_9.l.l.r T4_0.r.r.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check071

/-- Exact integer tangent check of the published seed-1 bin centred at (5, 1, 149, 15, 149). -/
theorem check072 : tang2B cfg t2cfg 0 4436515412192526314 (((((cfg.W0.add T1_0.l.r.l.v).add T2_0.l.l.l.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.l.r.l T2_0.l.l.l T3_9.l.r.l T4_0.r.r.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check072

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 5, 149, 15, 149). -/
theorem check073 : tang2B cfg t2cfg 0 4341495978466254846 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.l.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.l T3_9.l.r.l T4_0.r.r.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check073

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 7, 149, 15, 149). -/
theorem check074 : tang2B cfg t2cfg 0 3891118226272456338 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.r.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.r T3_9.l.r.l T4_0.r.r.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check074

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 151, 15, 149). -/
theorem check075 : tang2B cfg t2cfg 0 4328521453277581310 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_9.l.r.r.v).add T4_0.r.r.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_9.l.r.r T4_0.r.r.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check075

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 1, 153, 15, 149). -/
theorem check076 : tang2B cfg t2cfg 0 4139932862247911402 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.l.l.v).add T3_9.r.l.l.v).add T4_0.r.r.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.l.l T3_9.r.l.l T4_0.r.r.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check076

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 141, 17, 149). -/
theorem check077 : tang2B cfg t2cfg 0 832849279536578638 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_8.r.r.l.v).add T4_1.l.l.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_8.r.r.l T4_1.l.l.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check077

run_cmd do
  for decl in [``check052, ``check053, ``check054, ``check055, ``check056, ``check057, ``check058, ``check059, ``check060, ``check061, ``check062, ``check063, ``check064, ``check065, ``check066, ``check067, ``check068, ``check069, ``check070, ``check071, ``check072, ``check073, ``check074, ``check075, ``check076, ``check077] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.Extra02
