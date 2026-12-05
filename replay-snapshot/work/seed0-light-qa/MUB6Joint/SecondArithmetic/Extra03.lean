import MUB6Joint.SecondArithmetic.Tangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Check.Extra03
open NoFourMUBs.KernelAtlas

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 1, 141, 17, 149). -/
theorem check078 : tang2B cfg t2cfg 0 589879427890429958 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.l.l.v).add T3_8.r.r.l.v).add T4_1.l.l.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.l.l T3_8.r.r.l T4_1.l.l.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check078

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 153, 17, 149). -/
theorem check079 : tang2B cfg t2cfg 0 4387586796863934458 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.r.l.l.v).add T4_1.l.l.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.r.l.l T4_1.l.l.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check079

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 153, 17, 149). -/
theorem check080 : tang2B cfg t2cfg 0 4364831476156715006 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_9.r.l.l.v).add T4_1.l.l.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_9.r.l.l T4_1.l.l.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check080

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 5, 143, 19, 149). -/
theorem check081 : tang2B cfg t2cfg 0 814883379814555654 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.r.l.v).add T3_8.r.r.r.v).add T4_1.l.l.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.r.l T3_8.r.r.r T4_1.l.l.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check081

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 5, 147, 19, 149). -/
theorem check082 : tang2B cfg t2cfg 0 463708699160371206 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.r.l T3_9.l.l.r T4_1.l.l.r T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check082

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 5, 147, 21, 149). -/
theorem check083 : tang2B cfg t2cfg 0 760923966263455750 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.r.v).add T4_1.l.r.l.v).add T5_9.l.r.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.r.l T3_9.l.l.r T4_1.l.r.l T5_9.l.r.l) = true := by
  decide +kernel

#print axioms check083

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 149, 13, 151). -/
theorem check084 : tang2B cfg t2cfg 0 3566858915964747282 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_9.l.r.l.v).add T4_0.r.r.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_9.l.r.l T4_0.r.r.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check084

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 5, 149, 15, 151). -/
theorem check085 : tang2B cfg t2cfg 0 4323463966371430334 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.l.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.l T3_9.l.r.l T4_0.r.r.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check085

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 7, 149, 15, 151). -/
theorem check086 : tang2B cfg t2cfg 0 3828067745648700954 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.r.v).add T3_9.l.r.l.v).add T4_0.r.r.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.r T3_9.l.r.l T4_0.r.r.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check086

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 1, 143, 17, 151). -/
theorem check087 : tang2B cfg t2cfg 0 423250558275170310 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.l.l.v).add T3_8.r.r.r.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.l.l T3_8.r.r.r T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check087

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 143, 17, 151). -/
theorem check088 : tang2B cfg t2cfg 0 8559212623241246 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_8.r.r.r.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_8.r.r.r T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check088

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 145, 17, 151). -/
theorem check089 : tang2B cfg t2cfg 0 8515700061655406 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.l T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check089

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 147, 17, 151). -/
theorem check090 : tang2B cfg t2cfg 0 8603334524342278 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.r.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.r T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check090

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 7, 149, 17, 151). -/
theorem check091 : tang2B cfg t2cfg 0 4251406239332273970 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.r.v).add T3_9.l.r.l.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.r T3_9.l.r.l T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check091

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 9, 149, 17, 151). -/
theorem check092 : tang2B cfg t2cfg 0 3701966835940797814 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.r.l.l.v).add T3_9.l.r.l.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.r.l.l T3_9.l.r.l T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check092

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 7, 151, 17, 151). -/
theorem check093 : tang2B cfg t2cfg 0 4368750466570608638 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.r.v).add T3_9.l.r.r.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.r T3_9.l.r.r T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check093

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 5, 153, 17, 151). -/
theorem check094 : tang2B cfg t2cfg 0 4310854212784394238 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.r.l.v).add T3_9.r.l.l.v).add T4_1.l.l.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.r.l T3_9.r.l.l T4_1.l.l.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check094

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 145, 19, 151). -/
theorem check095 : tang2B cfg t2cfg 0 544759864480043014 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_1.l.l.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_9.l.l.l T4_1.l.l.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check095

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 147, 19, 151). -/
theorem check096 : tang2B cfg t2cfg 0 396049022830788614 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.r T4_1.l.l.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check096

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 3, 147, 19, 151). -/
theorem check097 : tang2B cfg t2cfg 0 333262541036917022 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.r.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.r T3_9.l.l.r T4_1.l.l.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check097

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 5, 155, 19, 151). -/
theorem check098 : tang2B cfg t2cfg 0 4464363258605977598 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.r.l.v).add T3_9.r.l.r.v).add T4_1.l.l.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.r.l T3_9.r.l.r T4_1.l.l.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check098

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 5, 147, 21, 151). -/
theorem check099 : tang2B cfg t2cfg 0 616892302550917126 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.r.l.v).add T3_9.l.l.r.v).add T4_1.l.r.l.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.r.l T3_9.l.l.r T4_1.l.r.l T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check099

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 9, 149, 23, 151). -/
theorem check100 : tang2B cfg t2cfg 0 873610417513377798 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.r.l.l.v).add T3_9.l.r.l.v).add T4_1.l.r.r.v).add T5_9.l.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.r.l.l T3_9.l.r.l T4_1.l.r.r T5_9.l.r.r) = true := by
  decide +kernel

#print axioms check100

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 145, 17, 153). -/
theorem check101 : tang2B cfg t2cfg 0 22421657565659142 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_9.l.l.l.v).add T4_1.l.l.l.v).add T5_9.r.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_9.l.l.l T4_1.l.l.l T5_9.r.l.l) = true := by
  decide +kernel

#print axioms check101

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 147, 19, 153). -/
theorem check102 : tang2B cfg t2cfg 0 211401403832778758 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.r.l.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_9.l.l.r T4_1.l.l.r T5_9.r.l.l) = true := by
  decide +kernel

#print axioms check102

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 3, 147, 19, 153). -/
theorem check103 : tang2B cfg t2cfg 0 99075278960337254 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.r.v).add T3_9.l.l.r.v).add T4_1.l.l.r.v).add T5_9.r.l.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.r T3_9.l.l.r T4_1.l.l.r T5_9.r.l.l) = true := by
  decide +kernel

#print axioms check103

run_cmd do
  for decl in [``check078, ``check079, ``check080, ``check081, ``check082, ``check083, ``check084, ``check085, ``check086, ``check087, ``check088, ``check089, ``check090, ``check091, ``check092, ``check093, ``check094, ``check095, ``check096, ``check097, ``check098, ``check099, ``check100, ``check101, ``check102, ``check103] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.Extra03
