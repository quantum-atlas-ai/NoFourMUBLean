import MUB6Joint.SecondArithmetic.Tangent
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed1Check.Extra01
open NoFourMUBs.KernelAtlas

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 93, 5, 95). -/
theorem check026 : tang2B cfg t2cfg 0 2702168028833778574 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.l.v).add T4_0.l.r.l.v).add T5_5.r.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.l T4_0.l.r.l T5_5.r.r.r) = true := by
  decide +kernel

#print axioms check026

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 95, 5, 95). -/
theorem check027 : tang2B cfg t2cfg 0 2706671817435360246 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_5.r.r.r.v).add T4_0.l.r.l.v).add T5_5.r.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_5.r.r.r T4_0.l.r.l T5_5.r.r.r) = true := by
  decide +kernel

#print axioms check027

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 99, 13, 95). -/
theorem check028 : tang2B cfg t2cfg 0 8511675509170534 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.r.l.v).add T5_5.r.r.r.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_6.l.l.r T4_0.r.r.l T5_5.r.r.r) = true := by
  decide +kernel

#print axioms check028

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 99, 11, 97). -/
theorem check029 : tang2B cfg t2cfg 0 7782531463992098 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.l.r.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_6.l.l.r T4_0.r.l.r T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check029

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 97, 13, 97). -/
theorem check030 : tang2B cfg t2cfg 0 8647804619452690 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.l.l.v).add T4_0.r.r.l.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.l.l T4_0.r.r.l T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check030

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 99, 13, 97). -/
theorem check031 : tang2B cfg t2cfg 0 8788512097591438 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.r.l.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.l.r T4_0.r.r.l T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check031

/-- Exact integer tangent check of the published seed-1 bin centred at (15, 1, 99, 13, 97). -/
theorem check032 : tang2B cfg t2cfg 0 7971419898028762 (((((cfg.W0.add T1_0.r.r.r.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.r.l.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.r T2_0.l.l.l T3_6.l.l.r T4_0.r.r.l T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check032

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 101, 13, 97). -/
theorem check033 : tang2B cfg t2cfg 0 8920432072634378 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.r.l.v).add T4_0.r.r.l.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.r.l T4_0.r.r.l T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check033

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 99, 15, 97). -/
theorem check034 : tang2B cfg t2cfg 0 103579286563393542 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.r.r.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.l.r T4_0.r.r.r T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check034

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 101, 15, 97). -/
theorem check035 : tang2B cfg t2cfg 0 279202105530691590 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.r.l.v).add T4_0.r.r.r.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.r.l T4_0.r.r.r T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check035

/-- Exact integer tangent check of the published seed-1 bin centred at (11, 1, 99, 17, 97). -/
theorem check036 : tang2B cfg t2cfg 0 508788667497914374 (((((cfg.W0.add T1_0.r.l.r.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_1.l.l.l.v).add T5_6.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.r T2_0.l.l.l T3_6.l.l.r T4_1.l.l.l T5_6.l.l.l) = true := by
  decide +kernel

#print axioms check036

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 99, 11, 99). -/
theorem check037 : tang2B cfg t2cfg 0 8524878247018702 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.l.r.v).add T5_6.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.l.r T4_0.r.l.r T5_6.l.l.r) = true := by
  decide +kernel

#print axioms check037

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 1, 99, 13, 99). -/
theorem check038 : tang2B cfg t2cfg 0 7799771551134186 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.l.v).add T3_6.l.l.r.v).add T4_0.r.r.l.v).add T5_6.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.l T3_6.l.l.r T4_0.r.r.l T5_6.l.l.r) = true := by
  decide +kernel

#print axioms check038

/-- Exact integer tangent check of the published seed-1 bin centred at (13, 3, 101, 15, 99). -/
theorem check039 : tang2B cfg t2cfg 0 7712012408685158 (((((cfg.W0.add T1_0.r.r.l.v).add T2_0.l.l.r.v).add T3_6.l.r.l.v).add T4_0.r.r.r.v).add T5_6.l.l.r.v)
    (rowv cfg.W0 T1_0.r.r.l T2_0.l.l.r T3_6.l.r.l T4_0.r.r.r T5_6.l.l.r) = true := by
  decide +kernel

#print axioms check039

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 143, 9, 143). -/
theorem check040 : tang2B cfg t2cfg 0 3030930625232042742 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_8.r.r.r.v).add T4_0.r.l.l.v).add T5_8.r.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_8.r.r.r T4_0.r.l.l T5_8.r.r.r) = true := by
  decide +kernel

#print axioms check040

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 5, 143, 11, 143). -/
theorem check041 : tang2B cfg t2cfg 0 3084973666196335186 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.r.l.v).add T3_8.r.r.r.v).add T4_0.r.l.r.v).add T5_8.r.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.r.l T3_8.r.r.r T4_0.r.l.r T5_8.r.r.r) = true := by
  decide +kernel

#print axioms check041

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 143, 11, 143). -/
theorem check042 : tang2B cfg t2cfg 0 3084973940969032710 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_8.r.r.r.v).add T4_0.r.l.r.v).add T5_8.r.r.r.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_8.r.r.r T4_0.r.l.r T5_8.r.r.r) = true := by
  decide +kernel

#print axioms check042

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 147, 11, 143). -/
theorem check043 : tang2B cfg t2cfg 0 4093820156806148094 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_9.l.l.r.v).add T4_0.r.l.r.v).add T5_8.r.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_9.l.l.r T4_0.r.l.r T5_8.r.r.r) = true := by
  decide +kernel

#print axioms check043

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 1, 149, 13, 143). -/
theorem check044 : tang2B cfg t2cfg 0 4189055000313667582 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.l.v).add T3_9.l.r.l.v).add T4_0.r.r.l.v).add T5_8.r.r.r.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.l T3_9.l.r.l T4_0.r.r.l T5_8.r.r.r) = true := by
  decide +kernel

#print axioms check044

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 143, 9, 145). -/
theorem check045 : tang2B cfg t2cfg 0 3152527883777092666 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_8.r.r.r.v).add T4_0.r.l.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_8.r.r.r T4_0.r.l.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check045

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 3, 145, 9, 145). -/
theorem check046 : tang2B cfg t2cfg 0 2864297950275148874 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.r.v).add T3_9.l.l.l.v).add T4_0.r.l.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.r T3_9.l.l.l T4_0.r.l.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check046

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 143, 11, 145). -/
theorem check047 : tang2B cfg t2cfg 0 3310154098573995170 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_8.r.r.r.v).add T4_0.r.l.r.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_8.r.r.r T4_0.r.l.r T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check047

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 5, 145, 11, 145). -/
theorem check048 : tang2B cfg t2cfg 0 2873304805924277042 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.l.v).add T3_9.l.l.l.v).add T4_0.r.l.r.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.l T3_9.l.l.l T4_0.r.l.r T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check048

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 7, 145, 13, 145). -/
theorem check049 : tang2B cfg t2cfg 0 3260614236078513270 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.r.r.v).add T3_9.l.l.l.v).add T4_0.r.r.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.r.r T3_9.l.l.l T4_0.r.r.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check049

/-- Exact integer tangent check of the published seed-1 bin centred at (7, 3, 149, 13, 145). -/
theorem check050 : tang2B cfg t2cfg 0 4197710557903867902 (((((cfg.W0.add T1_0.l.r.r.v).add T2_0.l.l.r.v).add T3_9.l.r.l.v).add T4_0.r.r.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.l.r.r T2_0.l.l.r T3_9.l.r.l T4_0.r.r.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check050

/-- Exact integer tangent check of the published seed-1 bin centred at (9, 1, 151, 13, 145). -/
theorem check051 : tang2B cfg t2cfg 0 3766402112020377174 (((((cfg.W0.add T1_0.r.l.l.v).add T2_0.l.l.l.v).add T3_9.l.r.r.v).add T4_0.r.r.l.v).add T5_9.l.l.l.v)
    (rowv cfg.W0 T1_0.r.l.l T2_0.l.l.l T3_9.l.r.r T4_0.r.r.l T5_9.l.l.l) = true := by
  decide +kernel

#print axioms check051

run_cmd do
  for decl in [``check026, ``check027, ``check028, ``check029, ``check030, ``check031, ``check032, ``check033, ``check034, ``check035, ``check036, ``check037, ``check038, ``check039, ``check040, ``check041, ``check042, ``check043, ``check044, ``check045, ``check046, ``check047, ``check048, ``check049, ``check050, ``check051] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"

end NoFourMUBs.KernelAtlas.Seed1Check.Extra01
