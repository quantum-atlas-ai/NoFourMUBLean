import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7 : run_root T3_7 suffix14187 = some suffix14200 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2792239574865692834, 2684153475875006410, 2918340974879540118, 3333595198732001286, 3090651254052012038, 4337139936358348306, 3832569952881853406, 3535807366591201694, 3206569260417959714, 3323662516167009602, 3607502057208834194, 0, 2289915698888716286] ++ tail) = some tail from by
      intro tail
      rfl) suffix14200
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14200 = some suffix14231 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 3442652883631923206, 3580368776474101010, 3805548122594444442, 4185824484652474374, 4608120636715733954, 4077897831388549886, 4499585993314787774, 3878815059675160582, 3898403408557643314, 3243798179426286258, 0, 0, 4075815975539352818, 0, 3511013313797298954, 0, 3589373764832110338, 3796934828363237226, 3018968666560981346, 0, 3627262479671043586, 3931273044177702314, 3137126583317392790, 0, 0, 0, 0, 548122901688978410, 7646811891194802, 7770313751271874] ++ tail) = some tail from by
      intro tail
      rfl) suffix14231
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix14231 = some suffix14250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3859591171653633650, 4508108715385668778, 0, 4608191224197145486, 4608547363204399174, 4610067665712051450, 0, 0, 0, 3860860322631608218, 0, 3726966194026890682, 13, 13, 0, 0, 0, 0, 7356524920171170] ++ tail) = some tail from by
      intro tail
      rfl) suffix14250
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14250 = some suffix14257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 2354151159232776306, 0, 7232015169308962, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14257
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix14257 = some suffix14266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 1210672261026752314, 8009717904165002, 7626444518647962, 1849229032129063354, 7679967813560602, 0, 0, 2794413207398148882] ++ tail) = some tail from by
      intro tail
      rfl) suffix14266
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_7.v) T1_6 T2_7 L3 L4 L5 suffix0 = some suffix14266 := by
  have h12 : allH [] run_root suffix14266 = some suffix14266 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
