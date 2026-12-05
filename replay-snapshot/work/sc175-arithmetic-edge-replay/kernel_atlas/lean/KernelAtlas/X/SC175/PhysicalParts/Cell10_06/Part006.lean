import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_06.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.l T5_7.r suffix7773 = some suffix7787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.l T5_7.r ([0, 2866130350001389566, 2695143278411890686, 1983082570129063934, 1, 3189311993887391742, 2423023578260140030, 2632505560617275390, 2991382558077681662, 2008886244675809278, 2389416923093839870, 1605298771059126270, 3698578834170322614, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7787
  | decide +kernel

theorem ok_root_8_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.l suffix7787 = some suffix7788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.l ([3300105943816179710] ++ tail) = some tail from by
      intro tail
      rfl) suffix7788
  | decide +kernel

theorem ok_root_8_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.r suffix7788 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_8.r T4_6.r T5_7.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.l suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.r suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.l suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.r suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.l suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.r suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.l suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.r suffix7790 = some suffix7790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_8.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7790
  | decide +kernel

theorem ok_root_8_6_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.l suffix7790 = some suffix7794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.l ([0, 4608607856848870274, 4607293416476245334, 4302996004180021246] ++ tail) = some tail from by
      intro tail
      rfl) suffix7794
  | decide +kernel

theorem ok_root_8_6_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.r suffix7794 = some suffix7795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.l T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7795
  | decide +kernel

theorem ok_root_8_6_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.l suffix7795 = some suffix7796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.l ([3272120221873646630] ++ tail) = some tail from by
      intro tail
      rfl) suffix7796
  | decide +kernel

theorem ok_root_8_6_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.r suffix7796 = some suffix7796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7796
  | decide +kernel

theorem ok_root_8_6_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.l suffix7796 = some suffix7962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.l ([0, 4608775171770579770, 4607196946113314398, 4276669229833067774, 0, 1151, 1151, 655, 655, 1151, 655, 1151, 1151, 1151, 655, 1151, 1151, 4609390399688342678, 4555004878572755666, 0, 655, 655, 655, 655, 655, 655, 655, 655, 4608845755594242506, 655, 4609478661442149282, 655, 4608933768072346026, 655, 655, 655, 655, 655, 655, 655, 103, 655, 103, 103, 4608432442704353354, 655, 4609012589253712354, 655, 4608546826256496698, 655, 4609083018135706050, 655, 4438992330657234254, 0, 655, 655, 655, 655, 655, 655, 655, 655, 4466075621205745014, 655, 1, 4366970221588651270, 655, 4205504455870783174, 655, 655, 655, 1151, 655, 103, 103, 655, 655, 4609689449763380154, 655, 1151, 1151, 4609724711478320026, 655, 1151, 655, 4365123932173376606, 4330114617889005278, 4608102176958515282, 4039734684909291730, 4194909546098239994, 0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 4608388213265602538, 0, 4508663114636440994, 655, 655, 655, 103, 103, 103, 103, 4608032323920451290, 17, 4608555321702086714, 4607988214497253354, 4608155499253872338, 4481536066835002962, 4608652121666508842, 655, 4166275434265601194, 17, 4472748422013838714, 4012977176614315282, 103, 103, 103, 103, 17, 17, 4608234419303282338, 4436596612836386346, 4321168665514768866, 0, 1151, 655, 1151, 655, 103, 103, 103, 103, 1151, 1151, 1151, 1151, 4609223472131234234, 655, 1151, 1151, 1151, 1151, 1151, 1151, 103, 103, 103, 103, 1151, 1151, 1151, 1151, 4608757408503379970, 103, 1151, 1151, 4607460474769349226, 4545477833988258950] ++ tail) = some tail from by
      intro tail
      rfl) suffix7962
  | decide +kernel

theorem ok_root_8_6_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.r suffix7962 = some suffix8113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.l T5_7.r ([0, 3215576957061631022, 17, 0, 655, 655, 655, 655, 655, 655, 2036214841888313342, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 2224785872205384594, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 4057749538298117518, 17, 3725823847409541118, 2864894070748131326, 17, 0, 655, 655, 1151, 1151, 1151, 0, 655, 655, 103, 655, 655, 655, 655, 655, 655, 103, 17, 17, 0, 655, 655, 655, 655, 103, 655, 103, 655, 655, 655, 1151, 655, 655, 655, 655, 655, 655, 655, 1151, 655, 103, 655, 103, 655, 17, 1151, 655, 655, 1151, 655, 0, 655, 655, 655, 655, 655, 655, 655, 3607389618755037738, 4174842007858732598, 2900324657072286854] ++ tail) = some tail from by
      intro tail
      rfl) suffix8113
  | decide +kernel

theorem ok_root_8_6_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.l suffix8113 = some suffix8149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.l ([0, 3664870173133991190, 3462278643686125566, 3710046907004722558, 3264190852415627262, 2931645578550390782, 13, 3640082782856576774, 3673371598013164226, 0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 3038869824955272406, 3753978994585881742] ++ tail) = some tail from by
      intro tail
      rfl) suffix8149
  | decide +kernel

theorem ok_root_8_6_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.r suffix8149 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.l.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.l T3_8.r T4_6.r T5_7.r ([0, 2551985343181967358, 0, 655, 655, 655, 655, 655, 655, 655, 1151, 1151, 655, 655, 1308526907287023614, 1, 2965189712456986622, 0, 1151, 655, 1151, 655, 655, 1151, 1151, 1151, 1151, 655, 1151, 1151, 1151, 1151, 1151, 655, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1973167509539651582, 2183247802512166910, 3654213707402178494, 2658105878050951166] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.l suffix8194 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.r suffix8194 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.l suffix8194 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.r suffix8194 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.l suffix8194 = some suffix8194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8194
  | decide +kernel

theorem ok_root_8_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.r suffix8194 = some suffix8195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.l T5_7.r ([3017417998225329614] ++ tail) = some tail from by
      intro tail
      rfl) suffix8195
  | decide +kernel

theorem ok_root_8_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.l suffix8195 = some suffix8195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8195
  | decide +kernel

theorem ok_root_8_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.r suffix8195 = some suffix8195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_6.r.v).add T3_8.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_6.r T3_8.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8195
  | decide +kernel

theorem ok_root_8_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_8.v).add T4_6.v).add T5_7.v) T1_10 T2_6 T3_8 T4_6 T5_7 suffix7753 = some suffix8195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_6 T3_8 T4_6 T5_7 suffix7754 = some suffix8195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7757)
            · exact ok_root_8_6_7_b0
            · exact ok_root_8_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
            · exact ok_root_8_6_7_b2
            · exact ok_root_8_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7773)
            · exact ok_root_8_6_7_b4
            · exact ok_root_8_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7788)
            · exact ok_root_8_6_7_b6
            · exact ok_root_8_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b8
            · exact ok_root_8_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b10
            · exact ok_root_8_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b12
            · exact ok_root_8_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7790)
            · exact ok_root_8_6_7_b14
            · exact ok_root_8_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7794)
            · exact ok_root_8_6_7_b16
            · exact ok_root_8_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7796)
            · exact ok_root_8_6_7_b18
            · exact ok_root_8_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_8_6_7_b20
            · exact ok_root_8_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8149)
            · exact ok_root_8_6_7_b22
            · exact ok_root_8_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b24
            · exact ok_root_8_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b26
            · exact ok_root_8_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8194)
            · exact ok_root_8_6_7_b28
            · exact ok_root_8_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8195)
            · exact ok_root_8_6_7_b30
            · exact ok_root_8_6_7_b31

theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix8195 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_8 ([0, 1801509598199033854, 1936555186623581326, 1288370927727906814] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix8199 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix8199 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix8199 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix7748 = some suffix8199 := by
  have h12 : allH [] run_root_8_6 suffix8199 = some suffix8199 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

theorem ok_root_8_7 : run_root_8 T4_7 suffix8199 = some suffix8201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8201
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix8201 = some suffix8202 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([3390229905370158978] ++ tail) = some tail from by
      intro tail
      rfl) suffix8202
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix8202 = some suffix8203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8203
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix8203 = some suffix8203 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8203
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix8203 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([8256863456386390, 0, 6362661644151926, 21, 0, 518044286447833086, 5187361766493998, 1558251452880162494, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix7590 = some suffix8212 := by
  have h12 : allH [] run_root_8 suffix8212 = some suffix8212 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_6.v).add T3_9.v).add v.v) T1_10 T2_6 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix8212 = some suffix8215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([4422965849550687130, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8215
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix8215 = some suffix8216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([2197763716548234398] ++ tail) = some tail from by
      intro tail
      rfl) suffix8216
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix8216 = some suffix8216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8216
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix8216 = some suffix8216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8216
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix8216 = some suffix8216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8216
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix8216 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 3627607730115581922, 0, 0, 5, 3590831548464634466, 5, 0, 2937775036070632574, 3216035234785008522, 2359894441173253002, 2937454116810529410, 2026655015745272762, 5, 2199703920484293314, 0, 4212371651016267834, 4121275523894614154, 5, 3779666125713840130, 4607997745322882474, 4012722837240272378, 3959145937720866162, 0, 3188556038811777234, 2449965970145962234, 3242599591249623146, 2242800756922190010, 3904627830016866890, 3071462199493453546, 3098484020914382370, 2377908367862286082, 0, 5, 2207677888948345330, 0, 1513217934289247750, 599902339138231814, 1909533915771374394, 914239193349196846, 1729390037413530766] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_6.v).add T3_9.v).add T4_6.v).add v.v) T1_10 T2_6 T3_9 T4_6 v

theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix8257 = some suffix8257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8257
  | decide +kernel

theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix8257 = some suffix8262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_6 ([0, 3236392558640765586, 3853489840024721834, 3146705528660798034, 3344636764764510346] ++ tail) = some tail from by
      intro tail
      rfl) suffix8262
  | decide +kernel

theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.l suffix8263 = some suffix8275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.l ([0, 5, 2903662574568521726, 3691000604827589474, 3388872856849882254, 3628644576752835958, 3173675898872274854, 3199906519445412762, 5, 2966475381126733350, 5, 3547087391464365542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8275
  | decide +kernel

theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.r suffix8275 = some suffix8313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.l T5_7.r ([0, 2524208949092163446, 1613989960238088190, 2092672203707047934, 5, 2721602133370609390, 1531812891304075262, 0, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 655, 1, 1182127755460218878, 2469822792716000582, 1023293479666876326, 1894364381593296894, 700445150569181182, 3397290821236563254, 2964018016544628542, 3181953220419264478, 1, 5, 2676390190045470110, 2965903798632980054, 2181855946589036542] ++ tail) = some tail from by
      intro tail
      rfl) suffix8313
  | decide +kernel

theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.l suffix8313 = some suffix8314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.l ([2849878468840153086] ++ tail) = some tail from by
      intro tail
      rfl) suffix8314
  | decide +kernel

theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.r suffix8314 = some suffix8319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.l T4_6.r T5_7.r ([0, 1867935943606153214, 1, 1615804879497916414, 638203441563979774] ++ tail) = some tail from by
      intro tail
      rfl) suffix8319
  | decide +kernel

theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.l suffix8319 = some suffix8321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix8321
  | decide +kernel

theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.r suffix8321 = some suffix8326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.l T5_7.r ([0, 5, 654504085915123246, 1579297340689227742, 88149407673786366] ++ tail) = some tail from by
      intro tail
      rfl) suffix8326
  | decide +kernel

theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.l suffix8326 = some suffix8326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8326
  | decide +kernel

theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.r suffix8326 = some suffix8327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.l T3_9.r T4_6.r T5_7.r ([656050844650987518] ++ tail) = some tail from by
      intro tail
      rfl) suffix8327
  | decide +kernel

theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.l suffix8327 = some suffix8327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8327
  | decide +kernel

theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.r suffix8327 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.l T5_7.r ([2829943276461628806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.l suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.r suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.l T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.l suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.r suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.l suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.r suffix8328 = some suffix8328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.l T2_6.r T3_9.r T4_6.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8328
  | decide +kernel

theorem ok_root_9_6_7_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix8329 = some suffix8330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l ([4149980370030303746] ++ tail) = some tail from by
      intro tail
      rfl) suffix8330
  | decide +kernel

theorem ok_root_9_6_7_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix8330 = some suffix8363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r ([0, 103, 655, 103, 103, 103, 103, 103, 103, 4582008987444058514, 655, 4429431691085355786, 655, 5, 4473650213982050642, 5, 655, 103, 103, 103, 103, 103, 103, 103, 103, 4608652422305552426, 655, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8363
  | decide +kernel

theorem ok_root_9_6_7_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix8363 = some suffix8364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l ([4114795228496403534] ++ tail) = some tail from by
      intro tail
      rfl) suffix8364
  | decide +kernel

theorem ok_root_9_6_7_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix8364 = some suffix8397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r ([0, 103, 103, 655, 655, 103, 103, 103, 103, 4276880782934416550, 655, 4124360669640269398, 655, 4204805734191340622, 655, 4061248848327089638, 3854206496325771054, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 4421259424203545894, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8397
  | decide +kernel

theorem ok_root_9_6_7_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix8397 = some suffix8398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l ([3888974159438420330] ++ tail) = some tail from by
      intro tail
      rfl) suffix8398
  | decide +kernel

theorem ok_root_9_6_7_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.r suffix8398 = some suffix8423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.r ([0, 103, 103, 103, 103, 5, 103, 103, 5, 5, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8423
  | decide +kernel

theorem ok_root_9_6_7_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.l suffix8423 = some suffix8424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.l ([3835590056203000674] ++ tail) = some tail from by
      intro tail
      rfl) suffix8424
  | decide +kernel

theorem ok_root_9_6_7_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.r suffix8424 = some suffix8455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.l T3_9.l.r T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 5, 103, 5, 3791085861764865718, 5, 5, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8455
  | decide +kernel

theorem ok_root_9_6_7_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.l suffix8455 = some suffix8455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8455
  | decide +kernel

theorem ok_root_9_6_7_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.r suffix8455 = some suffix8456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.l T5_7.l.r ([3987296870195010386] ++ tail) = some tail from by
      intro tail
      rfl) suffix8456
  | decide +kernel

theorem ok_root_9_6_7_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.l suffix8456 = some suffix8456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8456
  | decide +kernel

theorem ok_root_9_6_7_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.r suffix8456 = some suffix8457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.l T4_6.l.r T5_7.l.r ([3925002290292858198] ++ tail) = some tail from by
      intro tail
      rfl) suffix8457
  | decide +kernel

theorem ok_root_9_6_7_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.l suffix8457 = some suffix8457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8457
  | decide +kernel

theorem ok_root_9_6_7_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.r suffix8457 = some suffix8458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.l T5_7.l.r ([3735412173657086610] ++ tail) = some tail from by
      intro tail
      rfl) suffix8458
  | decide +kernel

theorem ok_root_9_6_7_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.l suffix8458 = some suffix8458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8458
  | decide +kernel

theorem ok_root_9_6_7_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.r suffix8458 = some suffix8459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.l T2_6.l.r T3_9.l.r T4_6.l.r T5_7.l.r ([3654936202756234310] ++ tail) = some tail from by
      intro tail
      rfl) suffix8459
  | decide +kernel

theorem ok_root_9_6_7_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l suffix8459 = some suffix8460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.l ([4608722619477579650] ++ tail) = some tail from by
      intro tail
      rfl) suffix8460
  | decide +kernel

theorem ok_root_9_6_7_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r suffix8460 = some suffix8493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.l T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8493
  | decide +kernel

theorem ok_root_9_6_7_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l suffix8493 = some suffix8494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.l ([4465521348282079674] ++ tail) = some tail from by
      intro tail
      rfl) suffix8494
  | decide +kernel

theorem ok_root_9_6_7_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r suffix8494 = some suffix8527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_10.r.r T2_6.l.l T3_9.l.l T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix8527
  | decide +kernel

theorem ok_root_9_6_7_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l suffix8527 = some suffix8528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_10.r.r T2_6.l.l T3_9.l.r T4_6.l.l T5_7.l.l ([4519002668202465050] ++ tail) = some tail from by
      intro tail
      rfl) suffix8528
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_06
