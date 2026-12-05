import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.l suffix5008 = some suffix5103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.l ([0, 1750145430545511134, 2335665582792692318, 2065748467961536518, 2471045586324627462, 1070163459346527370, 1984384433900868666, 0, 1163, 1163, 1, 1163, 1163, 1163, 1163, 1163, 341719416051237318, 1163, 1, 1, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 648095960795365382, 1163, 1163, 1163, 1163, 1163, 2237078093161426950, 1200890994152138146, 1291556723972251838, 1867973057313390598, 538941013799479122, 1191971351564408458, 575677897308807766, 1152375885692608518, 2298634357586052962, 9, 2425298347102880190, 3010950569284415494, 1947265488282085634, 2469910957496891458, 0, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 1163, 1163, 944440903787070514, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1563, 1163, 923, 923, 923, 923, 1514761981555092474, 1163, 1563, 1163, 1163, 1163, 1163, 1163, 2794777366029316550, 1695548080820480178, 1750092654623851706, 2182587751628202742, 1209159321056127554, 9, 1633342111663203626, 1723299599678801114] ++ tail) = some tail from by
      intro tail
      rfl) suffix5103
  | decide +kernel

theorem ok_root_8_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.r suffix5103 = some suffix5104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.l T4_1.r T5_11.r ([2417090496208196302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5104
  | decide +kernel

theorem ok_root_8_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.l suffix5104 = some suffix5105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.l ([466152690636528074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5105
  | decide +kernel

theorem ok_root_8_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.r suffix5105 = some suffix5106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.l T5_11.r ([1768087711915563338] ++ tail) = some tail from by
      intro tail
      rfl) suffix5106
  | decide +kernel

theorem ok_root_8_1_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5107 = some suffix5108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l ([7401813761873666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5108
  | decide +kernel

theorem ok_root_8_1_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5108 = some suffix5109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r ([1443987220607202882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5109
  | decide +kernel

theorem ok_root_8_1_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5109 = some suffix5142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5142
  | decide +kernel

theorem ok_root_8_1_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5142 = some suffix5175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5175
  | decide +kernel

theorem ok_root_8_1_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5175 = some suffix5176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l ([7198503779555762] ++ tail) = some tail from by
      intro tail
      rfl) suffix5176
  | decide +kernel

theorem ok_root_8_1_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5176 = some suffix5177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r ([917021379792992506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5177
  | decide +kernel

theorem ok_root_8_1_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5177 = some suffix5208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5208
  | decide +kernel

theorem ok_root_8_1_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5208 = some suffix5237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5237
  | decide +kernel

theorem ok_root_8_1_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5237 = some suffix5238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l ([7507152799770906] ++ tail) = some tail from by
      intro tail
      rfl) suffix5238
  | decide +kernel

theorem ok_root_8_1_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5238 = some suffix5239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r ([412980445755676802] ++ tail) = some tail from by
      intro tail
      rfl) suffix5239
  | decide +kernel

theorem ok_root_8_1_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5239 = some suffix5240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l ([8188782165779698] ++ tail) = some tail from by
      intro tail
      rfl) suffix5240
  | decide +kernel

theorem ok_root_8_1_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5240 = some suffix5241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r ([8971633426690454] ++ tail) = some tail from by
      intro tail
      rfl) suffix5241
  | decide +kernel

theorem ok_root_8_1_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5241 = some suffix5242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l ([7365823130085954] ++ tail) = some tail from by
      intro tail
      rfl) suffix5242
  | decide +kernel

theorem ok_root_8_1_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5242 = some suffix5243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r ([7576748123306610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5243
  | decide +kernel

theorem ok_root_8_1_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5243 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l ([7889062453167994] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_8_1_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5244 = some suffix5245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r ([8381277978666530] ++ tail) = some tail from by
      intro tail
      rfl) suffix5245
  | decide +kernel

theorem ok_root_8_1_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5245 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l ([843500769545025786] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_8_1_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5246 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r ([2217612329283320250] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_8_1_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5247 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_8_1_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5280 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 923, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_8_1_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5313 = some suffix5314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l ([591285995869380126] ++ tail) = some tail from by
      intro tail
      rfl) suffix5314
  | decide +kernel

theorem ok_root_8_1_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5314 = some suffix5315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r ([1857174421785689034] ++ tail) = some tail from by
      intro tail
      rfl) suffix5315
  | decide +kernel

theorem ok_root_8_1_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5315 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 1163, 923, 923, 1163, 1163, 923, 1163, 1163, 1163, 1163, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_8_1_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5348 = some suffix5381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 1163, 1163, 923, 1163, 1163, 1163, 923, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5381
  | decide +kernel

theorem ok_root_8_1_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5381 = some suffix5382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l ([538122976695397378] ++ tail) = some tail from by
      intro tail
      rfl) suffix5382
  | decide +kernel

theorem ok_root_8_1_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5382 = some suffix5383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r ([1461412809164049074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5383
  | decide +kernel

theorem ok_root_8_1_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5383 = some suffix5416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 331309239053208378, 1163, 205665846877354266, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 13, 1163, 511444428214188762, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5416
  | decide +kernel

theorem ok_root_8_1_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5416 = some suffix5449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5449
  | decide +kernel

theorem ok_root_8_1_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5449 = some suffix5450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l ([6715504075410774] ++ tail) = some tail from by
      intro tail
      rfl) suffix5450
  | decide +kernel

theorem ok_root_8_1_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5450 = some suffix5451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r ([826396353942805670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5451
  | decide +kernel

theorem ok_root_8_1_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5451 = some suffix5482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 21, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5482
  | decide +kernel

theorem ok_root_8_1_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5482 = some suffix5515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5515
  | decide +kernel

theorem ok_root_8_1_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.l suffix5106 = some suffix5515 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.l suffix5107 = some suffix5515
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5108)
            · exact ok_root_8_1_11_b14_b0
            · exact ok_root_8_1_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_8_1_11_b14_b2
            · exact ok_root_8_1_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5176)
            · exact ok_root_8_1_11_b14_b4
            · exact ok_root_8_1_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_8_1_11_b14_b6
            · exact ok_root_8_1_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5238)
            · exact ok_root_8_1_11_b14_b8
            · exact ok_root_8_1_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5240)
            · exact ok_root_8_1_11_b14_b10
            · exact ok_root_8_1_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
            · exact ok_root_8_1_11_b14_b12
            · exact ok_root_8_1_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_8_1_11_b14_b14
            · exact ok_root_8_1_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5381)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_8_1_11_b14_b16
            · exact ok_root_8_1_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_8_1_11_b14_b18
            · exact ok_root_8_1_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_8_1_11_b14_b20
            · exact ok_root_8_1_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_8_1_11_b14_b22
            · exact ok_root_8_1_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5382)
            · exact ok_root_8_1_11_b14_b24
            · exact ok_root_8_1_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5416)
            · exact ok_root_8_1_11_b14_b26
            · exact ok_root_8_1_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5450)
            · exact ok_root_8_1_11_b14_b28
            · exact ok_root_8_1_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
            · exact ok_root_8_1_11_b14_b30
            · exact ok_root_8_1_11_b14_b31

theorem ok_root_8_1_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.r suffix5515 = some suffix5536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_8.r T4_1.r T5_11.r ([0, 2281620793840367114, 2570585103633739910, 5, 2300280310685758382, 1453126429976147930, 1229305402181546190, 791246414607456746, 639271342536914090, 1796185672004924642, 2650150840621848842, 3020017249533555890, 2514954341115026074, 2794783697440601874, 3110105730863068890, 9, 2038532654264342162, 9, 1686644720982539090, 1543268043943762098, 2290777019861776386] ++ tail) = some tail from by
      intro tail
      rfl) suffix5536
  | decide +kernel

theorem ok_root_8_1_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.l suffix5536 = some suffix5536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5536
  | decide +kernel

theorem ok_root_8_1_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.r suffix5536 = some suffix5536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5536
  | decide +kernel

theorem ok_root_8_1_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.l suffix5536 = some suffix5570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.l ([0, 4382009378869958234, 3207274572121336210, 3959015748683338994, 3144021652450392794, 0, 923, 923, 923, 923, 923, 923, 923, 923, 3544805971626007574, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 3796743633608350798, 923, 923, 923, 923, 3995649753839572634, 3598383897926953754] ++ tail) = some tail from by
      intro tail
      rfl) suffix5570
  | decide +kernel

theorem ok_root_8_1_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.r suffix5570 = some suffix5570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.l T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5570
  | decide +kernel

theorem ok_root_8_1_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.l suffix5570 = some suffix5570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5570
  | decide +kernel

theorem ok_root_8_1_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.r suffix5570 = some suffix5570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5570
  | decide +kernel

theorem ok_root_8_1_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.l suffix5570 = some suffix5696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.l ([0, 3643418833688312594, 4174843195046754394, 4499717076583184306, 3985691478481836562, 4517581280384121186, 3089591209785826422, 3360448529124817706, 0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 0, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 1163, 923, 923, 923, 923, 923, 923, 1163, 923, 923, 923, 2909332454985948558, 3459096214152994022, 0, 923, 923, 923, 923, 843, 923, 843, 923, 923, 923, 923, 923, 843, 923, 843, 843, 923, 923, 923, 923, 843, 923, 843, 843, 923, 923, 923, 923, 843, 923, 843, 843, 0, 923, 923, 923, 923, 923, 923, 923, 1163, 923, 923, 923, 1163, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 3742498051695995610, 17, 3440757511830629382, 3940832270196595626, 3287634729715322062, 3940655824635419878] ++ tail) = some tail from by
      intro tail
      rfl) suffix5696
  | decide +kernel

theorem ok_root_8_1_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.r suffix5696 = some suffix5697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.l T3_8.r T4_1.r T5_11.r ([3662896827574761746] ++ tail) = some tail from by
      intro tail
      rfl) suffix5697
  | decide +kernel

theorem ok_root_8_1_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.l suffix5697 = some suffix5698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5698
  | decide +kernel

theorem ok_root_8_1_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.r suffix5698 = some suffix5698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5698
  | decide +kernel

theorem ok_root_8_1_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.l suffix5698 = some suffix5769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.l ([0, 9, 2883583589006862066, 9, 2487094619136502610, 9, 0, 2504555001224179206, 2937049390363987158, 923, 3225315088326888106, 923, 923, 923, 923, 13, 9, 1563, 2297908817350011898, 1163, 1163, 923, 1163, 2702502055257665254, 2738416872434347646, 3188995891388976390, 923, 923, 923, 923, 13, 2090426687104388710, 9, 2135224905105387502, 9, 923, 2504651655168126558, 0, 3725372066106923386, 1163, 1163, 1163, 9, 1163, 1163, 1163, 1163, 1163, 1163, 2199643376282675274, 1929127918699908050, 0, 13, 13, 1649957931255974882, 13, 1163, 1217779493353270326, 1163, 13, 13, 13, 9, 13, 1874429826574331686, 13, 2325840278166497546, 3026875938414889978, 9, 2379017616877341814, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5769
  | decide +kernel

theorem ok_root_8_1_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.r suffix5769 = some suffix5770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.l T4_1.r T5_11.r ([2758607423499216714] ++ tail) = some tail from by
      intro tail
      rfl) suffix5770
  | decide +kernel

theorem ok_root_8_1_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.l suffix5770 = some suffix5771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.l.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.l ([1991984361350724314] ++ tail) = some tail from by
      intro tail
      rfl) suffix5771
  | decide +kernel

theorem ok_root_8_1_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.r suffix5771 = some suffix5771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_11.r.v) T1_6.r T2_9.r T3_8.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5771
  | decide +kernel

theorem ok_root_8_1_11_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix5772 = some suffix5773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l ([2234673068958829766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5773
  | decide +kernel

theorem ok_root_8_1_11_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix5773 = some suffix5774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r ([2640405336488450938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5774
  | decide +kernel

theorem ok_root_8_1_11_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix5774 = some suffix5807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix5807
  | decide +kernel

theorem ok_root_8_1_11_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix5807 = some suffix5838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r ([0, 923, 1163, 923, 1163, 923, 1163, 923, 923, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 923, 1163, 923, 1163, 923, 923, 1163, 923, 1163, 923, 1163, 923, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5838
  | decide +kernel

theorem ok_root_8_1_11_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix5838 = some suffix5839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l ([1874015602732863230] ++ tail) = some tail from by
      intro tail
      rfl) suffix5839
  | decide +kernel

theorem ok_root_8_1_11_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r suffix5839 = some suffix5840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.r ([2487049603584851198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5840
  | decide +kernel

theorem ok_root_8_1_11_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l suffix5840 = some suffix5873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.l ([0, 923, 923, 923, 923, 923, 923, 843, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 923, 843, 843, 923, 923, 923, 923, 923, 923, 843, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix5873
  | decide +kernel

theorem ok_root_8_1_11_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r suffix5873 = some suffix5906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_1.r.r T5_11.l.r ([0, 923, 1163, 923, 923, 923, 1163, 923, 923, 923, 1163, 923, 143, 1163, 1163, 923, 1163, 923, 1163, 923, 923, 923, 1163, 923, 923, 923, 1163, 923, 923, 923, 1163, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix5906
  | decide +kernel

theorem ok_root_8_1_11_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l suffix5906 = some suffix5907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.l ([1514691259995131198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5907
  | decide +kernel

theorem ok_root_8_1_11_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r suffix5907 = some suffix5908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.l T5_11.l.r ([2064358408578599898] ++ tail) = some tail from by
      intro tail
      rfl) suffix5908
  | decide +kernel

theorem ok_root_8_1_11_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l suffix5908 = some suffix5939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.l ([0, 1163, 1163, 1163, 1163, 1163, 1163, 923, 923, 13, 1163, 13, 1163, 798865563032268358, 1163, 664109418388942030, 1163, 1559142625596551166, 1163, 1415366130512793238, 1163, 1451100146436280318, 1163, 923, 923, 13, 1334477258862562990, 13, 1163, 987919990446493238, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5939
  | decide +kernel

theorem ok_root_8_1_11_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r suffix5939 = some suffix5964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_1.r.r T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5964
  | decide +kernel

theorem ok_root_8_1_11_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l suffix5964 = some suffix5965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.l ([888523923462213478] ++ tail) = some tail from by
      intro tail
      rfl) suffix5965
  | decide +kernel

theorem ok_root_8_1_11_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r suffix5965 = some suffix5966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.l T5_11.l.r ([1730986410022579526] ++ tail) = some tail from by
      intro tail
      rfl) suffix5966
  | decide +kernel

theorem ok_root_8_1_11_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l suffix5966 = some suffix5999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.l ([0, 1163, 1163, 923, 923, 1163, 1163, 923, 923, 627746369483058806, 1163, 1163, 1163, 465643171285806766, 1163, 330887026596363622, 1163, 923, 1163, 923, 923, 1234997595929669630, 1163, 923, 923, 969606524459929502, 1163, 843822394640543350, 1163, 816510525525798862, 1163, 681710400341880502, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix5999
  | decide +kernel

theorem ok_root_8_1_11_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r suffix5999 = some suffix6032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_1.r.r T5_11.l.r ([0, 1163, 1163, 143, 143, 1163, 1163, 1163, 143, 1163, 1163, 1163, 143, 1163, 1163, 1163, 143, 1163, 1163, 923, 143, 1163, 1163, 923, 143, 1163, 1163, 1163, 143, 1163, 1163, 1163, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix6032
  | decide +kernel

theorem ok_root_8_1_11_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l suffix6032 = some suffix6033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.l ([2693626702909279654] ++ tail) = some tail from by
      intro tail
      rfl) suffix6033
  | decide +kernel

theorem ok_root_8_1_11_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r suffix6033 = some suffix6033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6033
  | decide +kernel

theorem ok_root_8_1_11_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l suffix6033 = some suffix6034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.l ([2864473544096918958] ++ tail) = some tail from by
      intro tail
      rfl) suffix6034
  | decide +kernel

theorem ok_root_8_1_11_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r suffix6034 = some suffix6035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_1.r.r T5_11.l.r ([3135365888894454746] ++ tail) = some tail from by
      intro tail
      rfl) suffix6035
  | decide +kernel

theorem ok_root_8_1_11_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l suffix6035 = some suffix6036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_6.r.r T2_9.r.l T3_8.r.r T4_1.r.l T5_11.l.l ([2540099669529956174] ++ tail) = some tail from by
      intro tail
      rfl) suffix6036
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
