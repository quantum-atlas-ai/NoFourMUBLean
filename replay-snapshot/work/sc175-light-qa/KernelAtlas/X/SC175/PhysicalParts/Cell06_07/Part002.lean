import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.l suffix2982 = some suffix2983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.l ([7672962045839386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2983
  | decide +kernel

theorem ok_root_4_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.r suffix2983 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.l T5_8.r ([0, 8416619346215542, 512845753708544006, 21, 5175525612840542, 26711642856792718, 8513316289848230, 0, 231, 231, 231, 231, 231, 231, 828660385653563502, 900718005503213582, 231, 231, 231, 231, 231, 8944638656713334, 231, 21, 257741077625510306, 7480165350516834, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 7119740444190938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_4_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.l suffix3030 = some suffix3031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.l ([8012397681231250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3031
  | decide +kernel

theorem ok_root_4_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.r suffix3031 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.l T4_9.r T5_8.r ([0, 161759222702579718, 1143050719916269574, 945042449696661510, 1597703244499173382, 7480758072960370, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 502833054227989462, 0, 287781233894584326, 231, 1055, 1, 231, 231, 898991491787432614, 231, 231, 1055, 231, 231, 231, 1055, 231, 1055, 231, 1055, 1055, 231, 231, 1055, 231, 998918528148275206, 664566816811852834, 8865576915841286, 0, 231, 231, 1055, 231, 231, 231, 231, 231, 9, 801577601818595334, 1229199311663030278, 231, 231, 231, 231, 1044727657575587846, 231, 1055, 231, 231, 231, 231, 231, 666531202861912222, 1053752448982827014, 756603221212647486, 775, 231, 231, 1055, 231, 684212118367244294, 0, 1055, 1055, 1055, 1055, 231, 231, 1055, 1055, 1055, 1355212148830412806, 1055, 1055, 231, 1055, 1055, 1055, 775, 1055, 775, 1055, 231, 1055, 775, 1055, 775, 1055, 775, 1055, 231, 1055, 1055, 7559888499636018, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 511910622150915522, 0, 231, 231, 1055, 231, 231, 231, 231, 231, 231, 231, 1055, 231, 231, 231, 1055, 231, 231, 231, 1055, 231, 231, 231, 231, 231, 231, 231, 1055, 231, 231, 231, 1055, 231, 116732134450475286, 729063465541111814, 7146730047747986, 250640271296477058, 700604409822664258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_4_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.l suffix3217 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_4_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.r suffix3217 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.l T5_8.r ([0, 21, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_4_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.l suffix3230 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.l ([6996739930098218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_4_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.r suffix3231 = some suffix3303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.l T2_7.r T3_4.r T4_9.r T5_8.r ([0, 321475207373744826, 924170306906630794, 1023975176273627570, 991794670443873666, 339507197917924486, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1060012769225911130, 0, 231, 231, 231, 231, 231, 231, 1055, 231, 231, 231, 1055, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1055, 231, 1693397178999001086, 1496030701397274254, 2125707790363275110, 645180226725555446, 1253174972220033986, 1693670115798413022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3303
  | decide +kernel

theorem ok_root_4_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.l suffix3303 = some suffix3405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.l ([0, 21, 8653125914600914, 8407779799651994, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 21, 0, 251, 251, 251, 1047, 251, 251, 251, 21, 251, 251, 21, 251, 21, 251, 251, 7726369468508746, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 8328220026930946, 8566006747026842, 21, 7717513572960722, 8784758105589586, 162127434358830482, 7905568666020842, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 8424831062956058, 8671431047476970, 7752195509341026, 7849330388769562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3405
  | decide +kernel

theorem ok_root_4_9_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix3406 = some suffix3439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l ([0, 1047, 1047, 251, 251, 251, 1047, 251, 251, 864688761883345094, 1047, 251, 251, 251, 1047, 251, 251, 1346520492661104694, 1985793590942523398, 251, 1047, 1047, 1047, 251, 251, 909724680881144054, 1481628429858783238, 251, 251, 360285801202852558, 1152918382146298166, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3439
  | decide +kernel

theorem ok_root_4_9_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix3439 = some suffix3471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r ([0, 1047, 1047, 1047, 1047, 1047, 1047, 251, 1047, 1047, 1167, 1047, 1047, 1047, 1047, 251, 1047, 1167, 1167, 1167, 1047, 1047, 1047, 1047, 1167, 1167, 1167, 1167, 1047, 1167, 251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix3471
  | decide +kernel

theorem ok_root_4_9_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix3471 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_4_9_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix3504 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r ([0, 251, 1047, 251, 1047, 251, 1047, 251, 251, 251, 1047, 251, 2381714782620459014, 251, 251, 251, 231, 1047, 1167, 251, 2723882363064369158, 251, 1047, 251, 251, 251, 1167, 251, 1167, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_4_9_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix3537 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l ([0, 251, 1047, 251, 251, 1047, 1047, 251, 251, 251, 251, 251, 251, 251, 1047, 251, 251, 1047, 1047, 251, 251, 1047, 1047, 251, 251, 251, 1047, 251, 251, 1047, 1047, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_4_9_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix3570 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r ([0, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_4_9_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix3603 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_4_9_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix3636 = some suffix3669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 231, 231, 231, 251, 231, 231, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3669
  | decide +kernel

theorem ok_root_4_9_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix3669 = some suffix3670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l ([8872856835605674] ++ tail) = some tail from by
      intro tail
      rfl) suffix3670
  | decide +kernel

theorem ok_root_4_9_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix3670 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r ([918616392769405590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_4_9_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix3671 = some suffix3704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3704
  | decide +kernel

theorem ok_root_4_9_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix3704 = some suffix3737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r ([0, 251, 1167, 251, 1167, 251, 231, 231, 231, 1220402754968969222, 1167, 251, 1742520926477172742, 251, 231, 231, 231, 251, 1167, 251, 1167, 251, 251, 251, 251, 1167, 1167, 251, 1167, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3737
  | decide +kernel

theorem ok_root_4_9_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix3737 = some suffix3763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l ([0, 251, 1047, 251, 251, 1047, 251, 251, 21, 251, 251, 251, 21, 8583143834392130, 251, 251, 21, 21, 251, 251, 21, 251, 251, 21, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3763
  | decide +kernel

theorem ok_root_4_9_8_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix3763 = some suffix3795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r ([0, 1047, 1047, 251, 1047, 1047, 1047, 251, 1047, 21, 1167, 251, 1047, 21, 251, 1047, 1167, 1167, 251, 1047, 1047, 1047, 251, 251, 1167, 1167, 251, 1167, 21, 1167, 251, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix3795
  | decide +kernel

theorem ok_root_4_9_8_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix3795 = some suffix3828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3828
  | decide +kernel

theorem ok_root_4_9_8_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix3828 = some suffix3861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix3861
  | decide +kernel

theorem ok_root_4_9_8_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix3861 = some suffix3862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l ([828658345519605098] ++ tail) = some tail from by
      intro tail
      rfl) suffix3862
  | decide +kernel

theorem ok_root_4_9_8_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix3862 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r ([2129327420214740338] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_4_9_8_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix3863 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 2039705102731591686, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 2057772140452511750, 17, 1175357421620887974, 2012990732853239854, 251, 1607632539761508358, 1661596707841327110, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_4_9_8_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix3891 = some suffix3923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r ([0, 1167, 1167, 2453807329278345222, 1167, 251, 1167, 251, 1167, 1167, 1167, 251, 1167, 251, 1167, 251, 251, 13, 2489879960809029638, 13, 1167, 1167, 2751167277019062278, 1167, 1167, 1167, 2120761108487585798, 1167, 1167, 1167, 251, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3923
  | decide +kernel

theorem ok_root_4_9_8_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix3923 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l ([8862087545606078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_4_9_8_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix3924 = some suffix3954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r ([0, 1167, 1047, 1047, 13, 1167, 1047, 1047, 1167, 1167, 251, 1047, 1167, 1167, 251, 1047, 13, 1167, 1167, 13, 3172689186753808938, 1167, 1167, 1167, 1167, 1167, 2506358752335784914, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3954
  | decide +kernel

theorem ok_root_4_9_8_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix3954 = some suffix3987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3987
  | decide +kernel

theorem ok_root_4_9_8_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix3987 = some suffix4020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r ([0, 251, 1047, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1167, 1167, 251, 1167, 251, 1167, 251, 251, 251, 1167, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4020
  | decide +kernel

theorem ok_root_4_9_8_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix4020 = some suffix4021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l ([81062031549986410] ++ tail) = some tail from by
      intro tail
      rfl) suffix4021
  | decide +kernel

theorem ok_root_4_9_8_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix4021 = some suffix4022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r ([1107854979703145666] ++ tail) = some tail from by
      intro tail
      rfl) suffix4022
  | decide +kernel

theorem ok_root_4_9_8_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix4022 = some suffix4046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 810645961524973878, 251, 251, 251, 251, 251, 1202388244974665902, 1256405138123341950, 251, 251, 251, 251, 909663597864137046, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4046
  | decide +kernel

theorem ok_root_4_9_8_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix4046 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r ([0, 1167, 1167, 251, 1167, 251, 251, 251, 251, 1167, 1167, 251, 1167, 251, 1167, 251, 251, 1167, 1167, 1724655855692406790, 1167, 251, 1167, 251, 251, 1256501766280839294, 1167, 1283505857775083582, 1167, 1167, 1167, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_4_9_8_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix4079 = some suffix4080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l ([7856133957246710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4080
  | decide +kernel

theorem ok_root_4_9_8_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix4080 = some suffix4113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r ([0, 1167, 1167, 251, 1167, 1167, 1167, 251, 1047, 1167, 1167, 251, 1167, 7338856480005486, 1167, 251, 1167, 1167, 1167, 1167, 1167, 718966863817175038, 1167, 1167, 1167, 27010452320433794, 1167, 1167, 1167, 7452982384410182, 1167, 1167, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix4113
  | decide +kernel

theorem ok_root_4_9_8_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix4113 = some suffix4146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4146
  | decide +kernel

theorem ok_root_4_9_8_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix4146 = some suffix4179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4179
  | decide +kernel

theorem ok_root_4_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.r suffix3405 = some suffix4179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.l T4_9.l T5_8.r suffix3406 = some suffix4179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3861)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3439)
            · exact ok_root_4_9_8_b17_b0
            · exact ok_root_4_9_8_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
            · exact ok_root_4_9_8_b17_b2
            · exact ok_root_4_9_8_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3603)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_4_9_8_b17_b4
            · exact ok_root_4_9_8_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_4_9_8_b17_b6
            · exact ok_root_4_9_8_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3670)
            · exact ok_root_4_9_8_b17_b8
            · exact ok_root_4_9_8_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3704)
            · exact ok_root_4_9_8_b17_b10
            · exact ok_root_4_9_8_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3795)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3763)
            · exact ok_root_4_9_8_b17_b12
            · exact ok_root_4_9_8_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3828)
            · exact ok_root_4_9_8_b17_b14
            · exact ok_root_4_9_8_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3862)
            · exact ok_root_4_9_8_b17_b16
            · exact ok_root_4_9_8_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_4_9_8_b17_b18
            · exact ok_root_4_9_8_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3924)
            · exact ok_root_4_9_8_b17_b20
            · exact ok_root_4_9_8_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3987)
            · exact ok_root_4_9_8_b17_b22
            · exact ok_root_4_9_8_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4021)
            · exact ok_root_4_9_8_b17_b24
            · exact ok_root_4_9_8_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
            · exact ok_root_4_9_8_b17_b26
            · exact ok_root_4_9_8_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4080)
            · exact ok_root_4_9_8_b17_b28
            · exact ok_root_4_9_8_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4146)
            · exact ok_root_4_9_8_b17_b30
            · exact ok_root_4_9_8_b17_b31

theorem ok_root_4_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.l suffix4179 = some suffix4258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.l T3_4.l T4_9.r T5_8.l ([0, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1107814082235125766, 7885291554454002, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 0, 251, 1251, 251, 1251, 251, 1251, 251, 1251, 251, 251, 251, 251, 8953486020825998, 495395348643197382, 7858826427185466, 422216861158422538, 648516632016720878, 0, 251, 251, 251, 251, 251, 251, 251, 251, 755953823536880114, 126055696281113954, 8021416666774250, 485412228183366146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4258
  | decide +kernel

theorem ok_root_4_9_8_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix4259 = some suffix4292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4292
  | decide +kernel

theorem ok_root_4_9_8_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix4292 = some suffix4325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r ([0, 251, 2669760286091001862, 1527, 2660709235194953734, 251, 251, 251, 2930819341792911366, 251, 2399667724409307142, 251, 2417629449414664198, 251, 231, 251, 251, 251, 2705815351180279814, 1527, 2696755512781135878, 251, 251, 251, 251, 251, 2426724407820075014, 251, 1527, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4325
  | decide +kernel

theorem ok_root_4_9_8_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix4325 = some suffix4354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l ([0, 1251, 1251, 1527, 251, 251, 1251, 1251, 1527, 1055, 1527, 1055, 251, 251, 1055, 1055, 1251, 1527, 251, 251, 1251, 1251, 1527, 1527, 1527, 251, 251, 1527, 1055] ++ tail) = some tail from by
      intro tail
      rfl) suffix4354
  | decide +kernel

theorem ok_root_4_9_8_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix4354 = some suffix4387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r ([0, 1527, 2651658180003938310, 1527, 1527, 1251, 1527, 1527, 1527, 1055, 1527, 1055, 1055, 251, 1055, 1055, 1055, 1527, 1527, 1527, 1527, 251, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 251, 251, 1055, 1055] ++ tail) = some tail from by
      intro tail
      rfl) suffix4387
  | decide +kernel

theorem ok_root_4_9_8_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix4387 = some suffix4420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4420
  | decide +kernel

theorem ok_root_4_9_8_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix4420 = some suffix4453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 231, 231, 251, 231, 231, 231, 231, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4453
  | decide +kernel

theorem ok_root_4_9_8_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l suffix4453 = some suffix4486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.l ([0, 251, 251, 1251, 1251, 251, 251, 1251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1251, 1251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4486
  | decide +kernel

theorem ok_root_4_9_8_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r suffix4486 = some suffix4519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.l T3_4.l.r T4_9.r.r T5_8.r.r ([0, 251, 1251, 1055, 3502384981990088710, 251, 251, 1251, 1251, 251, 251, 251, 1055, 251, 231, 251, 251, 251, 251, 1251, 1251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4519
  | decide +kernel

theorem ok_root_4_9_8_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l suffix4519 = some suffix4552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4552
  | decide +kernel

theorem ok_root_4_9_8_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r suffix4552 = some suffix4585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.l T5_8.r.r ([0, 251, 775, 251, 775, 231, 231, 251, 231, 251, 775, 251, 775, 231, 231, 231, 231, 251, 251, 251, 775, 251, 251, 251, 251, 251, 775, 251, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4585
  | decide +kernel

theorem ok_root_4_9_8_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l suffix4585 = some suffix4614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.l ([0, 1055, 1055, 1055, 1055, 251, 251, 1055, 1055, 1055, 1055, 1055, 251, 251, 1055, 1055, 1116776644658057222, 251, 1055, 251, 251, 1055, 251, 1055, 1055, 251, 251, 1055, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4614
  | decide +kernel

theorem ok_root_4_9_8_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r suffix4614 = some suffix4647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.l T4_9.r.r T5_8.r.r ([0, 1055, 775, 1055, 775, 251, 251, 1055, 1055, 775, 775, 1055, 775, 251, 231, 1055, 775, 1055, 775, 1055, 775, 251, 251, 251, 775, 775, 775, 1055, 775, 251, 251, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix4647
  | decide +kernel

theorem ok_root_4_9_8_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l suffix4647 = some suffix4680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4680
  | decide +kernel

theorem ok_root_4_9_8_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r suffix4680 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.l T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_4_9_8_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l suffix4713 = some suffix4746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4746
  | decide +kernel

theorem ok_root_4_9_8_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r suffix4746 = some suffix4779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.l.r T3_4.l.r T4_9.r.r T5_8.r.r ([0, 251, 231, 251, 251, 231, 231, 251, 231, 231, 231, 251, 231, 231, 231, 251, 231, 251, 251, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix4779
  | decide +kernel

theorem ok_root_4_9_8_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l suffix4779 = some suffix4799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.l ([0, 251, 1527, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 17, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4799
  | decide +kernel

theorem ok_root_4_9_8_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r suffix4799 = some suffix4832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.l T5_8.r.r ([0, 2453745919802335238, 2750877589762891782, 1527, 1527, 251, 251, 251, 1527, 251, 2462788277600681990, 251, 1527, 251, 251, 251, 251, 2480811369249742854, 2804955806513405958, 1527, 2786888811800788998, 251, 3156086562654707894, 1527, 3192168213599903750, 2147712479199551494, 2498860917712904198, 1527, 2498799491057025030, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4832
  | decide +kernel

theorem ok_root_4_9_8_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l suffix4832 = some suffix4842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.l ([0, 1527, 1251, 251, 1527, 1527, 251, 251, 1527, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4842
  | decide +kernel

theorem ok_root_4_9_8_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r suffix4842 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.l T4_9.r.r T5_8.r.r ([0, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 251, 251, 1527, 1527, 1527, 1527, 1527, 1527, 251, 1527, 1527, 1527] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_4_9_8_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l suffix4865 = some suffix4898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4898
  | decide +kernel

theorem ok_root_4_9_8_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r suffix4898 = some suffix4931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.l.r T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix4931
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
