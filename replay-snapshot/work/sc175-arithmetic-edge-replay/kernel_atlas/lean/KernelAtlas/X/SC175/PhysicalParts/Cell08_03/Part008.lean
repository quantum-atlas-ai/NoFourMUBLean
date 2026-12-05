import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_03.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_11_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_1.r suffix8807 = some suffix8812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.l T3_8.r T4_11.r T5_1.r ([0, 612081866728380186, 8591183112022522, 1741416519046592930, 377700935834696774] ++ tail) = some tail from by
      intro tail
      rfl) suffix8812
  | decide +kernel

theorem ok_root_8_11_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.l suffix8812 = some suffix8876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.l ([0, 2867706653215375510, 3245424794483245062, 1913436113036305190, 0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 2885765031745331742, 307, 307, 307, 307, 307, 2570601019262591582, 1, 2993750705572040710, 2795371982481490782, 3380303681887896078, 9, 1994140266858292626, 0, 307, 307, 307, 307, 307, 307, 2876577512876778358, 307, 307, 2354463421118170306, 87, 307, 9, 307, 307, 2003094689780680602, 87, 307, 975, 975, 9, 2381309097323488738, 87, 307, 2615315958417130738, 3628142355471237126, 2561470674294702998, 3056668721480851910, 3020578351885878054] ++ tail) = some tail from by
      intro tail
      rfl) suffix8876
  | decide +kernel

theorem ok_root_8_11_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.r suffix8876 = some suffix8877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.l T5_1.r ([2606449943512416294] ++ tail) = some tail from by
      intro tail
      rfl) suffix8877
  | decide +kernel

theorem ok_root_8_11_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.l suffix8877 = some suffix9131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.l ([0, 3564451146735591430, 1, 3932867599991734278, 1, 0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 307, 307, 307, 307, 87, 307, 87, 307, 1511883579223961606, 0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 307, 307, 2177884748588625926, 1, 1, 3263395654192324614, 1, 3537473820836093958, 1, 3942322069787263414, 3600663756467159734, 4589579224751563166, 4023219995010204262, 0, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 87, 87, 307, 87, 307, 87, 307, 87, 87, 87, 307, 87, 307, 87, 87, 87, 87, 0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 0, 307, 307, 307, 307, 87, 307, 87, 307, 87, 307, 307, 307, 87, 87, 87, 307, 87, 307, 307, 307, 87, 87, 87, 307, 87, 307, 87, 307, 87, 87, 87, 87, 0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 3942717743079759878, 1, 4302179623487332358, 0, 3880220892137660422, 1, 87, 307, 87, 307, 87, 87, 1, 1, 1, 1, 87, 1, 87, 1, 87, 9, 87, 4186043317598626190, 87, 87, 87, 87, 3997235257625034758, 1, 87, 1, 87, 3484246803407462950, 87, 87, 3502234813922959758, 0, 87, 307, 1, 1, 87, 87, 87, 87, 1, 1, 87, 87, 87, 1, 87, 4545751192325251406, 87, 4608261284240646662, 87, 87, 87, 87, 87, 1, 87, 87, 87, 87, 87, 4051093838840668238] ++ tail) = some tail from by
      intro tail
      rfl) suffix9131
  | decide +kernel

theorem ok_root_8_11_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.r suffix9131 = some suffix9132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.l.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.l T4_11.r T5_1.r ([2128603907949813766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9132
  | decide +kernel

theorem ok_root_8_11_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.l suffix9132 = some suffix9149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.l ([0, 630499720152888842, 8912000162861678, 1589344065733354666, 8731644499384498, 2093931941211033798, 2507682565354996398, 864687389463409930, 927323716560775130, 1035427700088653658, 1823082645997618906, 8748571954596426, 1859243383712351618, 2183440984378623034, 2498411483552326858, 936638778480428786, 1841202597095392882] ++ tail) = some tail from by
      intro tail
      rfl) suffix9149
  | decide +kernel

theorem ok_root_8_11_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.r suffix9149 = some suffix9150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.l.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.l T5_1.r ([1589115368010810302] ++ tail) = some tail from by
      intro tail
      rfl) suffix9150
  | decide +kernel

theorem ok_root_8_11_1_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix9151 = some suffix9184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 87, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9184
  | decide +kernel

theorem ok_root_8_11_1_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix9184 = some suffix9185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r ([513364048572878854] ++ tail) = some tail from by
      intro tail
      rfl) suffix9185
  | decide +kernel

theorem ok_root_8_11_1_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix9185 = some suffix9218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 307, 307, 87, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9218
  | decide +kernel

theorem ok_root_8_11_1_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix9218 = some suffix9249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9249
  | decide +kernel

theorem ok_root_8_11_1_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix9249 = some suffix9281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 8776267972794586, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9281
  | decide +kernel

theorem ok_root_8_11_1_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix9281 = some suffix9282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r ([468370734669580002] ++ tail) = some tail from by
      intro tail
      rfl) suffix9282
  | decide +kernel

theorem ok_root_8_11_1_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix9282 = some suffix9315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l ([0, 307, 307, 215, 215, 307, 307, 215, 215, 307, 307, 215, 215, 215, 215, 215, 215, 307, 307, 307, 307, 307, 307, 215, 215, 87, 307, 87, 215, 307, 307, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix9315
  | decide +kernel

theorem ok_root_8_11_1_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix9315 = some suffix9347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 307, 215, 307, 307, 307, 215, 307, 307, 307, 215, 215, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 215, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9347
  | decide +kernel

theorem ok_root_8_11_1_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix9347 = some suffix9379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l ([0, 307, 307, 307, 307, 307, 307, 307, 307, 1, 1, 1, 2408876866858381398, 1, 2669690271855243270, 1, 87, 307, 87, 307, 87, 307, 87, 307, 3047912673623085062, 1, 87, 307, 2481153736693411846, 2669970481183142286, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9379
  | decide +kernel

theorem ok_root_8_11_1_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix9379 = some suffix9380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r ([2858980928576725134] ++ tail) = some tail from by
      intro tail
      rfl) suffix9380
  | decide +kernel

theorem ok_root_8_11_1_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix9380 = some suffix9411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l ([0, 307, 307, 307, 307, 307, 307, 307, 307, 1, 1, 2912423320563339270, 1, 3164150357223575558, 1, 87, 307, 87, 307, 87, 87, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9411
  | decide +kernel

theorem ok_root_8_11_1_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix9411 = some suffix9428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9428
  | decide +kernel

theorem ok_root_8_11_1_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix9428 = some suffix9460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l ([0, 1035692958755583098, 307, 307, 307, 333263761580193466, 765608583663064562, 567152287089161794, 810644850180191546, 1715516359967765134, 2004097605679640870, 1976382502847115814, 2247028480497676406, 1035631497664525482, 1283022000259855426, 1499607258856682190, 307, 307, 87, 307, 315248968524691354, 783622587613943498, 288227722507646746, 307, 1625795571635696230, 2066892751084327598, 87, 307, 918730962269705522, 1364586570353964154, 1089718544918115426, 1508701887094477702] ++ tail) = some tail from by
      intro tail
      rfl) suffix9460
  | decide +kernel

theorem ok_root_8_11_1_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix9460 = some suffix9461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r ([1868787144415359710] ++ tail) = some tail from by
      intro tail
      rfl) suffix9461
  | decide +kernel

theorem ok_root_8_11_1_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix9461 = some suffix9494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l ([0, 307, 307, 215, 215, 215, 215, 215, 215, 2246220669203247550, 2507859481942020102, 215, 215, 1543896913466618854, 1751475002856698462, 215, 215, 87, 307, 87, 215, 307, 307, 215, 215, 87, 307, 87, 215, 1418050789967918054, 1706860433647784462, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix9494
  | decide +kernel

theorem ok_root_8_11_1_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix9494 = some suffix9525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.l T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r ([0, 307, 307, 215, 307, 307, 307, 215, 215, 1, 215, 1, 2022112141527412982, 215, 215, 307, 307, 215, 307, 307, 307, 215, 215, 307, 307, 307, 307, 307, 307, 215, 215] ++ tail) = some tail from by
      intro tail
      rfl) suffix9525
  | decide +kernel

theorem ok_root_8_11_1_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l suffix9525 = some suffix9558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.l ([0, 87, 307, 87, 87, 87, 307, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9558
  | decide +kernel

theorem ok_root_8_11_1_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r suffix9558 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.l T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_8_11_1_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l suffix9583 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 307, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_8_11_1_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r suffix9616 = some suffix9649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.l T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9649
  | decide +kernel

theorem ok_root_8_11_1_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l suffix9649 = some suffix9682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.l ([0, 87, 307, 87, 307, 307, 307, 307, 307, 87, 307, 87, 87, 307, 307, 87, 307, 87, 307, 87, 87, 307, 307, 87, 307, 87, 87, 87, 87, 87, 307, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9682
  | decide +kernel

theorem ok_root_8_11_1_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r suffix9682 = some suffix9683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.l T5_1.l.r ([747399634277198114] ++ tail) = some tail from by
      intro tail
      rfl) suffix9683
  | decide +kernel

theorem ok_root_8_11_1_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l suffix9683 = some suffix9716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 307, 87, 307, 307, 307, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9716
  | decide +kernel

theorem ok_root_8_11_1_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r suffix9716 = some suffix9749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.l T3_8.r.r T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix9749
  | decide +kernel

theorem ok_root_8_11_1_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l suffix9749 = some suffix9782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3119833465188164094, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9782
  | decide +kernel

theorem ok_root_8_11_1_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r suffix9782 = some suffix9783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.l T5_1.l.r ([2858571910636250046] ++ tail) = some tail from by
      intro tail
      rfl) suffix9783
  | decide +kernel

theorem ok_root_8_11_1_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l suffix9783 = some suffix9816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9816
  | decide +kernel

theorem ok_root_8_11_1_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r suffix9816 = some suffix9849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.l T4_11.r.r T5_1.l.r ([0, 307, 307, 307, 307, 87, 307, 87, 307, 307, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9849
  | decide +kernel

theorem ok_root_8_11_1_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l suffix9849 = some suffix9882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 307, 87, 87, 87, 2129635283030574146, 87, 87, 918730541983200810, 1436520744764818826, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9882
  | decide +kernel

theorem ok_root_8_11_1_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r suffix9882 = some suffix9883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.l T5_1.l.r ([2084370588853544378] ++ tail) = some tail from by
      intro tail
      rfl) suffix9883
  | decide +kernel

theorem ok_root_8_11_1_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l suffix9883 = some suffix9916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9916
  | decide +kernel

theorem ok_root_8_11_1_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r suffix9916 = some suffix9949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_8.r.r T2_3.r.r T3_8.r.r T4_11.r.r T5_1.l.r ([0, 87, 307, 87, 307, 307, 307, 215, 307, 87, 307, 87, 307, 307, 307, 87, 307, 87, 307, 87, 87, 87, 307, 87, 307, 87, 87, 87, 87, 87, 307, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix9949
  | decide +kernel

theorem ok_root_8_11_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.l.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.l suffix9150 = some suffix9949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.l suffix9151 = some suffix9949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
            · exact ok_root_8_11_1_b30_b0
            · exact ok_root_8_11_1_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
            · exact ok_root_8_11_1_b30_b2
            · exact ok_root_8_11_1_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_8_11_1_b30_b4
            · exact ok_root_8_11_1_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
            · exact ok_root_8_11_1_b30_b6
            · exact ok_root_8_11_1_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9379)
            · exact ok_root_8_11_1_b30_b8
            · exact ok_root_8_11_1_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9411)
            · exact ok_root_8_11_1_b30_b10
            · exact ok_root_8_11_1_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_8_11_1_b30_b12
            · exact ok_root_8_11_1_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9494)
            · exact ok_root_8_11_1_b30_b14
            · exact ok_root_8_11_1_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9558)
            · exact ok_root_8_11_1_b30_b16
            · exact ok_root_8_11_1_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_8_11_1_b30_b18
            · exact ok_root_8_11_1_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
            · exact ok_root_8_11_1_b30_b20
            · exact ok_root_8_11_1_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9716)
            · exact ok_root_8_11_1_b30_b22
            · exact ok_root_8_11_1_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9849)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9782)
            · exact ok_root_8_11_1_b30_b24
            · exact ok_root_8_11_1_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9816)
            · exact ok_root_8_11_1_b30_b26
            · exact ok_root_8_11_1_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9882)
            · exact ok_root_8_11_1_b30_b28
            · exact ok_root_8_11_1_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9916)
            · exact ok_root_8_11_1_b30_b30
            · exact ok_root_8_11_1_b30_b31

theorem ok_root_8_11_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.r suffix9949 = some suffix9962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_8.r.v).add T4_11.r.v).add T5_1.r.v) T1_8.r T2_3.r T3_8.r T4_11.r T5_1.r ([0, 2156524940300567510, 2462884064565166454, 1143910190024926514, 1, 2525872885858910822, 2336255509324605010, 2642188383561057818, 1715145866250086426, 2867517537256473698, 3218666367064277870, 2381361873781024210, 2633501880472110394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9962
  | decide +kernel

theorem ok_root_8_11_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_8.v).add T4_11.v).add T5_1.v) T1_8 T2_3 T3_8 T4_11 T5_1 suffix7944 = some suffix9962 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_3 T3_8 T4_11 T5_1 suffix7945 = some suffix9962
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8231)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_8_11_1_b0
            · exact ok_root_8_11_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_8_11_1_b2
            · exact ok_root_8_11_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_8_11_1_b4
            · exact ok_root_8_11_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8129)
            · exact ok_root_8_11_1_b6
            · exact ok_root_8_11_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8135)
            · exact ok_root_8_11_1_b8
            · exact ok_root_8_11_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
            · exact ok_root_8_11_1_b10
            · exact ok_root_8_11_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
            · exact ok_root_8_11_1_b12
            · exact ok_root_8_11_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_8_11_1_b14
            · exact ok_root_8_11_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8304)
            · exact ok_root_8_11_1_b16
            · exact ok_root_8_11_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_8_11_1_b18
            · exact ok_root_8_11_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8518)
            · exact ok_root_8_11_1_b20
            · exact ok_root_8_11_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
            · exact ok_root_8_11_1_b22
            · exact ok_root_8_11_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8876)
            · exact ok_root_8_11_1_b24
            · exact ok_root_8_11_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9131)
            · exact ok_root_8_11_1_b26
            · exact ok_root_8_11_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
            · exact ok_root_8_11_1_b28
            · exact ok_root_8_11_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9949)
            · exact ok_root_8_11_1_b30
            · exact ok_root_8_11_1_b31

theorem ok_root_8_11_2 : run_root_8_11 T5_2 suffix9962 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_3 : run_root_8_11 T5_3 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_4 : run_root_8_11 T5_4 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_5 : run_root_8_11 T5_5 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_6 : run_root_8_11 T5_6 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_7 : run_root_8_11 T5_7 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_8 : run_root_8_11 T5_8 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_9 : run_root_8_11 T5_9 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_10 : run_root_8_11 T5_10 suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_8_11_11 : run_root_8_11 T5_11 suffix9963 = some suffix9973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_11 T5_11 ([0, 618906045787183322, 304480423578606154, 1551098022727522114, 1114908239431252346, 320661567223847546, 6943824202414850, 1460186020753438850, 844340495377824338, 1631766862984731282] ++ tail) = some tail from by
      intro tail
      rfl) suffix9973
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2754 = some suffix9973 := by
  have h12 : allH [] run_root_8_11 suffix9973 = some suffix9973 := rfl
  have h11 := prepend (f := run_root_8_11) ok_root_8_11_11 h12
  have h10 := prepend (f := run_root_8_11) ok_root_8_11_10 h11
  have h9 := prepend (f := run_root_8_11) ok_root_8_11_9 h10
  have h8 := prepend (f := run_root_8_11) ok_root_8_11_8 h9
  have h7 := prepend (f := run_root_8_11) ok_root_8_11_7 h8
  have h6 := prepend (f := run_root_8_11) ok_root_8_11_6 h7
  have h5 := prepend (f := run_root_8_11) ok_root_8_11_5 h6
  have h4 := prepend (f := run_root_8_11) ok_root_8_11_4 h5
  have h3 := prepend (f := run_root_8_11) ok_root_8_11_3 h4
  have h2 := prepend (f := run_root_8_11) ok_root_8_11_2 h3
  have h1 := prepend (f := run_root_8_11) ok_root_8_11_1 h2
  have h0 := prepend (f := run_root_8_11) ok_root_8_11_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix336 = some suffix9973 := by
  have h12 : allH [] run_root_8 suffix9973 = some suffix9973 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add v.v) T1_8 T2_3 T3_9 v L5

noncomputable def run_root_9_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_9.v).add T4_0.v).add v.v) T1_8 T2_3 T3_9 T4_0 v

theorem ok_root_9_0_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.l suffix9974 = some suffix9974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9974
  | decide +kernel

theorem ok_root_9_0_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.r suffix9974 = some suffix9975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.l T5_0.r ([601894169953118610] ++ tail) = some tail from by
      intro tail
      rfl) suffix9975
  | decide +kernel

theorem ok_root_9_0_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.l suffix9975 = some suffix9975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9975
  | decide +kernel

theorem ok_root_9_0_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.r suffix9975 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.l T4_0.r T5_0.r ([1416728983028582666] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_9_0_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.l suffix9976 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_9_0_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.r suffix9976 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_9_0_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.l suffix9976 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_9_0_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.r suffix9976 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.l T3_9.r T4_0.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_9_0_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.l suffix9976 = some suffix9977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9977
  | decide +kernel

theorem ok_root_9_0_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.r suffix9977 = some suffix9992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.l T5_0.r ([0, 9, 9, 9, 1088115529063962842, 9, 1425568970616895634, 9, 9, 9, 1497898977250793322, 9, 1812834437846742826, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9992
  | decide +kernel

theorem ok_root_9_0_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.l suffix9992 = some suffix9992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9992
  | decide +kernel

theorem ok_root_9_0_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.r suffix9992 = some suffix9993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.l.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.l T4_0.r T5_0.r ([2020096717599164306] ++ tail) = some tail from by
      intro tail
      rfl) suffix9993
  | decide +kernel

theorem ok_root_9_0_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.l suffix9993 = some suffix9993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9993
  | decide +kernel

theorem ok_root_9_0_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.r suffix9993 = some suffix9994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.l.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.l T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9994
  | decide +kernel

theorem ok_root_9_0_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.l suffix9994 = some suffix9994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.l.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9994
  | decide +kernel

theorem ok_root_9_0_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.r suffix9994 = some suffix9995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_9.r.v).add T4_0.r.v).add T5_0.r.v) T1_8.l T2_3.r T3_9.r T4_0.r T5_0.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9995
  | decide +kernel

theorem ok_root_9_0_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_0.l suffix9995 = some suffix9995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_9.l.v).add T4_0.l.v).add T5_0.l.v) T1_8.r T2_3.l T3_9.l T4_0.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9995
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_03
