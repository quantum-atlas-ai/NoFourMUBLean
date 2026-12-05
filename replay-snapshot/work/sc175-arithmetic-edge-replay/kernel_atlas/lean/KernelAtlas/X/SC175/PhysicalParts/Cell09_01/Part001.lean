import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_01.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.r suffix1076 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_2_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.l suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.l ([2282443065318247798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_2_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.r suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_2_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.l suffix1077 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.l ([0, 8290521252199446, 781946288268934286, 8669456414301686, 0, 551, 551, 535, 535, 551, 537731562153942838, 7886519607786218, 169210448568851726, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 0, 551, 194868652849627030, 551, 551, 551, 551, 551, 551, 535, 535, 551, 535, 551, 535, 551, 551, 6931457284824350, 551, 551, 6166094720679574, 551, 14751158945423358, 551, 331111336878210246, 551, 276874627303202294, 551, 168893789446634758, 551, 551, 801636358165551506, 1417529979301018194, 1328558587361139162, 1472074551217273878, 639225820753164362, 1025677229410613754, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 0, 535, 535, 535, 535, 535, 535, 551, 535, 535, 535, 535, 535, 535, 535, 535, 535, 551, 535, 551, 551, 551, 535, 551, 551, 801126468670191722, 535, 551, 535, 551, 535, 551, 535, 7948473890143246, 7248373626871358, 378149343720372858, 530593530955856958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.r suffix1225 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.l T5_9.r ([0, 1415854324628115254, 979084325850070318, 0, 527453620492300286, 1031523059722809342, 535, 535, 535, 535, 535, 535, 393475636921359838, 374995045691260766, 1966313825177865254, 1542808334882699954, 0, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 2073318297690524814, 1254674715385265214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_2_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.l suffix1264 = some suffix1406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.l ([0, 1237599473503628542, 0, 551, 551, 2011792746223373274, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 1921483486797769642, 0, 2369428782475378686, 551, 2504008491292442254, 551, 551, 551, 551, 1163197507927314430, 551, 551, 2048458383813888418, 2129575103260978430, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 535, 551, 551, 551, 535, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 9, 0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 8230609121475982, 205257935817056254, 9, 997681509989568510, 1219910049400543786, 630025183540543046, 1759713333141318742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1406
  | decide +kernel

theorem ok_root_2_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.r suffix1406 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.r T3_2.r T4_10.r T5_9.r ([0, 0, 1585272905264885638, 1441500356677758974, 551, 595, 551, 761878466972708862, 2459394603599454206, 2497703653727309822, 0, 535, 595, 535, 535, 551, 595, 535, 535, 595, 535, 535, 551, 595, 551, 595, 551, 535, 535, 551, 595, 2621785681673629694, 0, 551, 551, 2816541344877223934, 551, 1236554763163852582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.l.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.l T3_2.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.l suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.r suffix1444 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_2_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.l suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.l ([1142728756946693558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_2_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.r suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_1.r.v).add T3_2.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_1.r T3_2.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_2_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_2.v).add T4_10.v).add T5_9.v) T1_9 T2_1 T3_2 T4_10 T5_9 suffix1048 = some suffix1445 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_1 T3_2 T4_10 T5_9 suffix1049 = some suffix1445
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1075)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_10_9_b0
            · exact ok_root_2_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_2_10_9_b2
            · exact ok_root_2_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_10_9_b4
            · exact ok_root_2_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1074)
            · exact ok_root_2_10_9_b6
            · exact ok_root_2_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
            · exact ok_root_2_10_9_b8
            · exact ok_root_2_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_2_10_9_b10
            · exact ok_root_2_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_10_9_b12
            · exact ok_root_2_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1406)
            · exact ok_root_2_10_9_b14
            · exact ok_root_2_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b16
            · exact ok_root_2_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b18
            · exact ok_root_2_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b20
            · exact ok_root_2_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b22
            · exact ok_root_2_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b24
            · exact ok_root_2_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b26
            · exact ok_root_2_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_2_10_9_b28
            · exact ok_root_2_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_2_10_9_b30
            · exact ok_root_2_10_9_b31

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix1446 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1017 = some suffix1446 := by
  have h12 : allH [] run_root_2_10 suffix1446 = some suffix1446 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix1446 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 1705099942048607422, 0, 1695116900571312126, 0, 2739705886649098238, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix982 = some suffix1453 := by
  have h12 : allH [] run_root_2 suffix1453 = some suffix1453 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add v.v) T1_9 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1453 = some suffix1464 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 2291051210570874198, 2561179635404512862, 2084035234307562894, 1750540328135302326, 2182850938832690814, 0, 1106666815663021686, 2685556356279987574, 2639116719299791642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1464
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1464 = some suffix1470 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([3307369927413579206, 0, 2920860206924672246, 2740707537405881750, 0, 2191461853964119190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1470
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1470 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([3190688864417082090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1471 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1471 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([3528288839924295890, 4210870495059392610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1473 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1473 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix1473 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix1473 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix1473 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 7848324530272122, 0, 6748676243196642, 7539212253026538, 1362250933990578730, 6915845061646106, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_1.v).add T3_3.v).add T4_10.v).add v.v) T1_9 T2_1 T3_3 T4_10 v

theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix1481 = some suffix1481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1481
  | decide +kernel

theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix1481 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_10 T5_8 ([0, 0, 21, 21, 7488027617401466, 7277093334612426, 0, 6820142980517078, 7647228100377514, 1133292365904366386, 7330663534631594, 6257815374208078, 0, 8177885298604034, 8574378404804666, 7940700184008506, 8231597375330090, 594340633125057866, 1184242459131516314, 954585575652635658, 0, 1161021409207388282, 9, 926746521057245074, 1741577159424043010, 1895275059487712906, 1778190462837802354, 449645701093562834, 7471264104715906, 1160093906725247098, 1016426662263220978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.l suffix1513 = some suffix1530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.l ([0, 6098005550534054, 149135372338253822, 21, 4844528631353278, 6836250308025218, 6017733342010782, 6480901209738662, 5336508461461470, 21, 5859824507280622, 6414793421544434, 5152185603129054, 7003530249640990, 6246628825734670, 21, 6071059135815038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1530
  | decide +kernel

theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.r suffix1530 = some suffix1533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.l T5_9.r ([0, 833224509483446270, 833172136484540174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1533
  | decide +kernel

theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.l suffix1533 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.l ([0, 5592951361581038, 860432009776926718, 834053612129480702, 1504236208284749822, 5434741971652374, 707072325469892598, 6257158667300654, 0, 1121604711114395646, 1, 1747403290210406278, 1058492838135844862, 1540237260935237446, 1747403376034303814, 2044640822751047286, 551, 1414136299662495686, 551, 1999604783561182910, 551, 1423143610519310206, 551, 2017619259321388678, 311501697651191806, 122719661299195902, 1, 725885948841676798, 23543832724570110, 716491326990446590, 662721333689880574, 1243096304995872766, 906705456714215422, 1657605044697460734, 5949480288292350, 644083537504817150, 735098286215647086, 1585274874922471270, 6907236512324950, 32820097939685374, 6793702344142710, 762170853569236990, 6678761549544630, 5556942658436950, 6442022075432598, 608661687321079806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.r suffix1579 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.l T4_10.r T5_9.r ([0, 1585273600391163686, 2134713304333340286, 1558252208668102214, 2089677368130694598, 662184961120120830, 1333072304231665550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.l suffix1586 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.l ([0, 6256661357656922, 5038145564474894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.r suffix1589 = some suffix1590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.l T5_9.r ([860194532529999094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1590
  | decide +kernel

theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.l suffix1590 = some suffix1591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.l ([373806892418473678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1591
  | decide +kernel

theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.r suffix1591 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_1.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_1.l T3_3.r T4_10.r T5_9.r ([1711375084895718534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_3_10_9_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix1593 = some suffix1594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l ([7565982020917730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1594
  | decide +kernel

theorem ok_root_3_10_9_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix1594 = some suffix1595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r ([6729619625196606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1595
  | decide +kernel

theorem ok_root_3_10_9_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix1595 = some suffix1628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1628
  | decide +kernel

theorem ok_root_3_10_9_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix1628 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r ([0, 551, 551, 551, 551, 551, 999, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 6087110255296102, 551, 551, 6729662516132966, 999, 551, 999, 551, 551, 551, 551, 551, 999, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_3_10_9_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix1661 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l ([7311324903856394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_3_10_9_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix1662 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r ([6448750238817098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_3_10_9_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix1663 = some suffix1694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l ([0, 551, 551, 551, 551, 25844520708995090, 999, 80086031554049938, 999, 551, 551, 551, 551, 431665569096267274, 999, 551, 551, 21, 7310616418933370, 26051159873550514, 551, 999, 21, 999, 296495664177608554, 551, 551, 551, 999, 377719181883209378, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix1694
  | decide +kernel

theorem ok_root_3_10_9_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix1694 = some suffix1727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r ([0, 999, 999, 551, 999, 999, 999, 999, 999, 551, 999, 551, 551, 999, 999, 551, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 999, 551, 551, 999, 999, 999, 999] ++ tail) = some tail from by
      intro tail
      rfl) suffix1727
  | decide +kernel

theorem ok_root_3_10_9_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix1727 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l ([557836130540582666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_3_10_9_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix1728 = some suffix1729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r ([593191142577666354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1729
  | decide +kernel

theorem ok_root_3_10_9_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix1729 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l ([0, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_3_10_9_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix1762 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r ([0, 551, 535, 551, 535, 551, 551, 551, 551, 535, 535, 551, 535, 551, 327, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 535, 551, 551, 551, 551, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_3_10_9_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix1795 = some suffix1796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l ([485497538426697194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1796
  | decide +kernel

theorem ok_root_3_10_9_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix1796 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r ([484762348238665754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_3_10_9_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix1797 = some suffix1828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l ([0, 551, 551, 551, 551, 837473431938135058, 999, 551, 551, 551, 551, 551, 551, 1328559433990337222, 327, 551, 551, 551, 551, 551, 551, 5, 765477453257766098, 551, 5, 551, 551, 551, 5, 1265509090553787302, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1828
  | decide +kernel

theorem ok_root_3_10_9_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix1828 = some suffix1861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.l T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r ([0, 551, 327, 551, 551, 327, 327, 551, 327, 327, 327, 327, 327, 327, 327, 327, 327, 551, 999, 551, 551, 999, 999, 551, 999, 551, 999, 551, 551, 999, 999, 551, 551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1861
  | decide +kernel

theorem ok_root_3_10_9_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l suffix1861 = some suffix1861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1861
  | decide +kernel

theorem ok_root_3_10_9_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r suffix1861 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.l T5_9.l.r ([7072692771134502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_3_10_9_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l suffix1862 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.l ([7654200078629690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_3_10_9_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r suffix1863 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.l T4_10.l.r T5_9.l.r ([6897105532198222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_3_10_9_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l suffix1864 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_3_10_9_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r suffix1864 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_3_10_9_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l suffix1864 = some suffix1865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.l ([7399457104173690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1865
  | decide +kernel

theorem ok_root_3_10_9_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r suffix1865 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.l.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.l T3_3.l.r T4_10.l.r T5_9.l.r ([6607311262514302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_3_10_9_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l suffix1866 = some suffix1866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1866
  | decide +kernel

theorem ok_root_3_10_9_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r suffix1866 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.l T5_9.l.r ([278009460029389466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

theorem ok_root_3_10_9_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l suffix1867 = some suffix1868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.l ([305766745447070042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1868
  | decide +kernel

theorem ok_root_3_10_9_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r suffix1868 = some suffix1869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.l T4_10.l.r T5_9.l.r ([314091393712651122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1869
  | decide +kernel

theorem ok_root_3_10_9_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l suffix1869 = some suffix1869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1869
  | decide +kernel

theorem ok_root_3_10_9_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r suffix1869 = some suffix1870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.l T5_9.l.r ([133630913215986130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1870
  | decide +kernel

theorem ok_root_3_10_9_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l suffix1870 = some suffix1871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.l ([242426500702271570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1871
  | decide +kernel

theorem ok_root_3_10_9_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r suffix1871 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_1.r.r.v).add T3_3.l.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_9.l.r T2_1.r.r T3_3.l.r T4_10.l.r T5_9.l.r ([214652129183267442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_01
