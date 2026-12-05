import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_02.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.r suffix2406 = some suffix2406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.l T4_3.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2406
  | decide +kernel

theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.l suffix2406 = some suffix2410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.l ([0, 1282076737961719530, 1633950849560360778, 1133910107604645770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2410
  | decide +kernel

theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.r suffix2410 = some suffix2413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.l T5_10.r ([0, 9, 1409139363945642002] ++ tail) = some tail from by
      intro tail
      rfl) suffix2413
  | decide +kernel

theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.l suffix2413 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.l ([1043174353878906890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel

theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.r suffix2414 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_4.r T4_3.r T5_10.r ([1877530690237495530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.l suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.r suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.l suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.r suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.l T4_3.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.l suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.r suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.l suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.r suffix2415 = some suffix2415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_4.r T4_3.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2415
  | decide +kernel

theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.l suffix2415 = some suffix2594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.l ([0, 17, 0, 1159, 1159, 1159, 17, 17, 1159, 1159, 1159, 1159, 1522222965371423974, 1531229692272111094, 2508512414937307562, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 2323863517174914406, 1360093172079295510, 1450551251711294846, 17, 0, 17, 1159, 1159, 1159, 1159, 1159, 17, 1159, 1159, 1159, 17, 0, 17, 17, 17, 17, 1159, 1159, 1159, 1199, 1159, 17, 17, 17, 17, 1199, 1199, 1159, 1159, 1199, 1199, 17, 17, 17, 1199, 0, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 2562555624214607486, 0, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 17, 4264915736854608282, 17, 3769519164058585358] ++ tail) = some tail from by
      intro tail
      rfl) suffix2594
  | decide +kernel

theorem ok_root_4_3_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.r suffix2594 = some suffix2799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.l T5_10.r ([0, 2206769636058443422, 1576264816810217430, 1937423058615291726, 0, 1159, 1159, 1159, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 1159, 3272621709255929334, 0, 1159, 735573286564871718, 420400477595393470, 1159, 67, 1159, 638077519236430434, 67, 67, 1159, 67, 67, 67, 67, 67, 1159, 1103931672521474038, 671832398949203726, 915444592952049222, 1159, 1159, 1159, 899127890564610714, 0, 67, 67, 67, 67, 67, 67, 1956198317708606806, 0, 17, 2567058474073820366, 1159, 67, 17, 2440957615863540982, 17, 2558051360701607110, 67, 3098482679982771846, 0, 1963575574519360966, 763, 763, 763, 1891517868829142534, 67, 763, 763, 1954568220629151214, 1954568023119400534, 1567258214781939374, 1540236337937198902, 763, 763, 763, 763, 763, 67, 763, 763, 17, 17, 2314856517110082934, 1954568306520075718, 763, 2531028135229394870, 0, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 4607368352269983578, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 4607650364674890866, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 4494623725655183358, 1159, 1112710216533729278, 1159, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 763, 67, 67, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1324942305654738694, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 2368899308627029342, 4111793066809904406, 0, 1279027181517664142, 1159, 1159, 3770287661885946970, 4309950337734261414, 4607407351366306886, 1159, 1159, 1159, 1159, 4608066860182703690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2799
  | decide +kernel

theorem ok_root_4_3_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.l suffix2799 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.l ([0, 986294154792152462, 860192588046671638, 5, 582592246193322826, 1077671322433092570, 1558251848398744630, 0, 1199, 1199, 1199, 1199, 1199, 1199, 17, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 1199, 887214289032732166, 0, 1199, 1159, 1199, 1199, 1159, 1199, 1199, 1159, 0, 1159, 1159, 1199, 1199, 1159, 1159, 1199, 1199, 1199, 1199, 1199, 1159, 1159, 1199, 1159, 1159, 1199, 1199, 1159, 1159, 1199, 1159, 1199, 1199, 1199, 1199, 1159, 1159, 1199, 1199, 5, 708737128179169610, 1855488916965575894, 1441158086021020234, 0, 1159, 1199, 1199, 1159, 1159, 1199, 1172308599221778882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_4_3_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.r suffix2880 = some suffix2969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.l T4_3.r T5_10.r ([0, 1149073221978570518, 1042671281431747450, 1660148215144889066, 1560400520466348938, 1612293811573755566, 1937264729251245774, 1140030838544752198, 13, 0, 763, 67, 1199, 763, 67, 67, 1199, 763, 635680456787328758, 897346631676313118, 1199, 816787613506075870, 1159, 926096720511629842, 1199, 809073481915300298, 763, 67, 763, 763, 67, 67, 763, 67, 1199, 763, 1199, 763, 1159, 67, 1199, 763, 0, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 67, 67, 980324573905811922, 67, 67, 763, 763, 67, 67, 67, 67, 763, 763, 763, 763, 67, 67, 763, 67, 1096749661634361786, 1723216202349025706, 1945560097906945614, 0, 898582627697556138, 1061011135215368850, 1199, 1225062669907730422, 1199, 1199, 1159, 3846888408412584494, 1199, 1199, 3671748717493968026, 1605471701397428714, 2047369822260754882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2969
  | decide +kernel

theorem ok_root_4_3_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.l suffix2969 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.l ([0, 1921359993639007306, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1663132881469306646, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 9, 2138917455995122454, 9, 5, 1993856009700898354, 3145724555443802390, 0, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 1159, 1159, 2103906021813515450, 0, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 67, 1159, 67, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 3030278931198149286, 2426937387506978822, 2679323409547211086, 3860049866708666282, 2343845026775167750, 3220797577804904214, 2805204167938961998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_4_3_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.r suffix3066 = some suffix3207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.l T5_10.r ([0, 0, 1159, 67, 67, 67, 67, 67, 1159, 9, 0, 1159, 67, 1159, 1026350868254947106, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 2389345342483631414, 2373113175013069906, 9, 9, 2363726884765415130, 0, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 1159, 67, 1159, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 9, 2841452712664408798, 2967553270302327834, 9, 9, 3739049479655754010, 3852250240458640170, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3207
  | decide +kernel

theorem ok_root_4_3_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.l suffix3207 = some suffix3249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.l ([0, 5, 1174345773463107042, 5, 1685611302052951298, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 5, 1300455402432885734, 1931549855692165126, 2184243757866348566, 5, 5, 0, 1159, 1159, 1159, 1159, 1159, 2445329270524645574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3249
  | decide +kernel

theorem ok_root_4_3_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.r suffix3249 = some suffix3347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_4.r T4_3.r T5_10.r ([0, 1454078569339680386, 1769857672804300610, 1914027050096415686, 2166228362907383034, 1841273624665782002, 0, 67, 67, 1159, 67, 67, 67, 1159, 67, 1159, 67, 1159, 1201929603954767426, 1159, 67, 1159, 67, 67, 1159, 67, 67, 67, 1159, 67, 1159, 67, 1159, 1159, 1159, 67, 1159, 67, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1265094176081442442, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1562156207643292810, 1868910476771980634, 2436445019129213414, 2634603119231849318, 1995091843783373294, 2229278715118400358, 0, 1159, 1159, 5, 1159, 1159, 1159, 1159, 1159, 1553421592468387106, 1159, 1159, 1159, 1159, 3307573431871994486, 1931354456662734066, 2238143927293048250, 2652485773822440086, 2796591925286835206, 5, 2481480216706855862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3347
  | decide +kernel

theorem ok_root_4_3_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.l suffix3347 = some suffix3348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.l ([4026224025208838650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3348
  | decide +kernel

theorem ok_root_4_3_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.r suffix3348 = some suffix3349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.l T5_10.r ([3886611457440816598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3349
  | decide +kernel

theorem ok_root_4_3_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.l suffix3349 = some suffix3350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.l ([2914414949004474578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3350
  | decide +kernel

theorem ok_root_4_3_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.r suffix3350 = some suffix3351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.l T4_3.r T5_10.r ([3554166944464546750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3351
  | decide +kernel

theorem ok_root_4_3_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.l suffix3351 = some suffix3352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.l ([3154008864458782314] ++ tail) = some tail from by
      intro tail
      rfl) suffix3352
  | decide +kernel

theorem ok_root_4_3_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.r suffix3352 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.l T5_10.r ([3955375862684666390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_4_3_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.l suffix3353 = some suffix3354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3354
  | decide +kernel

theorem ok_root_4_3_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.r suffix3354 = some suffix3356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_4.r T4_3.r T5_10.r ([0, 2660744218930050418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3356
  | decide +kernel

theorem ok_root_4_3_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_4.v).add T4_3.v).add T5_10.v) T1_4 T2_2 T3_4 T4_3 T5_10 suffix2394 = some suffix3356 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_4 T4_3 T5_10 suffix2395 = some suffix3356
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_4_3_10_b0
            · exact ok_root_4_3_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2406)
            · exact ok_root_4_3_10_b2
            · exact ok_root_4_3_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
            · exact ok_root_4_3_10_b4
            · exact ok_root_4_3_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_4_3_10_b6
            · exact ok_root_4_3_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b8
            · exact ok_root_4_3_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b10
            · exact ok_root_4_3_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b12
            · exact ok_root_4_3_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2415)
            · exact ok_root_4_3_10_b14
            · exact ok_root_4_3_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_4_3_10_b16
            · exact ok_root_4_3_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_4_3_10_b18
            · exact ok_root_4_3_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
            · exact ok_root_4_3_10_b20
            · exact ok_root_4_3_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3249)
            · exact ok_root_4_3_10_b22
            · exact ok_root_4_3_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
            · exact ok_root_4_3_10_b24
            · exact ok_root_4_3_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
            · exact ok_root_4_3_10_b26
            · exact ok_root_4_3_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
            · exact ok_root_4_3_10_b28
            · exact ok_root_4_3_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
            · exact ok_root_4_3_10_b30
            · exact ok_root_4_3_10_b31

theorem ok_root_4_3_11 : run_root_4_3 T5_11 suffix3356 = some suffix3422 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_11 ([0, 0, 2973338933659463574, 4574545821316557506, 3583822971453852482, 0, 13, 0, 67, 763, 67, 763, 67, 67, 67, 763, 67, 763, 13, 0, 2697555824891492282, 9, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 3391057841919166202, 9, 3300695698561378010, 0, 0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 2985882614837937946, 2238187865017767578, 13, 2814746863783122066, 2976876261356168570, 2436444027360744602, 3003896995891115698, 2517287896452978418, 9, 3593753760165783602, 3728606739121248082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3422
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2384 = some suffix3422 := by
  have h12 : allH [] run_root_4_3 suffix3422 = some suffix3422 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

theorem ok_root_4_4 : run_root_4 T4_4 suffix3422 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 0, 1140488750443264218, 2245369876618230002, 1588259348822356598, 2300939193120969734, 0, 2814059279637530378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix3430 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix3430 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix3430 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix3430 = some suffix3430 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3430
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3430 = some suffix3432 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3432
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3432 = some suffix3434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3434
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3434 = some suffix3434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3434
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2356 = some suffix3434 := by
  have h12 : allH [] run_root_4 suffix3434 = some suffix3434 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix3434 = some suffix3452 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2406763831459957210, 0, 0, 0, 0, 2777562651775144878, 3020919372826518914, 2507799595723935750, 2904318011537404718, 9, 9, 2984736747259957686, 3156114901671523458, 0, 3201616652788426114, 0, 0, 2496625065667242194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3452
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3452 = some suffix3457 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([9, 1749299922939681570, 0, 0, 1660063254286371538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3457
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3457 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([6794170563099634, 0, 0, 7294676954869142, 0, 0, 7796107046283362, 0, 0, 8936612728005350, 1211212856590103014, 8143320263961058, 0, 8311447395992682, 21, 8495421113468410, 0, 143780624689152006, 1237803317953867782, 7967759525299602, 8346240088609646, 8293699317576694, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3481 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 7268744261941146, 0, 0, 0, 1152471618151243782, 8671164211905254, 252199649294508054, 0, 1327760039496531974, 1777882515942989830, 1, 8627321160966438, 8636220283084830, 657013682763300870, 881991465544015878, 1098190301528711174, 1507780338475606022, 1, 0, 0, 0, 1318770183001513990, 1435696810737614854, 1814236604700385286, 1940029505283276806, 2129286362907238406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3508 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1963577165927410578, 1270023167153081234, 1612296481453984274, 0, 1477215488495083270, 157828293456158438, 789963125623365022, 5417866701945610, 1549246248906734670, 653030284131073078, 5409275563785726, 1397118265434500422, 1103390606886362002, 1217620432399760398, 0, 0, 40681928301226898, 788138308242762074, 5312684202141634, 0, 0, 5738889771063770, 6495043971168994, 6117001721420058, 6662084132682274, 5774314409777498, 6609547484789450, 6767774444698090, 6609487396744334, 6512602836798050, 6846673555368650, 6072866696206738, 6468544609950202, 21, 0, 5818020466767970, 6301599088843090, 13, 6442250811988202, 5162935051180250, 6028997455895058, 5637786727471154, 6275193738869106, 5967476646394034, 6169700953593946, 40541036354549682, 5514589608909098, 5075060431402778, 5844340093376674, 6363240325339402, 5163175418492930, 6108316677134770, 13, 6354495838935298, 6029126514767938, 6213758661089242, 148697950699017874, 5576325317925002, 5031337639318994, 5897271152990194, 0, 6626934003030530, 21, 6591740806159090, 6706021539134034, 7004993897978626, 6345562357250426, 21, 21, 6160861491452458, 6591732274903786, 6345493688088994, 6688420763163234, 6715006078212834, 9, 6811677499800106, 7137012317559578, 6415991105206594, 6521467046238426, 6732478588049818, 6266526067227106, 6732563979967202, 6433566111373642, 6794059560720970, 0, 6002713010821042, 6477426728212714, 21, 5549912032212650, 6125720664561714, 21, 6547932777191538, 13, 6169855664699250, 6389680789763850, 0, 21, 21, 6503754768750898, 21, 21, 6890773869083034, 21, 6574226449602770, 6855563693668810, 6697311781664866, 21, 321369652895378478, 826695618673683550, 0, 6222871738784066, 6451450195900522, 5642519144314802, 5959058410034946, 0, 6899878247946970, 6961348222409218, 6407417893484930, 6917410405047002, 6548061131528410, 6943704521914922, 6601154842204434, 6715392734541890, 7172565713132042, 0, 6231642955282018, 0, 7031639963244882, 6688721511700554, 6996404022221210, 6803002194343882, 7040324580014362, 7198868436695378, 0, 6741231173491726, 6881758933813914, 736702584805399490, 7251490342177506, 0, 6626866507540626, 21, 0, 0, 1, 0, 1, 0, 0, 21, 0, 8372941815007186, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add v.v) T1_4 T2_2 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix3663 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([0, 0, 0, 17, 2143721087083785018, 17, 2603088137507154282, 0, 2431951611936607750, 1684354392065052318, 1857271771513179654, 2972383143037300358, 2332872081876397002, 0, 17, 4679045975072182, 17, 1819461355248897638, 725087526527081146, 17, 508915369394429718, 1423145511777507682, 4723489596374494, 17, 2197764015401668318, 17, 17, 752109407474047530, 2197763887634934458, 0, 6239870447443646, 5320860042386726, 1234160382993571838, 556039595862703534, 1848518988941119446, 5523461648391462, 358039507573145006, 1576777242094022654, 1587626715283828582, 3999202724256702218, 0, 3054195894672330038, 2684628626164502182, 2605361633167502366, 4102989366455746558, 3425113144414334222, 2936354654481206258, 9, 0, 1657332941248829602, 635772803290340510, 2927347604987744158, 17, 851188994002295130, 17, 2549044898777524770, 1297441309681293354, 3179549193973074258, 0, 9, 2326287620484754886, 366229365961923694, 9, 2135839510631206662, 2056326600691371374, 9, 9, 2713113789869583422, 9, 4607479876504685542, 0, 4365194367348092926, 4609119174655892966, 0, 1704562310928739702, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add T4_1.v).add v.v) T1_4 T2_2 T3_10 T4_1 v

theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix3739 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix3739 = some suffix3745 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_9 ([0, 1738397709483125730, 1190067284354276202, 2535570569606125406, 1351088546216495346, 2675146174261790730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3745
  | decide +kernel

theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.l suffix3746 = some suffix3762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.l ([0, 121605786176707678, 6213594432740782, 5347713334553322, 6600528501673006, 2359893483211713774, 1694851313824419838, 2251807462263160310, 1416182394210308094, 617248232982883146, 6416316117392950, 419819925493172698, 6838383241006174, 3026426528424524958, 2298676899873099774, 2236312720972791806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3762
  | decide +kernel

theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.r suffix3762 = some suffix3769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.l T5_10.r ([0, 43271159859396222, 7330289981132062, 709926938343107910, 106726299475381630, 1957651908908584694, 1741984953682661302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3769
  | decide +kernel

theorem ok_root_10_1_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.l suffix3769 = some suffix3770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.l ([6425544216641094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3770
  | decide +kernel

theorem ok_root_10_1_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.r suffix3770 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.l T4_1.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_10_1_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.l suffix3771 = some suffix3772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.l ([3045702831039323678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3772
  | decide +kernel

theorem ok_root_10_1_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.r suffix3772 = some suffix3773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.l T5_10.r ([3119272707301212158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3773
  | decide +kernel

theorem ok_root_10_1_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.l suffix3773 = some suffix3774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3774
  | decide +kernel

theorem ok_root_10_1_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.r suffix3774 = some suffix3774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.l T3_10.r T4_1.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3774
  | decide +kernel

theorem ok_root_10_1_10_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.l suffix3775 = some suffix3776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.l ([851188445336410522] ++ tail) = some tail from by
      intro tail
      rfl) suffix3776
  | decide +kernel

theorem ok_root_10_1_10_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.r suffix3776 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.l.r ([5347386154417174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_10_1_10_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.l suffix3777 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.l ([139620194089859354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_10_1_10_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.r suffix3778 = some suffix3779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.l.r ([627002821171093502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3779
  | decide +kernel

theorem ok_root_10_1_10_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.l suffix3779 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.l ([2260814240105482794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_10_1_10_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.r suffix3780 = some suffix3781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.l.r ([1432151959311601446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3781
  | decide +kernel

theorem ok_root_10_1_10_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.l suffix3781 = some suffix3782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.l ([2152728038433556994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3782
  | decide +kernel

theorem ok_root_10_1_10_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.r suffix3782 = some suffix3783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.l.r ([887480553855307774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3783
  | decide +kernel

theorem ok_root_10_1_10_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.l suffix3783 = some suffix3784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.l ([1279030152515344426] ++ tail) = some tail from by
      intro tail
      rfl) suffix3784
  | decide +kernel

theorem ok_root_10_1_10_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.r suffix3784 = some suffix3785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.l.r ([139619892880603754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3785
  | decide +kernel

theorem ok_root_10_1_10_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.l suffix3785 = some suffix3786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.l ([860195696592181114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3786
  | decide +kernel

theorem ok_root_10_1_10_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.r suffix3786 = some suffix3819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.l.r ([0, 5576308549154522, 647, 647, 647, 4547389666711202, 647, 647, 647, 1551, 1551, 1551, 1551, 1551, 1551, 1551, 647, 647, 647, 647, 647, 647, 647, 647, 647, 5057648693007658, 5800582950065914, 1551, 647, 725087922654098666, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix3819
  | decide +kernel

theorem ok_root_10_1_10_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.l suffix3819 = some suffix3820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.l.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3820
  | decide +kernel

theorem ok_root_10_1_10_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.r suffix3820 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.l.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.l.r ([2485993838340882154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
