import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_0_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.l suffix790 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.l ([0, 1, 13, 1, 1, 1, 1, 13, 2312158936945410046, 2852366265210076970, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_2_0_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.r suffix801 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.l T5_7.r ([2668330008784867174] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_2_0_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.l suffix802 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.l ([1758771075360329726] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_2_0_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.r suffix803 = some suffix803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix803
  | decide +kernel

theorem ok_root_2_0_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.l suffix803 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.l ([0, 1, 1, 7760722921025334, 8195116814749526, 26420075844653054, 1, 8054911470677566, 8195356566081174, 7958077477441230, 8045746127859542, 1978418708412465150, 1141585918292070398, 1, 1, 268442216377602046, 889604601658715862, 1, 1, 0, 1, 1, 619, 1279, 1, 1, 1279, 1279, 1279, 619, 1279, 1279, 1279, 619, 1279, 1, 1, 619, 619, 619, 1279, 619, 619, 619, 1279, 619, 619, 619, 619, 2464915980568317950, 1, 2117923718011064318, 0, 619, 7857497342201374, 1, 1, 619, 619, 1279, 1279, 1279, 371, 1279, 371, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 371, 619, 371, 371, 1906487940024893026, 79668577851920382, 1626895340784869374] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_0_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.r suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.l T5_7.r ([2491656317668687634] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_0_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.l suffix889 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.l ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_2_0_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.r suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_2.r T4_0.r T5_7.r ([1950907991795777534] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_2_0_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.l suffix893 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_0_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.r suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_0_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.l suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_0_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.r suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_0_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.l suffix895 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.l ([0, 13, 8370987135978862, 8739791490276670, 8265391363313182, 13, 8774821922630830, 0, 1279, 619, 1279, 1279, 1279, 1279, 1279, 1279, 619, 1279, 1279, 1279, 619, 619, 619, 619, 1279, 1279, 1279, 619, 619, 619, 1279, 1363908996371090274, 368482396570759166, 13, 0, 619, 1279, 371, 1279, 371, 371, 371, 371, 1279, 1279, 371, 1279, 371, 371, 371, 371, 619, 619, 371, 619, 371, 371, 371, 371, 619, 619, 371, 619, 371, 371, 371, 371, 8968231745740086, 8133595971448598, 8475823059840854, 1143434925339437826, 13, 13, 18010479144873094, 1292185653843400802, 8730695864217110, 999337329122937570] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_2_0_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.r suffix972 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.l T5_7.r ([0, 13, 1571197929438312530, 927130200430722166, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_2_0_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.l suffix978 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.l ([0, 17000066679631870, 206229827380768766, 8546064086429510, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_2_0_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.r suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_2.r T4_0.r T5_7.r ([2023769905218731222] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_0_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.l suffix984 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.l ([0, 1, 2234856951325147134, 2855720329447256062, 1, 2794001101303586478, 3707756093959577230, 0, 1, 1, 619, 1263, 1, 1, 1, 1263, 619, 1263, 1, 1, 1263, 1263, 619, 1263, 1, 1, 1263, 1263, 619, 1263, 1, 1, 3855850966924509182, 1, 2541386517600141310, 3296642540224765398, 3562354711939173362, 3590131847234854030, 3706531104228908486, 4201865224125250202, 3018060911928679990, 3670440631521656278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_2_0_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.r suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.l T5_7.r ([4607292616736878346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_0_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.l suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.l ([2703107265955307518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_0_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.r suffix1028 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_0_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1029 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l ([1721609801610842110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_2_0_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r ([2387408188205862910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_2_0_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_2_0_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1032 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_2_0_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l ([1159012064591908830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_2_0_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1034 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r ([1919733218906058214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_2_0_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1035 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_0_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1036 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r ([1667289756257579006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_0_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1037 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 1, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_2_0_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1070 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r ([0, 3207478335129800702, 1, 619, 1910884426635324494, 1279, 1279, 1279, 1279, 1279, 619, 1279, 619, 1279, 1263, 3697463116860926434, 1, 619, 3413736931981699506, 619, 2972384091658980518, 619, 1263, 1279, 1279, 619, 1263, 619, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_2_0_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1099 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l ([0, 619, 1, 1, 1279, 619, 619, 1, 1, 619, 619, 619, 1, 619, 619, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_2_0_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r ([2783823517834465278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_2_0_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1117 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_0_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1150 = some suffix1177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 619, 619, 619, 619, 1279, 619, 1279, 619, 619, 619, 1279, 619, 2837891957142800738, 619, 2621244512489917518, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1177
  | decide +kernel

theorem ok_root_2_0_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1177 = some suffix1202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 1, 1279, 371, 371, 371, 1279, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1202
  | decide +kernel

theorem ok_root_2_0_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1202 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r ([0, 1279, 1, 619, 1279, 1279, 619, 1279, 1279, 619, 619, 619, 1279, 1279, 1279, 619, 619, 619, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_2_0_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1221 = some suffix1222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.l ([2981390990697549294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1222
  | decide +kernel

theorem ok_root_2_0_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1222 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.l T5_7.l.r ([3350685902410845114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_2_0_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_2_0_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1224 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.l T4_0.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_2_0_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.l ([2522024428840095446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_0_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1225 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.l T5_7.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_2_0_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1226 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_0_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1227 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.l T3_2.r.r T4_0.l.r T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_0_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1227 = some suffix1260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 17, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1260
  | decide +kernel

theorem ok_root_2_0_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1260 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.l T5_7.l.r ([0, 1263, 17, 619, 1263, 619, 619, 1263, 1263, 1263, 619, 619, 619, 1263, 1263, 619, 619, 1263, 1263, 1263, 619, 1263, 619, 1263] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_2_0_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1284 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.l ([2855342622296334334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_2_0_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1285 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.l T4_0.l.r T5_7.l.r ([3377707093091843310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_2_0_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1286 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_2_0_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1319 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_2_0_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1342 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.l ([2306027114564886526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_2_0_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1343 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.l.r T3_2.r.r T4_0.l.r T5_7.l.r ([3035434005871332526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_2_0_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.l suffix1028 = some suffix1344 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.l suffix1029 = some suffix1344
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1030)
            · exact ok_root_2_0_7_b20_b0
            · exact ok_root_2_0_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_2_0_7_b20_b2
            · exact ok_root_2_0_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
            · exact ok_root_2_0_7_b20_b4
            · exact ok_root_2_0_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1036)
            · exact ok_root_2_0_7_b20_b6
            · exact ok_root_2_0_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_2_0_7_b20_b8
            · exact ok_root_2_0_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
            · exact ok_root_2_0_7_b20_b10
            · exact ok_root_2_0_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1150)
            · exact ok_root_2_0_7_b20_b12
            · exact ok_root_2_0_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_2_0_7_b20_b14
            · exact ok_root_2_0_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_2_0_7_b20_b16
            · exact ok_root_2_0_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_2_0_7_b20_b18
            · exact ok_root_2_0_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_0_7_b20_b20
            · exact ok_root_2_0_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1227)
            · exact ok_root_2_0_7_b20_b22
            · exact ok_root_2_0_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1260)
            · exact ok_root_2_0_7_b20_b24
            · exact ok_root_2_0_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
            · exact ok_root_2_0_7_b20_b26
            · exact ok_root_2_0_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1319)
            · exact ok_root_2_0_7_b20_b28
            · exact ok_root_2_0_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_2_0_7_b20_b30
            · exact ok_root_2_0_7_b20_b31

theorem ok_root_2_0_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.r suffix1344 = some suffix1353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.l T5_7.r ([0, 4400023098815843154, 3035819586736467966, 3306280793017416862, 2441327829882695574, 4273923169395517314, 17, 4039736537585035074, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1353
  | decide +kernel

theorem ok_root_2_0_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.l suffix1353 = some suffix1362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.l ([0, 1, 1, 1, 2000021784848220158, 1, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1362
  | decide +kernel

theorem ok_root_2_0_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.r suffix1362 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_2.r.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_2.r T4_0.r T5_7.r ([2949863311311331154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_2_0_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.l suffix1363 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.l ([0, 13, 0, 13, 619, 1263, 1, 1279, 13, 1279, 13, 1263, 1263, 619, 1263, 2037783795809132062, 2533012320100031758, 13, 13, 2326760453423848486, 1263, 2137363579412684054, 13, 3428892988844002430, 2146159654885924670, 13, 2624217604018162034, 13, 3743926199907261202, 3860575888093485938, 4608005965370775402, 3108752282158636222, 4094437544664505242, 3816616241117190338, 4519036779102536866, 3289546195134847850, 4095513979752323178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_2_0_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.r suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.l T5_7.r ([4005032684020542122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_2_0_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.l suffix1401 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.l ([3073170552446623742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_2_0_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.r suffix1402 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_2.l.v).add T4_0.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_2.l T4_0.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_2_0_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l suffix1403 = some suffix1436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1279, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1436
  | decide +kernel

theorem ok_root_2_0_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r suffix1436 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.l T5_7.l.r ([0, 1279, 1279, 1279, 1279, 619, 1279, 619, 1279, 1279, 1279, 619, 1279, 619, 1279, 619, 1263, 1263, 1279, 619, 619, 619, 1279, 1263, 1263, 1279, 1279, 619, 1263, 619, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_2_0_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l suffix1467 = some suffix1492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.l ([0, 1279, 1279, 619, 619, 1279, 1279, 1279, 1279, 619, 619, 1279, 1279, 619, 1279, 619, 619, 619, 1279, 1279, 1279, 619, 619, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1492
  | decide +kernel

theorem ok_root_2_0_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r suffix1492 = some suffix1509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.l T4_0.l.r T5_7.l.r ([0, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 619, 1279, 1279, 1279, 619, 1279, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1509
  | decide +kernel

theorem ok_root_2_0_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l suffix1509 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 371, 619, 371, 371, 619, 619, 619, 619, 371, 371, 371, 371, 619, 619, 619, 619, 619, 619, 371, 619, 619, 619, 619, 619, 619, 619, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_2_0_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r suffix1542 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 619, 619, 1279, 619, 619, 619, 619, 619, 1279, 619, 1279, 619, 619, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_2_0_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l suffix1575 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.l ([0, 619, 619, 619, 1279, 371, 371, 371, 371, 371, 619, 1279, 1279, 371, 371, 371, 371, 619, 619, 619, 619, 371, 371, 371, 371, 619, 619, 619, 619, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_2_0_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r suffix1608 = some suffix1641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_2.r.r T4_0.l.r T5_7.l.r ([0, 619, 1279, 1279, 1279, 371, 1279, 371, 1279, 619, 1279, 1279, 1279, 371, 1279, 371, 1279, 619, 619, 619, 1279, 619, 619, 619, 1279, 619, 619, 619, 1279, 371, 619, 371, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1641
  | decide +kernel

theorem ok_root_2_0_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l suffix1641 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.l ([0, 1279, 1279, 1279, 619, 619, 619, 619, 13, 1279, 1279, 1279, 1279, 619, 1279, 1279, 1279, 619, 619, 619, 619, 13, 13, 13, 1279, 619, 1279, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_2_0_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r suffix1670 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.l T5_7.l.r ([0, 1279, 1279, 1279, 1279, 619, 1279, 619, 1279, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_2_0_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l suffix1681 = some suffix1682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.l ([1678721167156518286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1682
  | decide +kernel

theorem ok_root_2_0_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r suffix1682 = some suffix1687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.l T4_0.l.r T5_7.l.r ([0, 1279, 1279, 1279, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1687
  | decide +kernel

theorem ok_root_2_0_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l suffix1687 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.l ([0, 619, 619, 619, 619, 371, 619, 371, 371, 619, 1279, 1279, 1279, 619, 619, 371, 371, 619, 619, 619, 619, 619, 619, 371, 371, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_2_0_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r suffix1720 = some suffix1751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.l T5_7.l.r ([0, 619, 1279, 619, 1279, 619, 1279, 371, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 619, 619, 619, 619, 619, 619, 619, 619, 619, 1279, 619, 1279, 619, 1279, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix1751
  | decide +kernel

theorem ok_root_2_0_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l suffix1751 = some suffix1784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.l ([0, 619, 619, 1279, 1279, 371, 371, 371, 371, 1279, 1279, 1279, 1279, 371, 371, 371, 371, 619, 619, 619, 619, 371, 371, 371, 371, 619, 619, 1279, 1279, 371, 371, 371, 371] ++ tail) = some tail from by
      intro tail
      rfl) suffix1784
  | decide +kernel

theorem ok_root_2_0_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r suffix1784 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_2.r.r T4_0.l.r T5_7.l.r ([0, 1279, 1279, 1279, 371, 1279, 371, 371, 1279, 371, 1279, 371, 1279, 619, 1279, 1279, 1279, 371, 619, 371, 1279, 1279, 1279, 1279, 1279, 371, 1279, 371, 1279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
