import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell08_07.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.l suffix874 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.l ([0, 13, 13, 13, 1938966763875508374, 13, 13, 2177169360430994042, 13, 1, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.r suffix885 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_5.r ([1595923534004394298] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.l ([3297646339128180742] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_8_0_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_5.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_8_0_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.l suffix888 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.l ([0, 2065335797342146566, 13, 1291705397459021830, 2200047772763796134, 13, 1, 51936499732803590, 259585895239125066, 1, 1902133123087688842, 1232336608487567366, 970468543223748898, 1, 2739041793646794122, 570847770456547334, 7889545045017126, 1, 1920524837202523210, 0, 1, 13, 743, 743, 1, 743, 743, 13, 13, 743, 743, 1, 743, 743, 743, 1, 13, 743, 743, 1, 743, 743, 743, 1, 13, 743, 743, 743, 743, 0, 743, 13, 13, 13, 743, 13, 743, 13, 13, 743, 743, 743, 13, 3698554124898918406, 1609526692145558226, 0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 279, 743, 0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 1465701015283515398, 677576239096873266] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_8_0_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.r suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_5.r ([313030959136676106] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_8_0_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.l suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.l ([2145019242370506758] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_8_0_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_5.r ([1928569783075665202] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_8_0_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.l suffix997 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.l ([0, 3045198604821489082, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_8_0_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.r suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_5.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_0_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.l suffix1003 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_0_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.r suffix1003 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_0_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.l suffix1003 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.l ([0, 2271823685666419914, 13, 1786102990893651146, 826678610603604138, 2965131746594467846, 2082022020801586658, 1902923867961685546, 0, 743, 13, 743, 743, 743, 743, 13, 743, 743, 13, 13, 743, 743, 13, 13, 743, 743, 743, 743, 743, 743, 13, 13, 743, 743, 743, 743, 0, 743, 13, 743, 743, 743, 743, 743, 743, 743, 743, 3868943920699089158, 13, 0, 743, 743, 743, 743, 743, 743, 279, 743, 743, 743, 743, 743, 279, 743, 279, 743, 743, 743, 279, 743, 279, 743, 279, 743, 279, 743, 279, 743, 279, 743, 279, 279, 0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 0, 13, 1, 743, 279, 2839004336493450062, 743, 743, 1, 279, 743, 279, 1, 279, 743, 4300946188056576446, 279, 279, 279, 4166506272636989446, 0, 743, 743, 13, 743, 743, 974281650817163450, 743, 743, 13, 743, 743, 3616487254884869386, 13, 2541266019439253042, 13, 3607541627858289674, 13, 0, 743, 743, 13, 743, 743, 743, 279, 743, 1975069178116707962, 13, 743, 743, 279, 743, 279, 743, 279, 279, 743, 743, 2784714919079605522, 743, 279, 743, 279, 743, 0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 0, 279, 743, 279, 279, 279, 279, 3581073976849052390, 13, 279, 279, 3760822344134144798, 0, 743, 743, 743, 13, 13, 743, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_8_0_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.r suffix1212 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_5.r ([0, 13, 13, 6583821588643470, 1378963501565099222, 474667962676456966, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_8_0_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.l suffix1219 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.l ([0, 1, 3661434956704965534, 4103033846326554630, 3422744175708153266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_8_0_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.r suffix1224 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_5.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_8_0_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.l suffix1226 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.l ([0, 3805972478002468234, 3887771444976816550, 1718703798954078822, 3733492705352144738, 13, 0, 1, 13, 1, 1939120695465218510, 1, 13, 13, 13, 4093780828702966646, 13, 1, 13, 1, 3386802902675757722, 687, 687, 1, 1, 3913636071779436290, 13, 687, 687, 1, 3670441632190707938, 1997403607716783170, 4246902650962867118, 3242828632577546642, 3343362088075532050, 5, 3481835509611764074, 3384758064639967238, 2658375757868309306, 4211031501497701994, 3099266864048511578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_8_0_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.r suffix1267 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_5.r ([2199492805980592730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_8_0_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.l suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.l ([3860095053712265558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_8_0_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.r suffix1269 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_5.r ([2739269615799507266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_8_0_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([1669541456216502278] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_8_0_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1272 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([674550383477268690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_0_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1273 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_8_0_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1274 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([1632818588753117190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_8_0_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1275 = some suffix1276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([936039013231947782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1276
  | decide +kernel

theorem ok_root_8_0_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1276 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([103036480176099766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_8_0_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1277 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_8_0_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1278 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([1115290830812303658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_8_0_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1279 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([0, 743, 1439524602367795426, 1, 1, 743, 743, 743, 743, 687, 687, 1, 2033190512425783670, 687, 687, 743, 743, 687, 687, 1, 2150820317223477254, 687, 687, 1, 1709739884980211718, 687, 687, 1, 2312580815517458526, 687, 687, 743, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_8_0_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1312 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([0, 1182779841104982790, 13, 13, 743, 1051303414601883318, 1016027908253167934, 743, 13, 13, 13, 743, 743, 743, 743, 687, 1938133991638965526, 2829209061503802138, 687, 1614252775699389822, 1074913353614626826, 2163296131956612190, 687, 687, 2900880043834088330, 13, 687, 687, 743, 2190062969247767734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_0_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1342 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([4382704934443114502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_8_0_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1343 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([1902458580608303534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_8_0_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1344 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 279, 743, 279, 743, 687, 687, 743, 743, 743, 743, 743, 743, 687, 687, 743, 743, 687, 687, 279, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_8_0_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix1377 = some suffix1404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 687, 743, 743, 1866471595141242022, 743, 743, 687, 687, 743, 743, 687, 743, 743, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1404
  | decide +kernel

theorem ok_root_8_0_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix1404 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([0, 1, 743, 743, 743, 1, 279, 743, 1, 1, 1, 1, 1, 743, 743, 1, 279, 743, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_8_0_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix1424 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([0, 979836113442316294, 619846759578361934, 743, 743, 1, 743, 743, 1, 1308765565465092254, 743, 743, 743, 3986044476081616754, 3027288074372520562, 743, 743, 1470397949456842966, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_8_0_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1443 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.l ([3047055893784352178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_8_0_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1444 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.l T5_5.l.r ([2244923506036841130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_0_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_0_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1445 = some suffix1445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.l T4_0.l.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1445
  | decide +kernel

theorem ok_root_8_0_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1445 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.l ([2579538176650618138] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_8_0_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1446 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.l T5_5.l.r ([1768236107201256154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_8_0_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1447 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_0_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1448 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.l T3_8.r.r T4_0.l.r T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_8_0_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1448 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.l ([0, 687, 687, 1, 3572302244726446322, 687, 687, 1, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_8_0_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1479 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.l T5_5.l.r ([0, 687, 2883493703089920778, 687, 2703736325390998274, 687, 687, 687, 5, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_8_0_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1501 = some suffix1502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.l ([4130836636903085090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1502
  | decide +kernel

theorem ok_root_8_0_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1502 = some suffix1503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.l T4_0.l.r T5_5.l.r ([2380147485323669834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1503
  | decide +kernel

theorem ok_root_8_0_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1503 = some suffix1536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.l ([0, 687, 687, 1, 743, 687, 687, 743, 743, 687, 687, 687, 687, 687, 687, 743, 687, 687, 687, 1, 687, 687, 687, 3110509607220979010, 9, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1536
  | decide +kernel

theorem ok_root_8_0_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r suffix1536 = some suffix1559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.l T5_5.l.r ([0, 687, 2470041176497986322, 687, 743, 687, 687, 687, 687, 687, 687, 687, 743, 687, 687, 687, 687, 687, 687, 687, 687, 687, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1559
  | decide +kernel

theorem ok_root_8_0_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l suffix1559 = some suffix1578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.l ([0, 1, 1, 1, 9, 1, 743, 1, 1, 743, 743, 1, 9, 1, 3590944705036629882, 1, 3334837115141502714, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1578
  | decide +kernel

theorem ok_root_8_0_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r suffix1578 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.r T2_7.l.r T3_8.r.r T4_0.l.r T5_5.l.r ([0, 9, 743, 2604525441150622586, 3698288642276497514, 743, 743, 9, 9, 3108945659412093482, 2703692387783285594, 743, 743, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_8_0_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.l suffix1270 = some suffix1592 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.l suffix1271 = some suffix1592
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1443)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1272)
            · exact ok_root_8_0_5_b20_b0
            · exact ok_root_8_0_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1274)
            · exact ok_root_8_0_5_b20_b2
            · exact ok_root_8_0_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
            · exact ok_root_8_0_5_b20_b4
            · exact ok_root_8_0_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1278)
            · exact ok_root_8_0_5_b20_b6
            · exact ok_root_8_0_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_8_0_5_b20_b8
            · exact ok_root_8_0_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
            · exact ok_root_8_0_5_b20_b10
            · exact ok_root_8_0_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
            · exact ok_root_8_0_5_b20_b12
            · exact ok_root_8_0_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_0_5_b20_b14
            · exact ok_root_8_0_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1444)
            · exact ok_root_8_0_5_b20_b16
            · exact ok_root_8_0_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1445)
            · exact ok_root_8_0_5_b20_b18
            · exact ok_root_8_0_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1446)
            · exact ok_root_8_0_5_b20_b20
            · exact ok_root_8_0_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
            · exact ok_root_8_0_5_b20_b22
            · exact ok_root_8_0_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1479)
            · exact ok_root_8_0_5_b20_b24
            · exact ok_root_8_0_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
            · exact ok_root_8_0_5_b20_b26
            · exact ok_root_8_0_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_8_0_5_b20_b28
            · exact ok_root_8_0_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1578)
            · exact ok_root_8_0_5_b20_b30
            · exact ok_root_8_0_5_b20_b31

theorem ok_root_8_0_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.r suffix1592 = some suffix1601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_5.r ([0, 1613971987703536838, 2307024936041978746, 826422371878444454, 1866129226051099562, 2055385800039734326, 2487370776093662058, 1596449354732805294, 2217523882397539202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1601
  | decide +kernel

theorem ok_root_8_0_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.l suffix1601 = some suffix1607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.l ([0, 3850585652513117770, 1, 3635212512049665242, 1, 3450964548264326954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1607
  | decide +kernel

theorem ok_root_8_0_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.r suffix1607 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_5.r ([1852720729666491182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_8_0_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.l suffix1608 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.l ([0, 3508312500251506874, 13, 0, 13, 13, 3706550451096077650, 13, 13, 13, 13, 13, 13, 13, 13, 3706470643195479994, 13, 687, 687, 4066758373060109770, 3517319399093344562, 13, 13, 687, 687, 3832571355343726266, 13, 2729409856346790950, 3832571441712457234, 13, 3368701074391574738, 13, 3580369810696382362, 13, 3580369631224846954, 5, 0, 687, 687, 687, 687, 4129808386253281002, 687, 3616398401900271906, 13, 687, 687, 3877607025786562474, 3490297604003617322, 687, 687, 687, 687, 687, 687, 3697462916522883570, 687, 687, 687, 3931649942640744602, 687, 2802038213324053450, 3877607009205827578, 3224901713978727170, 3440758008085682882, 3472283274154842722, 2963684285254474854, 3607391082663164162, 3296642794516544370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_8_0_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.r suffix1677 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_5.r ([2522999947624717194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_8_0_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.l suffix1678 = some suffix1679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.l ([3490297776167483170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1679
  | decide +kernel

theorem ok_root_8_0_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.r suffix1679 = some suffix1680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_5.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_5.r ([3008614806094617330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1680
  | decide +kernel

theorem ok_root_8_0_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l suffix1681 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.l ([0, 687, 687, 4363996505739797006, 3481291159573620642, 687, 687, 743, 743, 743, 743, 3994701499210523654, 13, 743, 687, 743, 743, 687, 687, 4445060647320535982, 687, 687, 687, 687, 687, 687, 687, 4039736972445312338, 3440758376908192050, 687, 687, 743, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_8_0_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r suffix1714 = some suffix1745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_5.l.r ([0, 743, 13, 13, 13, 687, 743, 743, 743, 743, 13, 743, 743, 743, 743, 687, 687, 2981514283579350030, 13, 687, 687, 687, 743, 687, 687, 13, 13, 687, 687, 687, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1745
  | decide +kernel

theorem ok_root_8_0_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l suffix1745 = some suffix1768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.l ([0, 1, 13, 1, 743, 1, 4165837873312334758, 13, 4571161916775325894, 3778528520156653034, 4003708175476753666, 1, 3868599929711605586, 1, 4147822939373262354, 1, 1, 4183851920279831722, 3688456107473422314, 4607190190755357238, 743, 1, 4039736663836345826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1768
  | decide +kernel

theorem ok_root_8_0_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r suffix1768 = some suffix1789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_5.l.r ([0, 13, 13, 13, 13, 13, 743, 13, 13, 13, 13, 743, 2738794446253464590, 3742499063225391226, 13, 13, 13, 743, 13, 3589376847295297754, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1789
  | decide +kernel

theorem ok_root_8_0_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l suffix1789 = some suffix1822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.l ([0, 279, 687, 279, 743, 279, 743, 279, 279, 279, 743, 279, 743, 279, 279, 279, 279, 687, 687, 279, 687, 279, 687, 279, 279, 279, 687, 279, 687, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1822
  | decide +kernel

theorem ok_root_8_0_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r suffix1822 = some suffix1855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_5.l.r ([0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 687, 687, 687, 743, 687, 687, 743, 743, 687, 687, 687, 743, 687, 687, 743, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1855
  | decide +kernel

theorem ok_root_8_0_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l suffix1855 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.l ([0, 279, 743, 1, 1, 279, 279, 279, 743, 279, 743, 279, 4327967322827621102, 279, 279, 279, 279, 279, 743, 1, 1, 279, 279, 279, 279, 279, 743, 279, 4391017258870662170, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

theorem ok_root_8_0_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r suffix1888 = some suffix1921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_5.l.r ([0, 743, 743, 3832571287378532042, 13, 743, 743, 743, 743, 743, 743, 3616398745229600626, 13, 743, 743, 743, 743, 743, 743, 3958671592422381530, 3089987028943641306, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix1921
  | decide +kernel

theorem ok_root_8_0_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l suffix1921 = some suffix1952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.l ([0, 1471, 13, 13, 13, 743, 743, 743, 743, 1471, 13, 1471, 13, 1471, 13, 687, 687, 1471, 3314657690119252370, 687, 687, 1471, 743, 1471, 13, 1471, 13, 1471, 743, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix1952
  | decide +kernel

theorem ok_root_8_0_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r suffix1952 = some suffix1973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_5.l.r ([0, 743, 743, 743, 743, 743, 13, 687, 13, 13, 13, 687, 687, 743, 743, 13, 13, 743, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1973
  | decide +kernel

theorem ok_root_8_0_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l suffix1973 = some suffix1974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.l ([3742499577419097530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1974
  | decide +kernel

theorem ok_root_8_0_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r suffix1974 = some suffix1975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_5.l.r ([3116499272666470962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1975
  | decide +kernel

theorem ok_root_8_0_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l suffix1975 = some suffix2008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.l ([0, 279, 743, 279, 743, 279, 279, 279, 279, 743, 743, 279, 743, 279, 743, 279, 279, 279, 687, 279, 743, 279, 279, 279, 279, 743, 743, 279, 743, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix2008
  | decide +kernel

theorem ok_root_8_0_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r suffix2008 = some suffix2041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_5.l.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_5.l.r ([0, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743, 687, 687, 743, 743, 687, 687, 743, 743, 743, 743, 743, 743, 743, 743, 743, 743] ++ tail) = some tail from by
      intro tail
      rfl) suffix2041
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
