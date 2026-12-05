import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_08.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.l suffix7000 = some suffix7000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7000
  | decide +kernel

theorem ok_root_9_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.r suffix7000 = some suffix7011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.r ([0, 13, 2848653616178983278, 2316640209278592266, 13, 13, 1263254932365576890, 1597101443204085466, 817777016004201018, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7011
  | decide +kernel

theorem ok_root_9_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.l suffix7011 = some suffix7012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.l ([2867555206288932870] ++ tail) = some tail from by
      intro tail
      rfl) suffix7012
  | decide +kernel

theorem ok_root_9_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.r suffix7012 = some suffix7234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.r ([0, 2926656894059200518, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 3137260898724589574, 0, 459, 431, 459, 431, 459, 431, 1, 431, 459, 459, 459, 431, 459, 459, 1, 1, 459, 431, 459, 431, 459, 459, 459, 431, 459, 459, 459, 459, 459, 459, 459, 459, 1, 2593579308216496134, 1, 2111378145332805638, 1, 3817798574646050822, 1, 3083246105837830426, 3214680700406439942, 2759518731805650950, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 1742460836120530950, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 2678961388905394182, 2076157562399367890, 2120621532281991174, 1558244330610967046, 3134504555598831766, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 2381229121485713414, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 2813762038330695686, 2058142876647677966, 2408421389400977414, 747254487522837102] ++ tail) = some tail from by
      intro tail
      rfl) suffix7234
  | decide +kernel

theorem ok_root_9_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.l suffix7234 = some suffix7235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.l ([2381246534138093574] ++ tail) = some tail from by
      intro tail
      rfl) suffix7235
  | decide +kernel

theorem ok_root_9_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.r suffix7235 = some suffix7254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.r ([0, 1, 2326263135321993398, 13, 2407828151665115142, 1885288603965444238, 13, 2749451572494417926, 13, 1426457264343323794, 286924152175634706, 502789036548164010, 1229121298257236086, 8320859838605034, 169856950361147562, 1164448780626733162, 13, 854219376178677458, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7254
  | decide +kernel

theorem ok_root_9_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.l suffix7254 = some suffix7255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.l ([1399887819260782514] ++ tail) = some tail from by
      intro tail
      rfl) suffix7255
  | decide +kernel

theorem ok_root_9_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.r suffix7255 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.r ([0, 8310762094046034, 7884160955895062, 9, 7752554153061574, 8776319880866226, 8195941658053654, 8249292664728218, 7923786307611654, 296400769755523778, 0, 571, 571, 571, 571, 459, 571, 459, 571, 571, 571, 571, 571, 459, 459, 459, 459, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 9, 571, 9, 7638578287095110, 8943848888776962, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 17, 571, 17, 571, 17, 459, 17, 459, 459, 459, 459, 459, 459, 459, 459, 8311238508382802, 7858150394981462, 7804936131710270, 7708453655260398, 17, 9, 7769983528340902, 9, 17, 7976357084335334, 7787601476005046] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_9_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.l suffix7343 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_9_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.r suffix7343 = some suffix7344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.r ([7840905732426642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7344
  | decide +kernel

theorem ok_root_9_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.l suffix7344 = some suffix7345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.l ([1220473438237537190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7345
  | decide +kernel

theorem ok_root_9_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.r suffix7345 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.r ([0, 17, 8134549303454514, 17, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 8671427845691570, 8099691180952418, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.l suffix7367 = some suffix7367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7367
  | decide +kernel

theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.r suffix7367 = some suffix7371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.r ([0, 21, 7840618372139938, 7967947329039074] ++ tail) = some tail from by
      intro tail
      rfl) suffix7371
  | decide +kernel

theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.l suffix7371 = some suffix7372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.l ([2138302390907725306] ++ tail) = some tail from by
      intro tail
      rfl) suffix7372
  | decide +kernel

theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.r suffix7372 = some suffix7490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.r ([0, 0, 459, 459, 459, 459, 459, 0, 459, 571, 895, 571, 459, 459, 459, 459, 895, 895, 895, 459, 459, 459, 459, 895, 571, 571, 459, 895, 459, 571, 459, 895, 895, 9, 106480790554209742, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 584446707126643042, 7735472916810942, 9, 3236720038971467942, 763549093931879646, 3039810176590857398, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 9, 70584244285336862, 9, 7717520271969830, 9, 8504345044200218, 7985410740989238, 7779028540837110, 7647640767975134, 8715858770168498, 2652618965138102678, 7770511377321278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7490
  | decide +kernel

theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.l suffix7490 = some suffix7490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7490
  | decide +kernel

theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.r suffix7490 = some suffix7491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.r ([386192013175057202] ++ tail) = some tail from by
      intro tail
      rfl) suffix7491
  | decide +kernel

theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.l suffix7491 = some suffix7492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.l ([1769913185171571158] ++ tail) = some tail from by
      intro tail
      rfl) suffix7492
  | decide +kernel

theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.r suffix7492 = some suffix7587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.r ([0, 2134704291810182414, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 35825477569599442, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 17, 17, 17, 1418632187776288066, 2594071951740970026, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 710934653635086034, 2044633922038236418, 17, 2251798058919236798, 531423631200224418, 1814949555998868578, 17, 17, 7915136410864726, 17, 17, 2292330403195492326, 7941773638511734, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7587
  | decide +kernel

theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.l suffix7587 = some suffix7588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.l ([882168454196274586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7588
  | decide +kernel

theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.r suffix7588 = some suffix7601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.r ([0, 269274095616403826, 7761826936949730, 7612516366887966, 7906730958703370, 7673934843644802, 7656788847561766, 7841223878265642, 7586394526526394, 7735086772472942, 7796535167265786, 7735309909372062, 7814329074060310] ++ tail) = some tail from by
      intro tail
      rfl) suffix7601
  | decide +kernel

theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_5 T2_8 T3_9 T4_8 T5_4 suffix5568 = some suffix7601 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_8 T5_4 suffix5569 = some suffix7601
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7345)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7490)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7588)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

theorem ok_root_9_8_5_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix7603 = some suffix7636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 431, 367, 367, 367, 367, 367, 367, 367, 431, 367, 367, 367, 367, 367, 367, 367, 571, 367, 367, 367, 571, 367, 571, 367, 431, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix7636
  | decide +kernel

theorem ok_root_9_8_5_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix7636 = some suffix7669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix7669
  | decide +kernel

theorem ok_root_9_8_5_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix7669 = some suffix7702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 571, 571, 187474940225203494, 7119900931665734, 431, 431, 431, 431, 571, 571, 574221919002668390, 330755032500219902, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7702
  | decide +kernel

theorem ok_root_9_8_5_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix7702 = some suffix7735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r ([0, 367, 367, 1227, 933990380402745342, 431, 1319, 431, 431, 367, 367, 431, 1406279286637567998, 431, 431, 431, 431, 367, 367, 214056605641371646, 502137233991393278, 1319, 1319, 431, 1227, 367, 367, 681885858354188286, 915984829450428414, 431, 367, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7735
  | decide +kernel

theorem ok_root_9_8_5_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix7735 = some suffix7768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 1127, 1127, 431, 431, 1127, 1127, 431, 431, 571, 1127, 431, 431, 1127, 1127, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7768
  | decide +kernel

theorem ok_root_9_8_5_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix7768 = some suffix7801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r ([0, 367, 367, 431, 1319, 1127, 1786065684334124310, 431, 431, 367, 367, 431, 431, 431, 2091792021839682766, 431, 431, 367, 367, 1319, 1319, 1127, 1151331004477087382, 431, 1319, 367, 367, 431, 367, 1127, 1551650440511233542, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7801
  | decide +kernel

theorem ok_root_9_8_5_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix7801 = some suffix7834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7834
  | decide +kernel

theorem ok_root_9_8_5_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix7834 = some suffix7867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 1319, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7867
  | decide +kernel

theorem ok_root_9_8_5_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix7867 = some suffix7900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l ([0, 367, 367, 431, 367, 431, 367, 431, 431, 1127, 2963376765185203494, 2972384470123195130, 2711175546293189990, 1127, 1127, 431, 431, 571, 367, 571, 367, 571, 367, 431, 431, 571, 571, 571, 571, 571, 571, 571, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7900
  | decide +kernel

theorem ok_root_9_8_5_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix7900 = some suffix7933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 2558176124278415014, 2450502771804216910, 2675831904820796718, 2522946900315872598, 431, 2396714422589464038, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 1127, 367, 1838479406671077206, 1937712281152396998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7933
  | decide +kernel

theorem ok_root_9_8_5_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix7933 = some suffix7966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 571, 571, 1060039156192922942, 431, 431, 431, 431, 431, 571, 571, 1577504512864668838, 1505213822906199670, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7966
  | decide +kernel

theorem ok_root_9_8_5_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix7966 = some suffix7999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r ([0, 431, 1973297347634929542, 431, 1820069733245034494, 431, 431, 431, 431, 431, 2324200015460835094, 431, 2188846165204688894, 431, 431, 431, 431, 571, 367, 1104696689782751230, 1280310412596158462, 431, 431, 431, 431, 1667070508229017598, 1775227010726010878, 1486979522577981438, 1631147169887346686, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix7999
  | decide +kernel

theorem ok_root_9_8_5_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix7999 = some suffix8032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 1127, 1127, 431, 431, 459, 431, 431, 431, 459, 1127, 431, 431, 459, 1127, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8032
  | decide +kernel

theorem ok_root_9_8_5_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix8032 = some suffix8065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r ([0, 431, 2298316202511965470, 431, 431, 431, 2334573371733318814, 431, 431, 431, 2514154973546159342, 431, 431, 431, 5, 431, 431, 1127, 367, 431, 431, 1127, 1866498120439831974, 431, 431, 1127, 5, 431, 431, 1127, 5, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8065
  | decide +kernel

theorem ok_root_9_8_5_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix8065 = some suffix8098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8098
  | decide +kernel

theorem ok_root_9_8_5_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix8098 = some suffix8131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8131
  | decide +kernel

theorem ok_root_9_8_5_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix8131 = some suffix8164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l ([0, 367, 367, 571, 367, 571, 367, 571, 571, 571, 367, 571, 367, 571, 367, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix8164
  | decide +kernel

theorem ok_root_9_8_5_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix8164 = some suffix8165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r ([421371091978936318] ++ tail) = some tail from by
      intro tail
      rfl) suffix8165
  | decide +kernel

theorem ok_root_9_8_5_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix8165 = some suffix8198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l ([0, 571, 571, 571, 571, 571, 571, 7699811870780718, 7523864659463750, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix8198
  | decide +kernel

theorem ok_root_9_8_5_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix8198 = some suffix8199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r ([7137056317677526] ++ tail) = some tail from by
      intro tail
      rfl) suffix8199
  | decide +kernel

theorem ok_root_9_8_5_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix8199 = some suffix8232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l ([0, 571, 571, 571, 571, 1127, 1127, 1127, 1127, 571, 571, 571, 571, 1127, 1127, 1127, 1127, 571, 571, 571, 571, 1127, 1127, 1127, 1127, 571, 571, 571, 571, 1127, 1127, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix8232
  | decide +kernel

theorem ok_root_9_8_5_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix8232 = some suffix8233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r ([151656028260409342] ++ tail) = some tail from by
      intro tail
      rfl) suffix8233
  | decide +kernel

theorem ok_root_9_8_5_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix8233 = some suffix8266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l ([0, 1127, 1127, 7914972829273230, 7725848645684678, 1127, 1127, 8178460755626978, 431, 431, 431, 431, 431, 431, 431, 431, 431, 571, 571, 7822614007573742, 21, 1127, 7932042005835174, 21, 21, 571, 571, 7664524746354046, 571, 1127, 1127, 7848968035831038, 7690638704922110] ++ tail) = some tail from by
      intro tail
      rfl) suffix8266
  | decide +kernel

theorem ok_root_9_8_5_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix8266 = some suffix8267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r ([7462095583821534] ++ tail) = some tail from by
      intro tail
      rfl) suffix8267
  | decide +kernel

theorem ok_root_9_8_5_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix8267 = some suffix8300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l ([0, 571, 367, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix8300
  | decide +kernel

theorem ok_root_9_8_5_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix8300 = some suffix8301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r ([1051215706588192726] ++ tail) = some tail from by
      intro tail
      rfl) suffix8301
  | decide +kernel

theorem ok_root_9_8_5_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix8301 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l ([0, 571, 571, 571, 571, 571, 571, 571, 431, 571, 571, 571, 571, 571, 571, 474887864125837030, 431, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_9_8_5_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix8334 = some suffix8335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r ([600952886792839166] ++ tail) = some tail from by
      intro tail
      rfl) suffix8335
  | decide +kernel

theorem ok_root_9_8_5_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix8335 = some suffix8368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l ([0, 459, 571, 571, 571, 459, 1127, 459, 431, 459, 571, 459, 571, 459, 1127, 459, 431, 571, 571, 571, 571, 459, 1127, 459, 571, 459, 571, 459, 571, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix8368
  | decide +kernel

theorem ok_root_9_8_5_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix8368 = some suffix8369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r ([988622292340711134] ++ tail) = some tail from by
      intro tail
      rfl) suffix8369
  | decide +kernel

theorem ok_root_9_8_5_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix8369 = some suffix8402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 571, 571, 571, 571, 1127, 1127, 1127, 431, 459, 571, 7207784778837742, 571, 459, 1127, 459, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8402
  | decide +kernel

theorem ok_root_9_8_5_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix8402 = some suffix8435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 571, 571, 571, 349234573194502142, 1127, 439446917169422334, 431, 431, 571, 571, 431, 628141241116704766, 431, 718336040133427198, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8435
  | decide +kernel

theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.l suffix7602 = some suffix8435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.l suffix7603 = some suffix8435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7636)
            · exact ok_root_9_8_5_b0_b0
            · exact ok_root_9_8_5_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
            · exact ok_root_9_8_5_b0_b2
            · exact ok_root_9_8_5_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
            · exact ok_root_9_8_5_b0_b4
            · exact ok_root_9_8_5_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
            · exact ok_root_9_8_5_b0_b6
            · exact ok_root_9_8_5_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_9_8_5_b0_b8
            · exact ok_root_9_8_5_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7966)
            · exact ok_root_9_8_5_b0_b10
            · exact ok_root_9_8_5_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8032)
            · exact ok_root_9_8_5_b0_b12
            · exact ok_root_9_8_5_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
            · exact ok_root_9_8_5_b0_b14
            · exact ok_root_9_8_5_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_9_8_5_b0_b16
            · exact ok_root_9_8_5_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_9_8_5_b0_b18
            · exact ok_root_9_8_5_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_9_8_5_b0_b20
            · exact ok_root_9_8_5_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_9_8_5_b0_b22
            · exact ok_root_9_8_5_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
            · exact ok_root_9_8_5_b0_b24
            · exact ok_root_9_8_5_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_9_8_5_b0_b26
            · exact ok_root_9_8_5_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_9_8_5_b0_b28
            · exact ok_root_9_8_5_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_9_8_5_b0_b30
            · exact ok_root_9_8_5_b0_b31

theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.r suffix8435 = some suffix8531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.r ([0, 1587073182844591750, 1767208294570532374, 0, 1271733565473718270, 1433915756961079142, 1123114962135572478, 1235713616045449214, 1319, 1416103411069230854, 1227, 1199913242776838062, 1703665863678238558, 1793869613054828246, 1523425404784803838, 1667681064279088998, 1667874299354029814, 1758034124058140294, 1460629822039400366, 1613857543602315014, 871300157776666622, 997374481947287550, 709214710260097022, 853285819354783742, 781439031161618430, 925501391315697662, 601330401944231934, 763398330213703678, 367, 1361796770534793134, 1087077471977046014, 1208665745823752190, 1141296233361465342, 1325952485445082974, 979193193692397566, 1123273107436494846, 1451903793103904462, 1551422214358703558, 1722453507136560542, 0, 1319, 1416305446515383974, 1227, 1182118446154915646, 1319, 9, 431, 1227, 431, 1740195424213409334, 431, 1587038024200363694, 431, 1749378304969809374, 431, 1569216890797039190, 1319, 898664253991428030, 1227, 682526819257303038, 1319, 907864666837884766, 1227, 601681645065519102, 1114485475734724518, 1308113794190286614, 431, 1078430402030346174, 431, 1308289484273491654, 431, 1060600472533999462, 1407184164314160686, 2091001601144659390, 2163147035887279486, 1802595685183266478, 1982888907666103814, 2010288385435901222, 2082354741173558558, 1694939997951499742, 1875118987088502158, 817441517378478046, 1200133033525518062, 412196998817914878, 718292145752006654, 790727430934372150, 205347826543296510, 682509373259390830, 1487985452437741238, 1722154912118218262, 988059913248874494, 1406868002812468966, 1407228273452129838, 1659341840140213694, 898330702276206422, 1326066903457734254] ++ tail) = some tail from by
      intro tail
      rfl) suffix8531
  | decide +kernel

theorem ok_root_9_8_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix8532 = some suffix8565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l ([0, 1227, 1227, 1227, 1227, 431, 431, 1227, 431, 431, 431, 1722322889755986290, 1424769084497021890, 431, 431, 431, 431, 583703626244680666, 25178468390325902, 880879543100746482, 475494253094038742, 1227, 431, 1227, 1227, 880501680467684366, 420906241022250734, 1123713515092921130, 754251554888183110, 431, 431, 925757398678514442, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix8565
  | decide +kernel

theorem ok_root_9_8_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix8565 = some suffix8598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r ([0, 1227, 1227, 1227, 1227, 431, 1227, 1227, 1227, 431, 1271149582000750590, 1227, 1226126985559846790, 431, 431, 431, 431, 6961700189933566, 322046256947048446, 1227, 21, 1227, 1227, 1227, 1227, 510784548411666430, 762889053334847486, 483815898526527350, 636806104605749246, 431, 431, 431, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix8598
  | decide +kernel

theorem ok_root_9_8_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix8598 = some suffix8599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l ([691588059349494402] ++ tail) = some tail from by
      intro tail
      rfl) suffix8599
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
