import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_8_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l suffix2226 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.l ([3399659172395597502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_7_8_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r suffix2227 = some suffix2228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.l.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.l.r T5_1.l.r ([3629870844706037726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2228
  | decide +kernel

theorem ok_root_7_8_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.l suffix1953 = some suffix2228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.l suffix1954 = some suffix2228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_7_8_1_b4_b0
            · exact ok_root_7_8_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_7_8_1_b4_b2
            · exact ok_root_7_8_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
            · exact ok_root_7_8_1_b4_b4
            · exact ok_root_7_8_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_7_8_1_b4_b6
            · exact ok_root_7_8_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_7_8_1_b4_b8
            · exact ok_root_7_8_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_7_8_1_b4_b10
            · exact ok_root_7_8_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
            · exact ok_root_7_8_1_b4_b12
            · exact ok_root_7_8_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
            · exact ok_root_7_8_1_b4_b14
            · exact ok_root_7_8_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2217)
            · exact ok_root_7_8_1_b4_b16
            · exact ok_root_7_8_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2219)
            · exact ok_root_7_8_1_b4_b18
            · exact ok_root_7_8_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2220)
            · exact ok_root_7_8_1_b4_b20
            · exact ok_root_7_8_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2221)
            · exact ok_root_7_8_1_b4_b22
            · exact ok_root_7_8_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_7_8_1_b4_b24
            · exact ok_root_7_8_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_7_8_1_b4_b26
            · exact ok_root_7_8_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_7_8_1_b4_b28
            · exact ok_root_7_8_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_7_8_1_b4_b30
            · exact ok_root_7_8_1_b4_b31

theorem ok_root_7_8_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.r suffix2228 = some suffix2401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_1.r ([0, 4610679825315780890, 4466767629784193194, 0, 963, 963, 963, 963, 1255, 1255, 963, 963, 963, 963, 963, 963, 1255, 1255, 871, 963, 1255, 1255, 963, 963, 1255, 1255, 1255, 963, 963, 963, 963, 963, 1255, 1255, 963, 963, 0, 1255, 963, 963, 1255, 963, 1255, 963, 963, 963, 1255, 963, 963, 1255, 963, 1255, 1255, 1255, 963, 963, 963, 1255, 963, 963, 3629897833760800286, 3436094181788269854, 0, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 2832190091702619262, 4196313900595026146, 0, 963, 963, 507, 963, 871, 963, 507, 963, 523, 963, 507, 523, 1255, 1255, 507, 507, 523, 963, 523, 963, 1255, 1255, 523, 963, 523, 963, 523, 523, 523, 1255, 523, 523, 3908357233150269650, 3584862082526354926, 0, 1255, 1255, 507, 963, 1255, 1255, 1255, 1255, 1255, 1255, 507, 507, 1255, 1255, 507, 1255, 1255, 1255, 871, 963, 1255, 1255, 1255, 1255, 1255, 1255, 523, 963, 1255, 1255, 1255, 2868403735523663054, 4475373658457512554, 4556377076290034442, 4313346140956269130, 3665926458880262022, 3426998935703903750, 4024961619040672346, 3898940500824037826, 3485633322850197158, 3409002318610308566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2401
  | decide +kernel

theorem ok_root_7_8_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix2402 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l ([0, 871, 871, 135, 135, 871, 871, 135, 135, 523, 523, 135, 135, 871, 871, 871, 135, 871, 135, 135, 135, 871, 871, 135, 135, 523, 523, 135, 135, 871, 871, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_7_8_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix2435 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r ([0, 871, 871, 135, 135, 871, 871, 135, 963, 523, 523, 135, 135, 871, 507, 135, 871, 871, 963, 135, 135, 871, 871, 135, 135, 523, 523, 135, 135, 523, 871, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_7_8_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix2468 = some suffix2501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2501
  | decide +kernel

theorem ok_root_7_8_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix2501 = some suffix2534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2534
  | decide +kernel

theorem ok_root_7_8_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix2534 = some suffix2565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l ([0, 871, 871, 871, 871, 871, 871, 1607237149409635798, 1643222060452736422, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 2084899381728382830, 871, 871, 1994687137023970886, 871, 871, 871, 871, 871, 871, 1940723037613223566, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix2565
  | decide +kernel

theorem ok_root_7_8_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix2565 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r ([0, 871, 871, 871, 1255, 871, 1255, 1670199763651169662, 1255, 871, 871, 871, 871, 871, 871, 871, 1255, 871, 1255, 1315, 1255, 2319051648562253494, 1255, 1994625701811760654, 1315, 871, 871, 871, 871, 871, 871, 871, 1255] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_7_8_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix2598 = some suffix2621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l ([0, 953995713432735086, 135, 135, 1354877618559806758, 845927009051159918, 135, 135, 135, 1210797623446023510, 1282820076061478198, 1008012778380053702, 135, 135, 135, 1679294752037457326, 135, 135, 135, 135, 1580277107116674534, 1616253222066752958, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2621
  | decide +kernel

theorem ok_root_7_8_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix2621 = some suffix2654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r ([0, 135, 1315, 135, 135, 1408885681255730446, 1453895332200008950, 1165612342699158694, 9, 135, 135, 135, 135, 1336836934850424094, 1390844980366486798, 1080044009908669622, 1152084028940381350, 135, 135, 135, 135, 1706263667732811142, 1315, 135, 135, 135, 135, 135, 135, 1643230916675251606, 1670208611283758454, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2654
  | decide +kernel

theorem ok_root_7_8_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix2654 = some suffix2687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l ([0, 523, 523, 523, 135, 523, 523, 735, 523, 523, 523, 523, 523, 523, 507, 523, 523, 523, 523, 135, 135, 523, 523, 523, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix2687
  | decide +kernel

theorem ok_root_7_8_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix2687 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r ([0, 507, 507, 135, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_7_8_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix2720 = some suffix2753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 135, 135, 135, 735, 523, 1187, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 523, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2753
  | decide +kernel

theorem ok_root_7_8_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix2753 = some suffix2786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 507, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2786
  | decide +kernel

theorem ok_root_7_8_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix2786 = some suffix2819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l ([0, 735, 871, 871, 871, 871, 871, 871, 871, 735, 523, 735, 523, 735, 735, 735, 735, 871, 871, 871, 871, 871, 871, 871, 871, 735, 523, 735, 523, 871, 871, 871, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix2819
  | decide +kernel

theorem ok_root_7_8_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix2819 = some suffix2852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r ([0, 507, 507, 507, 507, 871, 507, 871, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 523, 523, 871, 871, 871, 871, 523, 523, 523, 523, 871, 871, 871, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix2852
  | decide +kernel

theorem ok_root_7_8_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix2852 = some suffix2885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l ([0, 746856699241368950, 871, 242295623618727102, 135, 1134236489910259038, 1210762542153092422, 818888033849240798, 917940845962194126, 735, 735, 116212520727694534, 314353303555894438, 735, 735, 719800114673560814, 827860117451320542, 1310061155244330598, 135, 135, 135, 1508219590388141550, 1544195688158350798, 1165823174053662046, 135, 1220006857962155622, 523, 647839080090381702, 135, 1436153268976659958, 1490152544169496030, 1080246062350019942, 1152268514965482830] ++ tail) = some tail from by
      intro tail
      rfl) suffix2885
  | decide +kernel

theorem ok_root_7_8_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix2885 = some suffix2918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r ([0, 135, 507, 135, 135, 1273786583016901942, 1327803424625986854, 998979268155616454, 1071019287187319990, 507, 507, 135, 135, 735, 507, 908907327147822294, 989945740751318222, 135, 135, 135, 135, 1580180573431655854, 1616174246208048526, 135, 135, 135, 135, 135, 135, 871, 1571147088977005990, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2918
  | decide +kernel

theorem ok_root_7_8_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l suffix2918 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.l ([0, 871, 871, 135, 135, 871, 871, 135, 135, 871, 523, 135, 135, 871, 871, 135, 135, 1315, 135, 1315, 135, 4555435010999958122, 4609531103270009418, 135, 135, 4097140971140439302, 3862839441282981214, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_7_8_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r suffix2946 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.l.r ([0, 1315, 1315, 135, 135, 871, 1255, 135, 135, 523, 523, 135, 135, 871, 871, 135, 135, 1315, 1315, 135, 135, 1315, 1315, 135, 135, 1315, 1315, 135, 135, 1315, 1315, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_7_8_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l suffix2979 = some suffix3003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3003
  | decide +kernel

theorem ok_root_7_8_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r suffix3003 = some suffix3036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3036
  | decide +kernel

theorem ok_root_7_8_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l suffix3036 = some suffix3037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.l ([2931144158969393150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3037
  | decide +kernel

theorem ok_root_7_8_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r suffix3037 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.l.r ([0, 1315, 1255, 1315, 1315, 2733637381286588318, 1315, 2355124331557031638, 1315, 871, 871, 135, 1315, 871, 1255, 2328129165021482734, 1315, 1315, 1315, 1315, 1315, 1315, 3701804967108337598, 1315, 1315, 1315, 3066947553972641742, 2778717306536009670, 1315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_7_8_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l suffix3066 = some suffix3076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 1994757462818418294, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3076
  | decide +kernel

theorem ok_root_7_8_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r suffix3076 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 2039705575471345190, 1315, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1315, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_7_8_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l suffix3105 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.l ([0, 523, 523, 135, 135, 523, 523, 871, 135, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 4609258355931101802, 135, 4043080183535000798, 523, 3908002980871757206, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_7_8_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r suffix3138 = some suffix3171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.l T5_1.l.r ([0, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 135, 523, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3171
  | decide +kernel

theorem ok_root_7_8_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l suffix3171 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1187, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_7_8_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r suffix3204 = some suffix3237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.l T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3237
  | decide +kernel

theorem ok_root_7_8_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l suffix3237 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.l ([0, 871, 871, 871, 871, 871, 2337312015553654662, 871, 871, 523, 871, 523, 871, 871, 2292276105179254670, 871, 871, 1, 3337057566567432190, 2796731627853463486, 523, 3337075090151383038, 523, 2778717306670096326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_7_8_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r suffix3261 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.l T5_1.l.r ([0, 523, 523, 523, 523, 871, 871, 871, 871, 523, 523, 523, 523, 871, 523, 523, 523, 871, 3746973085031522302, 3319078524111233022, 523, 3111983447292886998, 3075954804808835030, 2760702968189542342, 2733681507780362182, 523, 523, 523, 523, 871, 3093969237719891934, 2760703028344168398, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_7_8_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l suffix3294 = some suffix3314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 1940723132102430334, 135, 1931926686892715974, 135, 135, 135, 1, 1886688792796515982, 135, 135, 135, 1, 135, 135, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3314
  | decide +kernel

theorem ok_root_7_8_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r suffix3314 = some suffix3347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.r T3_7.r.r T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 1904650509237128806, 523, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 2355265077635059542, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3347
  | decide +kernel

theorem ok_root_7_8_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.l suffix2401 = some suffix3347 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_7.r T4_8.r T5_1.l suffix2402 = some suffix3347
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2654)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_7_8_1_b6_b0
            · exact ok_root_7_8_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_7_8_1_b6_b2
            · exact ok_root_7_8_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
            · exact ok_root_7_8_1_b6_b4
            · exact ok_root_7_8_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
            · exact ok_root_7_8_1_b6_b6
            · exact ok_root_7_8_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2786)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2687)
            · exact ok_root_7_8_1_b6_b8
            · exact ok_root_7_8_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_7_8_1_b6_b10
            · exact ok_root_7_8_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
            · exact ok_root_7_8_1_b6_b12
            · exact ok_root_7_8_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
            · exact ok_root_7_8_1_b6_b14
            · exact ok_root_7_8_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
            · exact ok_root_7_8_1_b6_b16
            · exact ok_root_7_8_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3003)
            · exact ok_root_7_8_1_b6_b18
            · exact ok_root_7_8_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_7_8_1_b6_b20
            · exact ok_root_7_8_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
            · exact ok_root_7_8_1_b6_b22
            · exact ok_root_7_8_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_7_8_1_b6_b24
            · exact ok_root_7_8_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_7_8_1_b6_b26
            · exact ok_root_7_8_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3261)
            · exact ok_root_7_8_1_b6_b28
            · exact ok_root_7_8_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3314)
            · exact ok_root_7_8_1_b6_b30
            · exact ok_root_7_8_1_b6_b31

theorem ok_root_7_8_1_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix3348 = some suffix3381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3381
  | decide +kernel

theorem ok_root_7_8_1_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix3381 = some suffix3414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3414
  | decide +kernel

theorem ok_root_7_8_1_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix3414 = some suffix3447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l ([0, 135, 963, 135, 963, 963, 963, 135, 963, 135, 963, 135, 963, 135, 963, 135, 963, 135, 963, 135, 135, 135, 963, 135, 135, 135, 963, 135, 135, 135, 963, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3447
  | decide +kernel

theorem ok_root_7_8_1_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix3447 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_7_8_1_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix3474 = some suffix3507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l ([0, 1255, 1255, 1255, 963, 1255, 1255, 1255, 1255, 963, 963, 963, 963, 1255, 1255, 1255, 1255, 1255, 1255, 1255, 963, 1255, 1255, 1255, 1255, 963, 963, 963, 963, 1255, 1255, 1255, 1255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3507
  | decide +kernel

theorem ok_root_7_8_1_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix3507 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r ([2372541789742042134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_7_8_1_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l suffix3508 = some suffix3540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.l ([0, 1315, 963, 1315, 1315, 9, 9, 9, 963, 963, 135, 963, 1444861813385637110, 1255, 9, 9, 1315, 963, 135, 1315, 1315, 1315, 1315, 1315, 135, 963, 135, 135, 1315, 963, 135, 1315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3540
  | decide +kernel

theorem ok_root_7_8_1_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r suffix3540 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.l T3_7.r.r T4_8.r.r T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_7_8_1_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l suffix3554 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.l ([0, 507, 963, 507, 963, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 523, 523, 523, 523, 523, 963, 523, 963, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_7_8_1_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r suffix3587 = some suffix3619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.l T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 507, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 523, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3619
  | decide +kernel

theorem ok_root_7_8_1_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l suffix3619 = some suffix3652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.l ([0, 135, 963, 135, 963, 507, 963, 135, 963, 507, 523, 135, 963, 507, 507, 135, 963, 135, 963, 135, 135, 135, 963, 135, 135, 135, 523, 135, 135, 135, 523, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3652
  | decide +kernel

theorem ok_root_7_8_1_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r suffix3652 = some suffix3683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.l T4_8.r.r T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3683
  | decide +kernel

theorem ok_root_7_8_1_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l suffix3683 = some suffix3716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.l ([0, 507, 507, 507, 507, 507, 1255, 507, 507, 507, 507, 507, 507, 507, 507, 507, 507, 871, 963, 963, 963, 1255, 1255, 1255, 963, 523, 523, 507, 523, 871, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3716
  | decide +kernel

theorem ok_root_7_8_1_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r suffix3716 = some suffix3749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.l T5_1.r.r ([0, 963, 963, 963, 963, 1255, 1255, 963, 963, 507, 963, 507, 963, 963, 1255, 507, 963, 963, 963, 963, 963, 963, 1255, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3749
  | decide +kernel

theorem ok_root_7_8_1_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l suffix3749 = some suffix3782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.l ([0, 507, 507, 135, 963, 507, 963, 1143050501536074926, 963, 507, 507, 507, 507, 507, 507, 507, 507, 135, 963, 135, 135, 963, 963, 135, 963, 523, 523, 135, 135, 963, 963, 135, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3782
  | decide +kernel

theorem ok_root_7_8_1_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r suffix3782 = some suffix3814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.r.r.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.l T2_10.l.r T3_7.r.r T4_8.r.r T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 507, 963, 963, 963, 507, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3814
  | decide +kernel

theorem ok_root_7_8_1_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l suffix3814 = some suffix3847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.l ([0, 963, 963, 963, 963, 1255, 963, 963, 963, 963, 963, 135, 963, 963, 963, 963, 963, 1315, 1315, 1315, 963, 1315, 1315, 1315, 1315, 963, 963, 963, 963, 1315, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3847
  | decide +kernel

theorem ok_root_7_8_1_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r suffix3847 = some suffix3877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.l T5_1.r.r ([0, 963, 963, 963, 963, 963, 1315, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 1315, 963, 1315, 1315, 1315, 1315, 963, 963, 963, 963, 963, 963, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3877
  | decide +kernel

theorem ok_root_7_8_1_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l suffix3877 = some suffix3910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.l ([0, 135, 963, 135, 135, 135, 963, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 963, 135, 135, 135, 1315, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3910
  | decide +kernel

theorem ok_root_7_8_1_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r suffix3910 = some suffix3943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.l.v).add T4_8.r.r.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.l T4_8.r.r T5_1.r.r ([0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 1315, 963, 1315, 1315, 1315, 963, 963, 963, 963, 963, 963, 135, 963] ++ tail) = some tail from by
      intro tail
      rfl) suffix3943
  | decide +kernel

theorem ok_root_7_8_1_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l suffix3943 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.l.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.l ([0, 1255, 1255, 1255, 1255, 1255, 1255, 1315, 1255, 1255, 963, 963, 963, 1255, 1255, 1255, 1255, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1315, 1255, 1315, 963, 1315, 1255, 1315, 1315] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_7_8_1_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r suffix3976 = some suffix3977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.r.r.v).add T4_8.r.l.v).add T5_1.r.r.v) T1_7.l.r T2_10.l.l T3_7.r.r T4_8.r.l T5_1.r.r ([2877138041146703150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3977
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
