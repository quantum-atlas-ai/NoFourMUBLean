import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_10.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix9811 = some suffix9815 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_10 ([0, 1452194218482081366, 2092109444908325842, 1686776442009951614] ++ tail) = some tail from by
      intro tail
      rfl) suffix9815
  | decide +kernel

theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.l suffix9816 = some suffix9897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.l ([0, 1217374623957401598, 1685748503392423934, 1123230118395780910, 0, 1280346034153586686, 143, 143, 143, 843, 143, 843, 143, 979009548382322438, 143, 844288588165528990, 143, 825895957228609358, 143, 691166200893636086, 143, 1721421428480438270, 2108607447044845566, 1469418070975586302, 143, 1631384551711469566, 2027577752367517694, 1379372346565648382, 143, 1658542531515019262, 1159100757053005558, 143, 1208332386296504318, 1559498455499698174, 1023983972205952838, 143, 987769838851031038, 1433634460550189054, 798996998798811134, 0, 843, 143, 843, 143, 843, 843, 843, 843, 672782366083276694, 143, 843, 143, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 1, 1469452782646087678, 879868784205569934, 1199456930948284414, 843, 843, 843, 843, 943279534240952318, 628502833435787262, 655101582980190206, 394315112120852478, 1856648251122622462, 2288984520299393022, 1622548662381322238, 2036879273437016062, 1298887579991252990] ++ tail) = some tail from by
      intro tail
      rfl) suffix9897
  | decide +kernel

theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.r suffix9897 = some suffix10025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.l T4_2.l T5_11.r ([0, 2253429968529124974, 9, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 1965137684936945662, 2478793628469644910, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 843, 143, 143, 143, 143, 143, 143, 143, 1775609097976762366, 143, 143, 143, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 1587363970658848422, 1182515345405259766, 2029164609036111118, 1141516236373323774, 1785618273768345198, 1412976281499226110, 2048216276506742246, 2784511702700314510, 9, 2505072858357936126, 2541360848515821566, 3000973484574363422, 2037477745869942694, 1740274998831468542, 2244809402230263542] ++ tail) = some tail from by
      intro tail
      rfl) suffix10025
  | decide +kernel

theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.l suffix10025 = some suffix10178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.l ([0, 1533584789355895730, 0, 599, 143, 599, 143, 763417232138050782, 143, 599, 143, 5, 143, 143, 565487598559042646, 143, 5, 143, 1289705146548420230, 143, 599, 599, 1141068766717828878, 143, 5, 599, 5, 143, 599, 5, 143, 143, 0, 599, 599, 599, 599, 143, 599, 599, 1236355821223288006, 0, 843, 143, 843, 143, 843, 843, 843, 843, 430388380119866534, 143, 5, 143, 843, 143, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 754146227108560454, 143, 5, 835571394212273414, 843, 843, 843, 843, 5, 0, 5, 599, 599, 843, 843, 5, 1017292884006671594, 5, 5, 620413952043522130, 5, 5, 599, 599, 843, 843, 5, 5, 5, 1115277978125737030, 5, 5, 664961781323537814, 5, 5, 0, 5, 2099688449640464382, 599, 1550447585658347518, 2018667499499827198, 5, 599, 1478574674987802622, 5, 5, 5, 1731153748627037734, 0, 843, 843, 5, 1703710306918105086, 843, 843, 843, 843, 5, 1388528959167791102, 5, 843, 843, 5, 843, 2207624937832984574, 5, 2072693017198534654, 843, 843, 5, 843, 5, 1, 5, 0, 5, 5, 843, 5, 5, 5, 5, 5, 5, 5, 1299292132237909806, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix10178
  | decide +kernel

theorem ok_root_9_2_11_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix10179 = some suffix10212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10212
  | decide +kernel

theorem ok_root_9_2_11_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix10212 = some suffix10237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10237
  | decide +kernel

theorem ok_root_9_2_11_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix10237 = some suffix10261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l ([0, 143, 143, 599, 143, 143, 599, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 599, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10261
  | decide +kernel

theorem ok_root_9_2_11_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix10261 = some suffix10268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r ([0, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10268
  | decide +kernel

theorem ok_root_9_2_11_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix10268 = some suffix10301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10301
  | decide +kernel

theorem ok_root_9_2_11_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix10301 = some suffix10334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10334
  | decide +kernel

theorem ok_root_9_2_11_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix10334 = some suffix10367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l ([0, 143, 143, 599, 143, 143, 143, 1697616648720896662, 143, 143, 143, 143, 143, 143, 143, 801480707472888838, 143, 143, 143, 599, 143, 843, 143, 3093182294790249038, 599, 143, 143, 599, 143, 143, 143, 5, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10367
  | decide +kernel

theorem ok_root_9_2_11_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix10367 = some suffix10396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10396
  | decide +kernel

theorem ok_root_9_2_11_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix10396 = some suffix10409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10409
  | decide +kernel

theorem ok_root_9_2_11_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix10409 = some suffix10416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10416
  | decide +kernel

theorem ok_root_9_2_11_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix10416 = some suffix10417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l ([2733683020967057426] ++ tail) = some tail from by
      intro tail
      rfl) suffix10417
  | decide +kernel

theorem ok_root_9_2_11_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix10417 = some suffix10418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r ([3161524499892668198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10418
  | decide +kernel

theorem ok_root_9_2_11_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix10418 = some suffix10448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10448
  | decide +kernel

theorem ok_root_9_2_11_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix10448 = some suffix10477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10477
  | decide +kernel

theorem ok_root_9_2_11_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix10477 = some suffix10491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 5, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10491
  | decide +kernel

theorem ok_root_9_2_11_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix10491 = some suffix10504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10504
  | decide +kernel

theorem ok_root_9_2_11_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix10504 = some suffix10518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l ([0, 599, 143, 599, 143, 143, 143, 599, 143, 143, 143, 143, 143, 2702994117471186942] ++ tail) = some tail from by
      intro tail
      rfl) suffix10518
  | decide +kernel

theorem ok_root_9_2_11_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix10518 = some suffix10519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r ([4547102466353797822] ++ tail) = some tail from by
      intro tail
      rfl) suffix10519
  | decide +kernel

theorem ok_root_9_2_11_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix10519 = some suffix10527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l ([0, 599, 599, 143, 599, 599, 599, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10527
  | decide +kernel

theorem ok_root_9_2_11_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix10527 = some suffix10528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r ([4610618835719706758] ++ tail) = some tail from by
      intro tail
      rfl) suffix10528
  | decide +kernel

theorem ok_root_9_2_11_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix10528 = some suffix10561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l ([0, 2504932310510153726, 143, 3902858974952693466, 143, 843, 143, 843, 143, 143, 143, 143, 143, 843, 143, 2768198310073286654, 143, 2657861218036674558, 3162140612130934782, 2621973167347306494, 3288337935549870078, 843, 3117130875446652926, 2558957811049951230, 3225331349609271294, 2171763206217183230, 2622008291078672382, 2036835666436808702, 2595136201343823870, 1, 2558984181646323710, 1955805928788881406, 2523113645808496638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10561
  | decide +kernel

theorem ok_root_9_2_11_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix10561 = some suffix10583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 3905286184551645046, 3643972153695551446, 3986280329977667582, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix10583
  | decide +kernel

theorem ok_root_9_2_11_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix10583 = some suffix10614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l ([0, 599, 143, 599, 599, 3479704865020583378, 4308859038331837978, 2083286525738490882, 599, 5, 143, 599, 143, 2881074041110666642, 143, 5, 1885673259307899882, 2577148303448686590, 599, 599, 599, 2505138881906626558, 3423674030545219582, 5, 3833857018621956094, 5, 2550342080783396862, 5, 2469321053375320062, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix10614
  | decide +kernel

theorem ok_root_9_2_11_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix10614 = some suffix10634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r ([0, 143, 143, 143, 143, 143, 599, 143, 143, 143, 143, 143, 143, 143, 143, 599, 4472870480968433558, 4023376934471568306, 143, 3843189355017449470] ++ tail) = some tail from by
      intro tail
      rfl) suffix10634
  | decide +kernel

theorem ok_root_9_2_11_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix10634 = some suffix10635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l ([1965851315536314366] ++ tail) = some tail from by
      intro tail
      rfl) suffix10635
  | decide +kernel

theorem ok_root_9_2_11_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix10635 = some suffix10636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r ([2551414979913600518] ++ tail) = some tail from by
      intro tail
      rfl) suffix10636
  | decide +kernel

theorem ok_root_9_2_11_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix10636 = some suffix10637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l ([2119456978244738110] ++ tail) = some tail from by
      intro tail
      rfl) suffix10637
  | decide +kernel

theorem ok_root_9_2_11_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix10637 = some suffix10638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r ([2984978545324982198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10638
  | decide +kernel

theorem ok_root_9_2_11_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix10638 = some suffix10639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l ([2529794119279206398] ++ tail) = some tail from by
      intro tail
      rfl) suffix10639
  | decide +kernel

theorem ok_root_9_2_11_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix10639 = some suffix10640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r ([3138082855139020282] ++ tail) = some tail from by
      intro tail
      rfl) suffix10640
  | decide +kernel

theorem ok_root_9_2_11_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix10640 = some suffix10641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l ([1777253371774770662] ++ tail) = some tail from by
      intro tail
      rfl) suffix10641
  | decide +kernel

theorem ok_root_9_2_11_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix10641 = some suffix10642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_7.l.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r ([2426262872277196798] ++ tail) = some tail from by
      intro tail
      rfl) suffix10642
  | decide +kernel

theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.r suffix10178 = some suffix10642 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_10.l T3_9.l T4_2.r T5_11.r suffix10179 = some suffix10642
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10504)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10396)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10212)
            · exact ok_root_9_2_11_b3_b0
            · exact ok_root_9_2_11_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10261)
            · exact ok_root_9_2_11_b3_b2
            · exact ok_root_9_2_11_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10301)
            · exact ok_root_9_2_11_b3_b4
            · exact ok_root_9_2_11_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10367)
            · exact ok_root_9_2_11_b3_b6
            · exact ok_root_9_2_11_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_9_2_11_b3_b8
            · exact ok_root_9_2_11_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10417)
            · exact ok_root_9_2_11_b3_b10
            · exact ok_root_9_2_11_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10448)
            · exact ok_root_9_2_11_b3_b12
            · exact ok_root_9_2_11_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10491)
            · exact ok_root_9_2_11_b3_b14
            · exact ok_root_9_2_11_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10518)
            · exact ok_root_9_2_11_b3_b16
            · exact ok_root_9_2_11_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10527)
            · exact ok_root_9_2_11_b3_b18
            · exact ok_root_9_2_11_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10561)
            · exact ok_root_9_2_11_b3_b20
            · exact ok_root_9_2_11_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10614)
            · exact ok_root_9_2_11_b3_b22
            · exact ok_root_9_2_11_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
            · exact ok_root_9_2_11_b3_b24
            · exact ok_root_9_2_11_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10637)
            · exact ok_root_9_2_11_b3_b26
            · exact ok_root_9_2_11_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
            · exact ok_root_9_2_11_b3_b28
            · exact ok_root_9_2_11_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10641)
            · exact ok_root_9_2_11_b3_b30
            · exact ok_root_9_2_11_b3_b31

theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.l suffix10642 = some suffix10678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.l ([0, 1280564463687856126, 708959744198778878, 0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 1172864474522243070, 250190690251374590, 223142322241347582, 1865812478778322942, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10678
  | decide +kernel

theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.r suffix10678 = some suffix10763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.l T5_11.r ([0, 1776038839662776318, 2316610672864075774, 0, 843, 843, 843, 143, 843, 843, 843, 843, 843, 1820837976903626750, 843, 143, 843, 1, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 1, 843, 143, 1, 843, 843, 0, 3270507142355197950, 3725431607238926126, 143, 143, 3279522871624728574, 3779465671859904326, 3482619523204857430, 13, 143, 143, 143, 143, 2343157891741716478, 2865495544635326462, 2406489117449547774, 3235035892363722750, 3279312499562930174, 3599173115063041838, 143, 143, 3288328280338513918, 3581158313162039294, 3923633636686683758, 2586093173128966142, 2964386238728019878, 143, 143, 1, 2991363624182857726, 2631282551585148926, 3234680500898824190, 1, 2199551816573628414, 1713418492341891070, 2335090024186195862, 916371070580101118, 1416340353097232382, 1124213124150808574, 1326716454915371006, 673563075468095486, 1218603220904251390, 2343281200788852734, 2874863336702087166, 1, 2739807686931189758, 1506131421227929598, 1992616224389099518, 1, 1830512614311202814] ++ tail) = some tail from by
      intro tail
      rfl) suffix10763
  | decide +kernel

theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.l suffix10763 = some suffix10860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.l ([0, 997656026004069846, 0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 1371771162610113434, 0, 843, 843, 927317459612996906, 843, 843, 927334828485989770, 5, 843, 5, 843, 843, 843, 5, 5, 843, 843, 843, 843, 843, 5, 843, 5, 862494985906298598, 1087814699581939710, 1309036121870573054, 250665546817740526, 881362605405379562, 16451634536202238, 620171161656892710, 1523970380492971766, 0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 5, 1965797231290228270, 1776144523232690174, 1830653637399945086, 988552288014491646, 5, 907478333791674366, 1160013924368653878] ++ tail) = some tail from by
      intro tail
      rfl) suffix10860
  | decide +kernel

theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.r suffix10860 = some suffix11104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.l T3_9.r T4_2.r T5_11.r ([0, 0, 843, 143, 843, 143, 843, 843, 843, 843, 143, 143, 143, 143, 843, 843, 843, 843, 843, 143, 843, 143, 843, 843, 843, 843, 843, 143, 843, 143, 843, 843, 843, 843, 0, 143, 143, 143, 143, 3307700418233055914, 13, 3182109802665699330, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 843, 13, 843, 13, 143, 143, 143, 143, 143, 143, 143, 143, 0, 843, 143, 1697616373843104542, 2607131193675555366, 843, 843, 1733636104186213278, 2615927286504907598, 485938556565460818, 143, 774467673881957498, 143, 843, 1247493411520345578, 774458645860816106, 1580751125468005142, 843, 843, 1679338144081811138, 3215134734460095230, 843, 843, 843, 2822569501384492610, 843, 143, 953864316841367586, 1454650533469337042, 843, 843, 872878482344908930, 1499615757272159882, 0, 143, 143, 143, 143, 13, 13, 13, 143, 143, 143, 143, 143, 143, 2498948045352330014, 143, 143, 143, 3218499239942940114, 143, 3290134621088131106, 13, 13, 13, 143, 143, 143, 143, 143, 143, 2696605051138491914, 143, 1768050206476603390, 2479609833245297830, 2029804025482972478, 2587951311444167338, 954237032174489598, 1634803195296644746, 1409623705147059218, 0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 502980040406802430, 1165192498585268222, 278701049714319286, 1498902636451720510, 0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 143, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 1, 843, 2460098289527910398, 843, 843, 843, 3371261513755660286, 3110466333632896934, 0, 3984502601437564286, 143, 3465695841634429018, 13, 3564291247850777282, 13, 13, 13, 143, 143, 143, 143, 2989572121846050726, 143, 3002185720105454018, 13, 4184868803662970558, 4005160225491737546, 3825332900294601578, 3762432039109884354, 3968858749597138454, 13, 3681296877232048954, 13, 3315873143002083326, 143, 3735190538616467446, 3726403241855896410, 3270880874000175102, 3842960269918805518, 3474122498078101198, 3582358422742256402, 2307691298864738302, 2875354853920894758, 2452333544556339198, 2866769867751632054, 1925827430926028798, 2453240514952228862, 1426033692731514782, 2101827163724656638, 1326382625598763006, 1857929469832900606, 1299862036448346110, 1948581193449926654] ++ tail) = some tail from by
      intro tail
      rfl) suffix11104
  | decide +kernel

theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.l suffix11104 = some suffix11105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.l ([557328164561747966] ++ tail) = some tail from by
      intro tail
      rfl) suffix11105
  | decide +kernel

theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.r suffix11105 = some suffix11106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.l T5_11.r ([1417550288148762118] ++ tail) = some tail from by
      intro tail
      rfl) suffix11106
  | decide +kernel

theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.l suffix11106 = some suffix11107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.l ([1633454765914463462] ++ tail) = some tail from by
      intro tail
      rfl) suffix11107
  | decide +kernel

theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.r suffix11107 = some suffix11108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.l T4_2.r T5_11.r ([1508510274502623230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11108
  | decide +kernel

theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.l suffix11108 = some suffix11109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.l ([7672883871358878] ++ tail) = some tail from by
      intro tail
      rfl) suffix11109
  | decide +kernel

theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.r suffix11109 = some suffix11110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.l T5_11.r ([431331669473751038] ++ tail) = some tail from by
      intro tail
      rfl) suffix11110
  | decide +kernel

theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.l suffix11110 = some suffix11111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.l ([809410074421239606] ++ tail) = some tail from by
      intro tail
      rfl) suffix11111
  | decide +kernel

theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.r suffix11111 = some suffix11128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.l T2_10.r T3_9.r T4_2.r T5_11.r ([0, 7858125726629526, 62274407071240190, 170405321318079694, 81062398991580614, 7716993353186982, 53064391382740990, 8161007684033958, 8713967217024702, 637772859410243582, 1115224062073122814, 818268461313564254, 944751064145010686, 484623727662399486, 935053276881588222, 421995399927046054, 827503035819106302] ++ tail) = some tail from by
      intro tail
      rfl) suffix11128
  | decide +kernel

theorem ok_root_9_2_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.l suffix11128 = some suffix11129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.l ([2820452990723858430] ++ tail) = some tail from by
      intro tail
      rfl) suffix11129
  | decide +kernel

theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.r suffix11129 = some suffix11130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.l T5_11.r ([2902396546247003542] ++ tail) = some tail from by
      intro tail
      rfl) suffix11130
  | decide +kernel

theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.l suffix11130 = some suffix11131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.l ([2758334179904068926] ++ tail) = some tail from by
      intro tail
      rfl) suffix11131
  | decide +kernel

theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.r suffix11131 = some suffix11138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.l T4_2.r T5_11.r ([0, 2982537673317953534, 3500617810586210302, 3136046745826975742, 3816273628029087742, 2289916318515732478, 2848476007039660030] ++ tail) = some tail from by
      intro tail
      rfl) suffix11138
  | decide +kernel

theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.l suffix11138 = some suffix11139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.l ([2253121729315192830] ++ tail) = some tail from by
      intro tail
      rfl) suffix11139
  | decide +kernel

theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.r suffix11139 = some suffix11140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.l T5_11.r ([2596018868939763710] ++ tail) = some tail from by
      intro tail
      rfl) suffix11140
  | decide +kernel

theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.l suffix11140 = some suffix11145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.l ([0, 2334037323866079230, 2361472166765010830, 1, 2253385415132323838] ++ tail) = some tail from by
      intro tail
      rfl) suffix11145
  | decide +kernel

theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.r suffix11145 = some suffix11162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.l T3_9.r T4_2.r T5_11.r ([0, 2793474029423898622, 3307050511385317374, 2901955832961630206, 3537146710497079294, 1, 3172003666226114558, 2757893009429209086, 3271530883833614174, 2046378615856197630, 2505841761111109630, 2055755054060978174, 2587301889554329598, 1, 2334748552504160254, 1902649855474941950, 2416182262553325566] ++ tail) = some tail from by
      intro tail
      rfl) suffix11162
  | decide +kernel

theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.l suffix11162 = some suffix11162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11162
  | decide +kernel

theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.r suffix11162 = some suffix11162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11162
  | decide +kernel

theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.l suffix11162 = some suffix11162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11162
  | decide +kernel

theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.r suffix11162 = some suffix11163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.l T4_2.r T5_11.r ([2462402839658487806] ++ tail) = some tail from by
      intro tail
      rfl) suffix11163
  | decide +kernel

theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.l suffix11163 = some suffix11163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11163
  | decide +kernel

theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.r suffix11163 = some suffix11163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11163
  | decide +kernel

theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.l suffix11163 = some suffix11164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.l ([1786172301222354422] ++ tail) = some tail from by
      intro tail
      rfl) suffix11164
  | decide +kernel

theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.r suffix11164 = some suffix11167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_7.r T2_10.r T3_9.r T4_2.r T5_11.r ([0, 1750029196602466302, 1551861605007892478] ++ tail) = some tail from by
      intro tail
      rfl) suffix11167
  | decide +kernel

theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_7 T2_10 T3_9 T4_2 T5_11 suffix9815 = some suffix11167 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_9 T4_2 T5_11 suffix9816 = some suffix11167
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10678)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10860)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11105)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11107)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11129)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11131)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11145)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
