import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_05.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.r T4_6.r T5_1.r suffix3031 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_3.r T4_6.r T5_1.r ([0, 0, 1375, 1375, 1375, 9, 1375, 695, 1375, 1375, 1375, 695, 9, 1375, 1375, 1375, 1375, 1375, 9, 9, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 9, 2291547227755579618, 9, 9, 9, 0, 695, 695, 695, 1375, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 1375, 1375, 1375, 695, 1375, 695, 1375, 695, 695, 695, 1375, 695, 695, 695, 695, 0, 1375, 9, 1375, 9, 1375, 1387, 1375, 1375, 9, 9, 1375, 1375, 9, 1375, 1375, 9, 1375, 1375, 9, 1375, 1375, 1375, 9, 1375, 9, 0, 1375, 1375, 1375, 1375, 695, 1375, 1375, 695, 1375, 1375, 1375, 695, 695, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 695, 1375, 1375, 1375, 2219208519517891058, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 9, 1375, 1375, 695, 695, 695, 695, 695, 9, 695, 9, 9, 0, 1375, 695, 695, 1375, 695, 1375, 1375, 1375, 9, 3719916946537925114, 9, 3075595156907477050, 9, 3602612335893399978, 9, 0, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 21, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 3575362739789392746, 4079797010799551066, 2931137436599413146, 4611444765883942954, 3435548832611887874, 3566382006124430858, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_3_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.l suffix3234 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_3_6_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.r suffix3234 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_3_6_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.l suffix3234 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.l ([3629606636310135890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_3_6_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.r suffix3235 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_3_6_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.l suffix3235 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_3_6_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.r suffix3235 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_3_6_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.l suffix3235 = some suffix3236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.l ([3836860179491472554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3236
  | decide +kernel

theorem ok_root_3_6_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.r suffix3236 = some suffix3237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.l T3_3.r T4_6.r T5_1.r ([3503322334212032386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3237
  | decide +kernel

theorem ok_root_3_6_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.l suffix3237 = some suffix3238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.l ([4052232519030375770] ++ tail) = some tail from by
      intro tail
      rfl) suffix3238
  | decide +kernel

theorem ok_root_3_6_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.r suffix3238 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.l T5_1.r ([4358918024980339010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_3_6_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.l suffix3239 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.l ([4016503759275532294] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_3_6_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.r suffix3240 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.l T4_6.r T5_1.r ([0, 3918128227487770450, 4611119312097826586, 4611612270719468534, 4008200833828845866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_3_6_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.l suffix3245 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.l ([3871811456569787954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_3_6_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.r suffix3246 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.l T5_1.r ([4611259644974762362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_3_6_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.l suffix3247 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.l ([4430975258109632518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_3_6_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.r suffix3248 = some suffix3257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_3.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.r T2_5.r T3_3.r T4_6.r T5_1.r ([0, 3900113785768847218, 4611136732191946586, 4467567261481515850, 4611638521161491570, 3818873710296836418, 4611189345222920074, 4593667982464132322, 3611470650106464554] ++ tail) = some tail from by
      intro tail
      rfl) suffix3257
  | decide +kernel

theorem ok_root_3_6_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_3.v).add T4_6.v).add T5_1.v) T1_5 T2_5 T3_3 T4_6 T5_1 suffix1492 = some suffix3257 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_3 T4_6 T5_1 suffix1493 = some suffix3257
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1510)
            · exact ok_root_3_6_1_b0
            · exact ok_root_3_6_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
            · exact ok_root_3_6_1_b2
            · exact ok_root_3_6_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1546)
            · exact ok_root_3_6_1_b4
            · exact ok_root_3_6_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1554)
            · exact ok_root_3_6_1_b6
            · exact ok_root_3_6_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_6_1_b8
            · exact ok_root_3_6_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
            · exact ok_root_3_6_1_b10
            · exact ok_root_3_6_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2801)
            · exact ok_root_3_6_1_b12
            · exact ok_root_3_6_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_3_6_1_b14
            · exact ok_root_3_6_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_3_6_1_b16
            · exact ok_root_3_6_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_3_6_1_b18
            · exact ok_root_3_6_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
            · exact ok_root_3_6_1_b20
            · exact ok_root_3_6_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3236)
            · exact ok_root_3_6_1_b22
            · exact ok_root_3_6_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_3_6_1_b24
            · exact ok_root_3_6_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
            · exact ok_root_3_6_1_b26
            · exact ok_root_3_6_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_3_6_1_b28
            · exact ok_root_3_6_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_3_6_1_b30
            · exact ok_root_3_6_1_b31

theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix3257 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_2 ([0, 3444060384300899494, 0, 2480689916658212174, 2507526693390134470, 2066086209496361858, 3201458847097675046, 3362748913606085538, 2440267222067202942, 3444143465898142002] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6_11 : run_root_3_6 T5_11 suffix3267 = some suffix3267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3267
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1461 = some suffix3267 := by
  have h12 : allH [] run_root_3_6 suffix3267 = some suffix3267 := rfl
  have h11 := prepend (f := run_root_3_6) ok_root_3_6_11 h12
  have h10 := prepend (f := run_root_3_6) ok_root_3_6_10 h11
  have h9 := prepend (f := run_root_3_6) ok_root_3_6_9 h10
  have h8 := prepend (f := run_root_3_6) ok_root_3_6_8 h9
  have h7 := prepend (f := run_root_3_6) ok_root_3_6_7 h8
  have h6 := prepend (f := run_root_3_6) ok_root_3_6_6 h7
  have h5 := prepend (f := run_root_3_6) ok_root_3_6_5 h6
  have h4 := prepend (f := run_root_3_6) ok_root_3_6_4 h5
  have h3 := prepend (f := run_root_3_6) ok_root_3_6_3 h4
  have h2 := prepend (f := run_root_3_6) ok_root_3_6_2 h3
  have h1 := prepend (f := run_root_3_6) ok_root_3_6_1 h2
  have h0 := prepend (f := run_root_3_6) ok_root_3_6_0 h1
  exact h0

theorem ok_root_3_7 : run_root_3 T4_7 suffix3267 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([0, 2552676147447279622, 1, 0, 2643610335826219326, 2750817675673978562, 3264632215387034462, 3065893693369616098, 0, 1, 1184445104648056958, 2164843950693101574, 1571605078521770438, 1795479030996414470, 1, 1894575866180464646, 2895680043142258694, 1, 3093970298931843166, 1, 2957556564080975878, 0, 1418095697456916330, 1733145275333887938, 900499305896923662, 1426971509367526458, 1642844893605275858, 2616228527491942058, 2814748006755573918, 2931841536409371062, 2480821883824547874, 0, 1985601846675780454, 2047759842931240966, 3256099825001845030, 3101742051879714822, 3282031069052858374, 0, 9, 1787012944139220338, 9, 2075128764923070010, 2697108577061381890, 9, 2931471963013186446, 2534706663779362914, 2958255946006717634, 9, 3593869200515641366, 3963164442278162758, 3363350870453937674, 3245945106614272006, 4016997948912206022, 3610890461493600262, 3746253956580795286, 3629002354422538910, 0, 2822484522176481386, 9, 3317897704006158266, 21, 8062833215477842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix3329 = some suffix3340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([2129479532912316422, 2966484922957178586, 0, 0, 1089147617024040966, 8697354671935534, 972176905902989318, 8221223254316690, 8723279077806494, 0, 1044629151542857734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3340
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix3340 = some suffix3346 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([936087788753154054, 0, 1435696810737614854, 1318770183001513990, 0, 1922023310849097734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3346
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix3346 = some suffix3347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([2326921499537702918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3347
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix3347 = some suffix3347 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3347
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1451 = some suffix3347 := by
  have h12 : allH [] run_root_3 suffix3347 = some suffix3347 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix3347 = some suffix3389 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3054851895091522298, 3063833127677655714, 13, 2748924203725353870, 2983040388548968454, 3562355568134567178, 3260613572221421874, 0, 0, 4608726585157253210, 4609254530241436694, 0, 0, 9, 4295990584849377370, 9, 9, 4611198227045183678, 3863320445648725522, 0, 9, 9, 0, 0, 3998446645165551622, 3317932759529768450, 3989421399171031046, 3619959558478726330, 3592823869203293218, 0, 9, 7922336186198410, 3354379310838006678, 9, 0, 8143088336958970, 0, 0, 0, 2120314832638877702, 13, 2416721028209532934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3389
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3389 = some suffix3399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2999405869883730258, 13, 13, 13, 2617919590962607282, 3553347797641577506, 2874387273987090058, 13, 13, 2110845796510834694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3399
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3399 = some suffix3418 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2927347950619641266, 2927348001882531354, 0, 0, 17, 0, 0, 2900325085093702742, 3449763466303565670, 3098483950764886738, 0, 2702166797229078050, 3044581114954903806, 2453064441000893558, 0, 0, 1, 1, 2667964447467069446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3418
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_7.v).add v.v) T1_5 T2_5 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix3418 = some suffix3419 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3419
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix3419 = some suffix3446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 3981311346716177514, 3554951099787415558, 0, 0, 17, 17, 17, 0, 3689593427700994054, 2927769811535736838, 2278829777549271422, 0, 3589376188490184586, 17, 2963376696098784914, 0, 3406509264107237382, 2982784889166364678, 1, 2479823418671972358, 2992223045355413510, 1, 0, 2333920136800469334, 2640591384425136134, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3446
  | decide +kernel

noncomputable def run_root_7_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_7.v).add T4_2.v).add v.v) T1_5 T2_5 T3_7 T4_2 v

theorem ok_root_7_2_0 : run_root_7_2 T5_0 suffix3446 = some suffix3446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3446
  | decide +kernel

theorem ok_root_7_2_1 : run_root_7_2 T5_1 suffix3446 = some suffix3446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3446
  | decide +kernel

theorem ok_root_7_2_2 : run_root_7_2 T5_2 suffix3446 = some suffix3490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_2 T5_2 ([0, 0, 3697460633386139414, 3985725687515315318, 3887384938235444334, 4238041967876897418, 4382631363325344642, 0, 3608852254908652498, 13, 3942083442718833466, 3690330464547957530, 0, 3708186534096729706, 3492365595720152994, 3389767967623450934, 3281593615426339774, 4194760011865158398, 3816765506396059018, 3335786971760803846, 3529573070126563558, 0, 3352973909613709410, 13, 13, 3591779039073675002, 13, 3407835142506046318, 13, 0, 4607943741187897722, 0, 0, 4312135635566170118, 4285333381739557494, 3200617989991424006, 3462010880867868678, 3308792290455552006, 0, 3916187745834173714, 3691078133176010418, 3664795408165134550, 3511505894857237350, 3574697611412086790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3490
  | decide +kernel

theorem ok_root_7_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.l suffix3491 = some suffix3604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.l ([0, 3224583536143978158, 17, 3296640977576335238, 17, 0, 17, 3805547067258437438, 3377705785733685134, 4237944635101543886, 1491, 1491, 1491, 3715475422603288222, 17, 3877604712726961934, 3431749049880969070, 4292084673519025430, 395, 4346356275458596094, 3967676439204519630, 17, 4220475388410666014, 4165834453467102782, 0, 17, 17, 1491, 17, 17, 17, 395, 395, 395, 395, 17, 17, 3787532171350760854, 17, 17, 3359691799616474678, 2972382867656936990, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 0, 3778525860235525742, 395, 3949662358195486430, 3481288714400874310, 395, 395, 4400461138077154398, 395, 17, 4265362125871905706, 395, 4310591378544393114, 4309949650015550918, 395, 395, 4021719999369051814, 395, 395, 395, 395, 395, 4292498141564893946, 395, 4337701014531472114, 395, 0, 395, 395, 395, 395, 395, 395, 395, 17, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 17, 395, 395, 395, 395, 4066755579974704198, 3386713234889083990] ++ tail) = some tail from by
      intro tail
      rfl) suffix3604
  | decide +kernel

theorem ok_root_7_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.r suffix3604 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.l T5_3.r ([0, 2368900776150617830, 17, 2549045186296024558, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_7_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.l suffix3609 = some suffix3694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.l ([0, 3458954833307815934, 3008525386937266174, 4607573933663587410, 0, 3017558991303094270, 3053763521229074430, 1491, 2603483239131590654, 3324119472015060990, 2630733329222971390, 3062568693677961214, 2648352478715703294, 3098782019696955390, 2657535462433796094, 3859590102776028342, 3233590338980351210, 1031, 2657728693226229758, 3733489499258437534, 3053526181499785214, 3886769786749968382, 3098816998241800190, 3482865814718762350, 3216793432737206270, 3734288939426807134, 3616395540380348366, 3644287315891154862, 3688497968487264254, 3188555348942434302, 0, 4156827580134825822, 3625403644661333974, 4409028712431779838, 3715616116973912062, 4283701704970288134, 4382007149396254502, 4130895977164438426, 1031, 4157803225744718634, 4445250749164666326, 4022963517899012818, 4211573742204828918, 21, 3688454125234831270, 3814642600778072062, 4436806499997498290, 395, 4256970378334395234, 4607441933893942974, 21, 4499373212559211814, 4355671337968909478, 0, 3116585603889115134, 2675356595870732286, 3152798929908109310, 2684548375673458686, 395, 395, 1031, 1031, 3341677263542087598, 3832568768252600126, 3143527925432078334, 4075815426371969022, 3179820339012366334, 3179600908663681022, 2711367903690567678, 3215814234682667006, 2720550895990198270, 395, 395, 1031, 1031, 3395720527689371526, 395, 395, 4246899495615766462, 3287836481441558526, 3870113809736273230, 4608410330866347466, 4130482561073216718, 3877604679326928542, 4130473765214040046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3694
  | decide +kernel

theorem ok_root_7_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.r suffix3694 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.l T4_2.r T5_3.r ([0, 2441485689243701246, 2523293211398217726, 3580368351643577618, 2730415251735797758, 3143519284817039062, 3306299095241699326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_7_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.l suffix3701 = some suffix3947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.l ([0, 0, 3986917129147168930, 4067317885993744946, 3546866188337640446, 3407395337662706430, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 0, 1491, 1491, 1491, 1491, 3492858177172771978, 1491, 1491, 1491, 1491, 395, 395, 3834313711480707058, 395, 519, 395, 3519994124179756098, 395, 3924183393771378682, 4049857572692113650, 3825280123905005578, 3888040247534647522, 3609881398606124146, 3564898179024770022, 3555864591348258034, 3501891764689777810, 0, 1491, 1491, 1491, 1491, 1491, 1491, 1491, 395, 395, 395, 395, 395, 395, 395, 395, 395, 3400223040072783946, 2873473948704397510, 395, 1491, 395, 2966544458988806150, 0, 395, 3101748697951314462, 0, 1491, 395, 395, 395, 9, 3003166614270746630, 3590890633645332618, 3751977883568323074, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 4005327351901288250, 395, 3897399290594137962, 395, 3673019754361500590, 395, 3618985354909201474, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 3969509661181851338, 395, 395, 395, 3673081327029367710, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 2930437231299084294, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 3218961507990167558, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 4220889252839289774, 3940655775398720414, 3978314550825416218, 3855087014469117250, 3574433144556753086, 0, 3282152167543156782, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix3947
  | decide +kernel

theorem ok_root_7_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.r suffix3947 = some suffix3993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_7.r T4_2.l T5_3.r ([0, 0, 395, 395, 9, 1918867691953169770, 0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1316471496129911362, 0, 395, 0, 395, 395, 395, 395, 395, 395, 395, 395, 0, 395, 395, 0, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix3993
  | decide +kernel

theorem ok_root_7_2_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix3994 = some suffix4023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l ([0, 1491, 1491, 13, 1491, 1491, 1491, 13, 1031, 1491, 13, 1491, 1491, 3744391252573255690, 1031, 13, 1031, 3474958127880795338, 1031, 1031, 1031, 13, 3771184151826692314, 13, 3672289678053349594, 13, 1491, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4023
  | decide +kernel

theorem ok_root_7_2_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix4023 = some suffix4052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r ([0, 1491, 1491, 1031, 1491, 1031, 1491, 1031, 1031, 1491, 1491, 1491, 1491, 1031, 1031, 1031, 1031, 1031, 395, 1031, 1031, 1491, 3089822300490971638, 3699029800798780010, 3337730965321718610, 1491, 1491, 1491, 1491] ++ tail) = some tail from by
      intro tail
      rfl) suffix4052
  | decide +kernel

theorem ok_root_7_2_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix4052 = some suffix4053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l ([3191002652870076802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4053
  | decide +kernel

theorem ok_root_7_2_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix4053 = some suffix4054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r ([3136093043796446330] ++ tail) = some tail from by
      intro tail
      rfl) suffix4054
  | decide +kernel

theorem ok_root_7_2_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix4054 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l ([3065614347559953570] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_7_2_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix4055 = some suffix4070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r ([0, 1491, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1491, 1491, 1491, 1491, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4070
  | decide +kernel

theorem ok_root_7_2_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix4070 = some suffix4071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4071
  | decide +kernel

theorem ok_root_7_2_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix4071 = some suffix4072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r ([2759717018954016274] ++ tail) = some tail from by
      intro tail
      rfl) suffix4072
  | decide +kernel

theorem ok_root_7_2_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix4072 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l ([3388703639469975842] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_7_2_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix4073 = some suffix4074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r ([3400697629718358170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4074
  | decide +kernel

theorem ok_root_7_2_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix4074 = some suffix4075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4075
  | decide +kernel

theorem ok_root_7_2_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix4075 = some suffix4076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r ([3244746781319522970] ++ tail) = some tail from by
      intro tail
      rfl) suffix4076
  | decide +kernel

theorem ok_root_7_2_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix4076 = some suffix4077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4077
  | decide +kernel

theorem ok_root_7_2_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix4077 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r ([3083435232094209314] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_7_2_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l suffix4078 = some suffix4078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4078
  | decide +kernel

theorem ok_root_7_2_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r suffix4078 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_5.l.r T3_7.r.r T4_2.r.r T5_3.l.r ([3038390439513351922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_7_2_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l suffix4079 = some suffix4112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.l ([0, 3834489633374607234, 395, 1031, 1031, 1031, 395, 1031, 1031, 3807450443399231378, 3870307324068837434, 13, 3762388058846320730, 3573949358618637514, 3529001323392537706, 13, 3483965327085188362, 867, 395, 3852618381101700946, 1031, 867, 395, 1031, 1031, 3879543221792519954, 395, 3807573588718253914, 3861493638894041050, 3628036534637392954, 395, 13, 3556066901605037170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4112
  | decide +kernel

theorem ok_root_7_2_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r suffix4112 = some suffix4145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.l T5_3.l.r ([0, 395, 395, 1031, 1031, 395, 395, 1031, 395, 395, 395, 4607833500904852034, 4107622128215169842, 395, 395, 1031, 1031, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 4608309124853405942, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4145
  | decide +kernel

theorem ok_root_7_2_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l suffix4145 = some suffix4167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.l ([0, 13, 1031, 13, 1031, 1031, 1031, 1031, 13, 13, 13, 3780631155824621482, 1031, 1031, 1031, 1031, 13, 1031, 3771535995597731866, 13, 3520011716264985882, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4167
  | decide +kernel

theorem ok_root_7_2_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r suffix4167 = some suffix4200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.l T4_2.r.r T5_3.l.r ([0, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 3708300882877626826, 4495287327983426846, 13, 3627112944357395726, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 3852424866987833674, 1031, 3735489606400805234, 3852284129532210390, 1031, 1031, 1031, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix4200
  | decide +kernel

theorem ok_root_7_2_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l suffix4200 = some suffix4201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.l ([3318110596047978990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4201
  | decide +kernel

theorem ok_root_7_2_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r suffix4201 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.l T5_3.l.r ([0, 395, 395, 1031, 395, 395, 395, 1031, 1031, 395, 395, 1031, 1031, 2742046312242741254, 395, 1031, 1031, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1031, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_7_2_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l suffix4234 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.l ([3227875875523626114] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_7_2_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r suffix4235 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.l.v).add T3_7.r.r.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.l T3_7.r.r T4_2.r.r T5_3.l.r ([0, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_7_2_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l suffix4268 = some suffix4269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.l ([3645505575245014946] ++ tail) = some tail from by
      intro tail
      rfl) suffix4269
  | decide +kernel

theorem ok_root_7_2_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r suffix4269 = some suffix4270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.l T5_3.l.r ([4607451188988512058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4270
  | decide +kernel

theorem ok_root_7_2_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l suffix4270 = some suffix4271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.l ([3452105877982193802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4271
  | decide +kernel

theorem ok_root_7_2_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r suffix4271 = some suffix4272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.l.v).add T4_2.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.l T4_2.r.r T5_3.l.r ([4608405212318910834] ++ tail) = some tail from by
      intro tail
      rfl) suffix4272
  | decide +kernel

theorem ok_root_7_2_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l suffix4272 = some suffix4273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.l ([3407711997170238414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4273
  | decide +kernel

theorem ok_root_7_2_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r suffix4273 = some suffix4288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_5.l.r.v).add T3_7.r.r.v).add T4_2.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_5.l.r T3_7.r.r T4_2.r.l T5_3.l.r ([0, 3264023419715248486, 3057244942656782342, 3254915065298403950, 3084160909877821758, 9, 395, 395, 3318018236681699782, 395, 2967085384156692486, 395, 3084231476198948870, 2787117424169041926, 3291018629158412734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4288
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
