import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_06.Part012

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_6_11_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r suffix14531 = some suffix14532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.l T5_11.l.r ([4367882002968353378] ++ tail) = some tail from by
      intro tail
      rfl) suffix14532
  | decide +kernel

theorem ok_root_9_6_11_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l suffix14532 = some suffix14545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.l ([0, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 2342634672737689598, 283] ++ tail) = some tail from by
      intro tail
      rfl) suffix14545
  | decide +kernel

theorem ok_root_9_6_11_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r suffix14545 = some suffix14546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.l.r T4_6.l.r T5_11.l.r ([2967867932817460478] ++ tail) = some tail from by
      intro tail
      rfl) suffix14546
  | decide +kernel

theorem ok_root_9_6_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.l suffix14208 = some suffix14546 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.l suffix14209 = some suffix14546
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14406)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14313)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14242)
            · exact ok_root_9_6_11_b24_b0
            · exact ok_root_9_6_11_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14244)
            · exact ok_root_9_6_11_b24_b2
            · exact ok_root_9_6_11_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14278)
            · exact ok_root_9_6_11_b24_b4
            · exact ok_root_9_6_11_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14312)
            · exact ok_root_9_6_11_b24_b6
            · exact ok_root_9_6_11_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14340)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14337)
            · exact ok_root_9_6_11_b24_b8
            · exact ok_root_9_6_11_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14339)
            · exact ok_root_9_6_11_b24_b10
            · exact ok_root_9_6_11_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14373)
            · exact ok_root_9_6_11_b24_b12
            · exact ok_root_9_6_11_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14405)
            · exact ok_root_9_6_11_b24_b14
            · exact ok_root_9_6_11_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14431)
            · exact ok_root_9_6_11_b24_b16
            · exact ok_root_9_6_11_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14433)
            · exact ok_root_9_6_11_b24_b18
            · exact ok_root_9_6_11_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14467)
            · exact ok_root_9_6_11_b24_b20
            · exact ok_root_9_6_11_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14497)
            · exact ok_root_9_6_11_b24_b22
            · exact ok_root_9_6_11_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14499)
            · exact ok_root_9_6_11_b24_b24
            · exact ok_root_9_6_11_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14501)
            · exact ok_root_9_6_11_b24_b26
            · exact ok_root_9_6_11_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14531)
            · exact ok_root_9_6_11_b24_b28
            · exact ok_root_9_6_11_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14545)
            · exact ok_root_9_6_11_b24_b30
            · exact ok_root_9_6_11_b24_b31

theorem ok_root_9_6_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.r suffix14546 = some suffix14553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.l T5_11.r ([0, 3211063442490647714, 3512803591593305610, 2607245540255918114, 3548588145594959290, 4170330497774237418, 3148012579253758154] ++ tail) = some tail from by
      intro tail
      rfl) suffix14553
  | decide +kernel

theorem ok_root_9_6_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.l suffix14553 = some suffix14554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.l ([2066769603830460158] ++ tail) = some tail from by
      intro tail
      rfl) suffix14554
  | decide +kernel

theorem ok_root_9_6_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.r suffix14554 = some suffix14555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.l.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.l T4_6.r T5_11.r ([2760491071835598030] ++ tail) = some tail from by
      intro tail
      rfl) suffix14555
  | decide +kernel

theorem ok_root_9_6_11_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l suffix14556 = some suffix14589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l ([0, 691, 691, 283, 691, 691, 691, 691, 691, 283, 691, 283, 283, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 283, 283, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14589
  | decide +kernel

theorem ok_root_9_6_11_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r suffix14589 = some suffix14621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r ([0, 691, 691, 691, 17, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14621
  | decide +kernel

theorem ok_root_9_6_11_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l suffix14621 = some suffix14654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l ([0, 691, 691, 179189847343233554, 521894538839586938, 691, 691, 80101911063165434, 17, 283, 283, 214668657140013930, 449405593141074386, 691, 691, 70571061317360498, 305308005916735946, 691, 691, 1171, 567335318089365562, 691, 691, 1171, 432227363745429538, 283, 283, 1171, 395661464431475234, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14654
  | decide +kernel

theorem ok_root_9_6_11_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r suffix14654 = some suffix14675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r ([0, 17, 17, 691, 691, 17, 13, 691, 17, 17, 691, 17, 1166428786816415378, 691, 17, 691, 1977076990233220402, 837638930303023082, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14675
  | decide +kernel

theorem ok_root_9_6_11_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l suffix14675 = some suffix14708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14708
  | decide +kernel

theorem ok_root_9_6_11_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r suffix14708 = some suffix14730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14730
  | decide +kernel

theorem ok_root_9_6_11_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l suffix14730 = some suffix14731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l ([752097910443862898] ++ tail) = some tail from by
      intro tail
      rfl) suffix14731
  | decide +kernel

theorem ok_root_9_6_11_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r suffix14731 = some suffix14739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r ([0, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14739
  | decide +kernel

theorem ok_root_9_6_11_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l suffix14739 = some suffix14772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l ([0, 691, 691, 283, 283, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 283, 283, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14772
  | decide +kernel

theorem ok_root_9_6_11_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r suffix14772 = some suffix14805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 13, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14805
  | decide +kernel

theorem ok_root_9_6_11_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l suffix14805 = some suffix14806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l ([1408518558523371518] ++ tail) = some tail from by
      intro tail
      rfl) suffix14806
  | decide +kernel

theorem ok_root_9_6_11_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r suffix14806 = some suffix14807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r ([2138866781494230230] ++ tail) = some tail from by
      intro tail
      rfl) suffix14807
  | decide +kernel

theorem ok_root_9_6_11_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l suffix14807 = some suffix14827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14827
  | decide +kernel

theorem ok_root_9_6_11_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r suffix14827 = some suffix14828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r ([3445249358030428098] ++ tail) = some tail from by
      intro tail
      rfl) suffix14828
  | decide +kernel

theorem ok_root_9_6_11_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l suffix14828 = some suffix14829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l ([495158506673389566] ++ tail) = some tail from by
      intro tail
      rfl) suffix14829
  | decide +kernel

theorem ok_root_9_6_11_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r suffix14829 = some suffix14830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.l.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.l T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r ([1841360925733808570] ++ tail) = some tail from by
      intro tail
      rfl) suffix14830
  | decide +kernel

theorem ok_root_9_6_11_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l suffix14830 = some suffix14863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.l ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14863
  | decide +kernel

theorem ok_root_9_6_11_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r suffix14863 = some suffix14864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.l T5_11.l.r ([3373193510303287586] ++ tail) = some tail from by
      intro tail
      rfl) suffix14864
  | decide +kernel

theorem ok_root_9_6_11_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l suffix14864 = some suffix14865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.l ([1634394653712027646] ++ tail) = some tail from by
      intro tail
      rfl) suffix14865
  | decide +kernel

theorem ok_root_9_6_11_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r suffix14865 = some suffix14866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.l T4_6.l.r T5_11.l.r ([2454458696526465962] ++ tail) = some tail from by
      intro tail
      rfl) suffix14866
  | decide +kernel

theorem ok_root_9_6_11_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l suffix14866 = some suffix14867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.l ([1931483684695710302] ++ tail) = some tail from by
      intro tail
      rfl) suffix14867
  | decide +kernel

theorem ok_root_9_6_11_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r suffix14867 = some suffix14868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.l T5_11.l.r ([2594071114951284690] ++ tail) = some tail from by
      intro tail
      rfl) suffix14868
  | decide +kernel

theorem ok_root_9_6_11_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l suffix14868 = some suffix14869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.l ([1085364887729094078] ++ tail) = some tail from by
      intro tail
      rfl) suffix14869
  | decide +kernel

theorem ok_root_9_6_11_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r suffix14869 = some suffix14870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.l.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.l T3_9.r.r T4_6.l.r T5_11.l.r ([1954559542420302330] ++ tail) = some tail from by
      intro tail
      rfl) suffix14870
  | decide +kernel

theorem ok_root_9_6_11_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l suffix14870 = some suffix14902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.l ([0, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14902
  | decide +kernel

theorem ok_root_9_6_11_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r suffix14902 = some suffix14903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.l T5_11.l.r ([3912947299466091622] ++ tail) = some tail from by
      intro tail
      rfl) suffix14903
  | decide +kernel

theorem ok_root_9_6_11_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l suffix14903 = some suffix14925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.l ([0, 691, 283, 348650746670030790, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 691, 872423183698391038, 691, 691, 691, 691, 691, 691] ++ tail) = some tail from by
      intro tail
      rfl) suffix14925
  | decide +kernel

theorem ok_root_9_6_11_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r suffix14925 = some suffix14926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.l T4_6.l.r T5_11.l.r ([2760702685518990446] ++ tail) = some tail from by
      intro tail
      rfl) suffix14926
  | decide +kernel

theorem ok_root_9_6_11_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l suffix14926 = some suffix14927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.l ([2205353816826584174] ++ tail) = some tail from by
      intro tail
      rfl) suffix14927
  | decide +kernel

theorem ok_root_9_6_11_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r suffix14927 = some suffix14928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.l T5_11.l.r ([2908759490973145666] ++ tail) = some tail from by
      intro tail
      rfl) suffix14928
  | decide +kernel

theorem ok_root_9_6_11_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l suffix14928 = some suffix14929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.l ([1867561295893716990] ++ tail) = some tail from by
      intro tail
      rfl) suffix14929
  | decide +kernel

theorem ok_root_9_6_11_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r suffix14929 = some suffix14930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.r.r.v).add T2_6.r.r.v).add T3_9.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_7.r.r T2_6.r.r T3_9.r.r T4_6.l.r T5_11.l.r ([2643609430755318706] ++ tail) = some tail from by
      intro tail
      rfl) suffix14930
  | decide +kernel

theorem ok_root_9_6_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.l suffix14555 = some suffix14930 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.l suffix14556 = some suffix14930
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14830)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14739)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14589)
            · exact ok_root_9_6_11_b28_b0
            · exact ok_root_9_6_11_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14654)
            · exact ok_root_9_6_11_b28_b2
            · exact ok_root_9_6_11_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14708)
            · exact ok_root_9_6_11_b28_b4
            · exact ok_root_9_6_11_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14731)
            · exact ok_root_9_6_11_b28_b6
            · exact ok_root_9_6_11_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14772)
            · exact ok_root_9_6_11_b28_b8
            · exact ok_root_9_6_11_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14806)
            · exact ok_root_9_6_11_b28_b10
            · exact ok_root_9_6_11_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14827)
            · exact ok_root_9_6_11_b28_b12
            · exact ok_root_9_6_11_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14829)
            · exact ok_root_9_6_11_b28_b14
            · exact ok_root_9_6_11_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14870)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14866)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14863)
            · exact ok_root_9_6_11_b28_b16
            · exact ok_root_9_6_11_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14865)
            · exact ok_root_9_6_11_b28_b18
            · exact ok_root_9_6_11_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14867)
            · exact ok_root_9_6_11_b28_b20
            · exact ok_root_9_6_11_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14869)
            · exact ok_root_9_6_11_b28_b22
            · exact ok_root_9_6_11_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14926)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14902)
            · exact ok_root_9_6_11_b28_b24
            · exact ok_root_9_6_11_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14925)
            · exact ok_root_9_6_11_b28_b26
            · exact ok_root_9_6_11_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14927)
            · exact ok_root_9_6_11_b28_b28
            · exact ok_root_9_6_11_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14929)
            · exact ok_root_9_6_11_b28_b30
            · exact ok_root_9_6_11_b28_b31

theorem ok_root_9_6_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.r suffix14930 = some suffix14947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.l.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.l T5_11.r ([0, 3139005934704182282, 2337364646973761082, 17, 17, 3463264150654690682, 2481259100125218738, 3454257106353988842, 2382320646071314218, 3701956943923111114, 2796732774569092810, 3728978628014142506, 2706660876896593466, 4215366657684059746, 3057940733104023634, 4278417190350312914, 3003897688301742026] ++ tail) = some tail from by
      intro tail
      rfl) suffix14947
  | decide +kernel

theorem ok_root_9_6_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.l suffix14947 = some suffix14948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.l.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.l ([1211464147898543758] ++ tail) = some tail from by
      intro tail
      rfl) suffix14948
  | decide +kernel

theorem ok_root_9_6_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.r suffix14948 = some suffix14949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_6.r.v).add T3_9.r.v).add T4_6.r.v).add T5_11.r.v) T1_7.r T2_6.r T3_9.r T4_6.r T5_11.r ([2328356657544866802] ++ tail) = some tail from by
      intro tail
      rfl) suffix14949
  | decide +kernel

theorem ok_root_9_6_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_9.v).add T4_6.v).add T5_11.v) T1_7 T2_6 T3_9 T4_6 T5_11 suffix13581 = some suffix14949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_6 T3_9 T4_6 T5_11 suffix13582 = some suffix14949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13663)
            · exact ok_root_9_6_11_b0
            · exact ok_root_9_6_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13665)
            · exact ok_root_9_6_11_b2
            · exact ok_root_9_6_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13705)
            · exact ok_root_9_6_11_b4
            · exact ok_root_9_6_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13707)
            · exact ok_root_9_6_11_b6
            · exact ok_root_9_6_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13841)
            · exact ok_root_9_6_11_b8
            · exact ok_root_9_6_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13845)
            · exact ok_root_9_6_11_b10
            · exact ok_root_9_6_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13942)
            · exact ok_root_9_6_11_b12
            · exact ok_root_9_6_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13948)
            · exact ok_root_9_6_11_b14
            · exact ok_root_9_6_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14077)
            · exact ok_root_9_6_11_b16
            · exact ok_root_9_6_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14079)
            · exact ok_root_9_6_11_b18
            · exact ok_root_9_6_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14206)
            · exact ok_root_9_6_11_b20
            · exact ok_root_9_6_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14208)
            · exact ok_root_9_6_11_b22
            · exact ok_root_9_6_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14546)
            · exact ok_root_9_6_11_b24
            · exact ok_root_9_6_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14554)
            · exact ok_root_9_6_11_b26
            · exact ok_root_9_6_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14930)
            · exact ok_root_9_6_11_b28
            · exact ok_root_9_6_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14948)
            · exact ok_root_9_6_11_b30
            · exact ok_root_9_6_11_b31

theorem ok_root_9_6 : run_root_9 T4_6 suffix11958 = some suffix14949 := by
  have h12 : allH [] run_root_9_6 suffix14949 = some suffix14949 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

theorem ok_root_9_7 : run_root_9 T4_7 suffix14949 = some suffix14951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14951
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix14951 = some suffix14951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14951
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix14951 = some suffix14951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14951
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix14951 = some suffix14952 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14952
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix14952 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([21, 0, 21, 0, 6951982253058242, 0, 6635704703752354, 6433454618368282, 21, 0, 21, 21, 6046710697957002, 21, 21, 0, 6213681519368146, 5817951839565898, 5549868981982922, 17, 6644552344754282, 6407126468851954, 6134594083813290, 5628947617790002, 6811442467137810, 0, 6222485967378658, 0, 941260068298464162, 4802243126844910] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix5658 = some suffix14982 := by
  have h12 : allH [] run_root_9 suffix14982 = some suffix14982 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add v.v) T1_7 T2_6 T3_10 v L5

noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_0.v).add v.v) T1_7 T2_6 T3_10 T4_0 v

theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix14982 = some suffix14982 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14982
  | decide +kernel

theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix14982 = some suffix14983 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_6 ([7356174082934970] ++ tail) = some tail from by
      intro tail
      rfl) suffix14983
  | decide +kernel

theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix14983 = some suffix14984 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14984
  | decide +kernel

theorem ok_root_10_0_8 : run_root_10_0 T5_8 suffix14984 = some suffix15176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_8 ([0, 0, 2432443720086053938, 2423797134874629642, 2018349705281677298, 0, 1215979964599375138, 17, 2846299587543336290, 2990396933939324602, 2612094496856188746, 2837274288893937698, 580972803720676898, 1495202840596653946, 3008719316348585810, 0, 2648123886404920326, 17, 3841955066400793858, 3850821502397465914, 17, 2612094969110078642, 17, 3769862193501537682, 3787744616256030154, 2756210225980646578, 2837274873118623042, 911, 911, 4148305273918797178, 4130150120741193122, 2693159685160191346, 2801245938660697586, 4112320191076890290, 4148199402974967538, 4067214006447764978, 4067073251779642906, 3499303631836227354, 598986764202092522, 1504209717812635826, 2684407023022614794, 3044439648573508042, 0, 3977876418947708378, 4014388906190444506, 3924087854765971738, 0, 4184685536701191874, 4301365556022179714, 4608748999216879586, 4608476208630741098, 3941411708518299722, 4085139718177519866, 9, 4608361481606961554, 4356301546099579050, 0, 407, 407, 4499849541097076122, 4454690399521183154, 407, 407, 4608467777626814122, 4608344615186658994, 407, 407, 4445779871390266882, 4409627929069106714, 407, 407, 4608432494504048378, 4608318128156915458, 911, 911, 4608243631990970026, 4608102877356398266, 407, 407, 5, 4608626016905467802, 407, 407, 4608181956310947578, 4608049989179463434, 407, 407, 4608696316930111434, 4608599534170699738, 4607680854037387250, 4383947386808965426, 4608872032472431034, 4608538124753115306, 4311032045632494082, 4526791179454593730, 4391455037675985186, 4419870278700505610, 4608766135909816994, 4608441058618079642, 626843110979431386, 2071662438056004694, 2766812352908106766, 0, 3941648786417588946, 4184473498460601210, 4455766799534791378, 4608642664374590306, 1024070797464968098, 0, 4987272116643842, 1094382731370383682, 1199316118498450278, 0, 2945361324505900498, 911, 911, 911, 4535799284947678842, 4526642526341887658, 2837274753060423346, 2999404150507865914, 1486745642217774722, 911, 4436544059616139034, 3517318030362032314, 911, 911, 3368699010764216730, 1460286899385016046, 1797621378636259326, 4120808910469068994, 1112396687678515818, 2837942646335675226, 3481297247986449550, 3796540692097513946, 445864874512026838, 5, 1586511228795100886, 3500384700394904934, 3422813098870840242, 0, 5, 5, 0, 4023615843983169994, 0, 911, 911, 5, 4608450219649357754, 911, 911, 5, 911, 911, 5, 4608406140450355202, 5, 407, 5, 4608845773017454730, 911, 911, 5, 911, 5, 911, 5, 911, 5, 4455222536833079626, 5, 4330009709688920674, 5, 3996435607550171826, 4329358636078865282, 4464057911835892274, 5, 4392963038374796042, 5, 5, 5, 5, 4086674652435323810, 5, 5, 3644927005486488226, 348257814034545910, 1846596875101642494, 2695194958054300562, 1266797550204235774, 3536629199253019594] ++ tail) = some tail from by
      intro tail
      rfl) suffix15176
  | decide +kernel

theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix15176 = some suffix15285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_9 ([0, 0, 17, 3314655780423690530, 17, 3152525936207497754, 0, 4373000825900976194, 17, 4608190249683261674, 4607908697372203370, 4156827790375848346, 4608066726566459914, 3454267819570514514, 4607363631612197562, 4607267368912640138, 17, 4608616842653882922, 4608361670015204002, 4608243378327714058, 4607926658849626482, 4607460028235389802, 4553144145065901010, 4454083142684973490, 4608510946099665666, 4608260171507497842, 4608137516099664378, 0, 17, 4608154884444486426, 3913634419018029698, 17, 3913633195329773006, 0, 1900526467417491946, 0, 3116497792183011066, 17, 911, 2940858216710512046, 4508469789568202450, 17, 17, 2332872121581924134, 4607513311541074194, 17, 3562353854593984834, 3589375331889580466, 911, 2832802916590022654, 4607997392800061450, 4607839037355972674, 2180211593211142142, 2508793822449750014, 4607918099197737066, 3805547752873733074, 3895620046655781186, 3580367548678388830, 17, 17, 1873504938070289582, 2198398000370778110, 4607346377809493750, 4571309215154445074, 4166169326417616686, 4354986130106974046, 3508310571862314118, 3422742445909248818, 0, 3337359436262940278, 4608058470875692026, 4607918176280435162, 4607566280961522266, 4581973536679140114, 4608775120390167434, 4599618808825518602, 4608353251862239850, 4608163715156655206, 4607864587738881230, 4607741949678664394, 17, 4608898051174603706, 4608678054301301782, 4608537763808066226, 4608269405644954386, 4374755529138904026, 4608625844187946174, 4455371966957755018, 4608137983672097570, 4339096047709068114, 4591103855080512542, 5, 4590699535839271690, 4401627258565958798, 4608467171193027926, 4491259747516816178, 4607988179709148098, 4402066977183505362, 4609029992205057166, 5, 4608634503366228866, 4323461858697145970, 4301348418288098374, 4102785439810608158, 2864295688526990654, 4283368092081331982, 4382007478755090102, 4282990517286870454, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix15285
  | decide +kernel

theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix15285 = some suffix15287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_10 ([0, 4607240699569729070] ++ tail) = some tail from by
      intro tail
      rfl) suffix15287
  | decide +kernel

theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix15287 = some suffix15287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15287
  | decide +kernel

theorem ok_root_10_0 : run_root_10 T4_0 suffix14982 = some suffix15287 := by
  have h12 : allH [] run_root_10_0 suffix15287 = some suffix15287 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
