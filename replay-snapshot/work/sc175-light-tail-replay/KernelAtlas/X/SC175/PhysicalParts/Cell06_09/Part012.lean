import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_10.r suffix13108 = some suffix13110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.l T5_10.r ([0, 1442152912297050110] ++ tail) = some tail from by
      intro tail
      rfl) suffix13110
  | decide +kernel

theorem ok_root_9_2_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.l suffix13110 = some suffix13110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13110
  | decide +kernel

theorem ok_root_9_2_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.r suffix13110 = some suffix13111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_9.r T4_2.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13111
  | decide +kernel

theorem ok_root_9_2_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_2.v).add T5_10.v) T1_6 T2_9 T3_9 T4_2 T5_10 suffix12679 = some suffix13111 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_9 T3_9 T4_2 T5_10 suffix12680 = some suffix13111
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12680)
            · exact ok_root_9_2_10_b0
            · exact ok_root_9_2_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
            · exact ok_root_9_2_10_b2
            · exact ok_root_9_2_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b4
            · exact ok_root_9_2_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b6
            · exact ok_root_9_2_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12719)
            · exact ok_root_9_2_10_b8
            · exact ok_root_9_2_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12758)
            · exact ok_root_9_2_10_b10
            · exact ok_root_9_2_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
            · exact ok_root_9_2_10_b12
            · exact ok_root_9_2_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12759)
            · exact ok_root_9_2_10_b14
            · exact ok_root_9_2_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12760)
            · exact ok_root_9_2_10_b16
            · exact ok_root_9_2_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12906)
            · exact ok_root_9_2_10_b18
            · exact ok_root_9_2_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12919)
            · exact ok_root_9_2_10_b20
            · exact ok_root_9_2_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
            · exact ok_root_9_2_10_b22
            · exact ok_root_9_2_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12920)
            · exact ok_root_9_2_10_b24
            · exact ok_root_9_2_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13076)
            · exact ok_root_9_2_10_b26
            · exact ok_root_9_2_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13108)
            · exact ok_root_9_2_10_b28
            · exact ok_root_9_2_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13110)
            · exact ok_root_9_2_10_b30
            · exact ok_root_9_2_10_b31

theorem ok_root_9_2_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.l suffix13112 = some suffix13229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.l ([0, 0, 2813866188431138822, 3380901505722798438, 1379, 1379, 2021576659620110342, 2660867238443606022, 2768499917213364998, 2255490856358682630, 2886011408333348870, 0, 3637070122624111278, 3399056710746144774, 843, 923, 923, 3763065358864503662, 3546558325106783730, 3592130884174397678, 3510986925327418294, 0, 923, 1379, 2849842372142497798, 3417035856008954014, 1379, 3353853519746474470, 923, 1163, 2111569349966921734, 1379, 843, 1379, 1379, 1379, 843, 843, 843, 923, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 0, 3699988575626163234, 3565302799630668374, 1163, 1163, 1163, 1163, 1379, 1379, 1379, 3493139652359009150, 923, 1163, 3718055750777623486, 3744971795282998370, 3816580788308448866, 3663942186471380106, 13, 923, 1163, 923, 1163, 1379, 1163, 1379, 1379, 0, 2633766716418883590, 3102008586355269638, 2147589514042777606, 2687836162753978374, 2174584809385295878, 2579767604409540614, 2093669300725301254, 2705955873962254342, 923, 3453117429707628566, 2687757152602570758, 3092975058976112646, 843, 3389961481732596030, 3147097196078981126, 843, 923, 2246598337134247942, 2723821022291001350, 843, 843, 2201676544149962758, 2741931971749191686, 3218701550527373878, 0, 843, 843, 843, 843, 0, 1379, 1379, 1379, 1379, 0, 843, 843, 2993257686175008138] ++ tail) = some tail from by
      intro tail
      rfl) suffix13229
  | decide +kernel

theorem ok_root_9_2_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.r suffix13229 = some suffix13233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.l T5_11.r ([0, 3290196193697846818, 3290539241761682474, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13233
  | decide +kernel

theorem ok_root_9_2_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.l suffix13233 = some suffix13236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.l ([0, 2696562218037747718, 3182994077556277254] ++ tail) = some tail from by
      intro tail
      rfl) suffix13236
  | decide +kernel

theorem ok_root_9_2_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.r suffix13236 = some suffix13237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.l T4_2.r T5_11.r ([3065420833169728986] ++ tail) = some tail from by
      intro tail
      rfl) suffix13237
  | decide +kernel

theorem ok_root_9_2_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.l suffix13237 = some suffix13238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix13238
  | decide +kernel

theorem ok_root_9_2_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.r suffix13238 = some suffix13238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13238
  | decide +kernel

theorem ok_root_9_2_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.l suffix13238 = some suffix13238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13238
  | decide +kernel

theorem ok_root_9_2_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.r suffix13238 = some suffix13238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.l T3_9.r T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13238
  | decide +kernel

theorem ok_root_9_2_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13239 = some suffix13253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l ([0, 21, 1379, 1163, 1211290028191858694, 1379, 1379, 1379, 1379, 1163, 369293627254448438, 1089824762434805766, 1379, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13253
  | decide +kernel

theorem ok_root_9_2_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13253 = some suffix13254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r ([174523869321753614] ++ tail) = some tail from by
      intro tail
      rfl) suffix13254
  | decide +kernel

theorem ok_root_9_2_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13254 = some suffix13255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l ([1193196189858684934] ++ tail) = some tail from by
      intro tail
      rfl) suffix13255
  | decide +kernel

theorem ok_root_9_2_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13255 = some suffix13256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r ([2003711240432132102] ++ tail) = some tail from by
      intro tail
      rfl) suffix13256
  | decide +kernel

theorem ok_root_9_2_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13256 = some suffix13257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l ([8572998871508546] ++ tail) = some tail from by
      intro tail
      rfl) suffix13257
  | decide +kernel

theorem ok_root_9_2_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13257 = some suffix13258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r ([1381897007499605530] ++ tail) = some tail from by
      intro tail
      rfl) suffix13258
  | decide +kernel

theorem ok_root_9_2_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13258 = some suffix13258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13258
  | decide +kernel

theorem ok_root_9_2_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13258 = some suffix13258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13258
  | decide +kernel

theorem ok_root_9_2_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13258 = some suffix13259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l ([8275528735606330] ++ tail) = some tail from by
      intro tail
      rfl) suffix13259
  | decide +kernel

theorem ok_root_9_2_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13259 = some suffix13260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r ([8951985984824410] ++ tail) = some tail from by
      intro tail
      rfl) suffix13260
  | decide +kernel

theorem ok_root_9_2_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13260 = some suffix13261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l ([90070243931087382] ++ tail) = some tail from by
      intro tail
      rfl) suffix13261
  | decide +kernel

theorem ok_root_9_2_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13261 = some suffix13262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r ([891710066785460494] ++ tail) = some tail from by
      intro tail
      rfl) suffix13262
  | decide +kernel

theorem ok_root_9_2_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix13262 = some suffix13262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13262
  | decide +kernel

theorem ok_root_9_2_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix13262 = some suffix13263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r ([8555655068092322] ++ tail) = some tail from by
      intro tail
      rfl) suffix13263
  | decide +kernel

theorem ok_root_9_2_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix13263 = some suffix13263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13263
  | decide +kernel

theorem ok_root_9_2_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix13263 = some suffix13263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.l T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13263
  | decide +kernel

theorem ok_root_9_2_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13263 = some suffix13296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.l ([0, 1379, 1163, 1379, 1163, 1379, 1379, 1379, 1379, 1379, 1163, 45034780584899038, 1163, 1379, 1379, 1379, 1379, 843, 843, 843, 843, 843, 843, 843, 843, 843, 923, 843, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13296
  | decide +kernel

theorem ok_root_9_2_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13296 = some suffix13329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.l T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1379, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 923, 1163, 923, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 1163, 1163, 1163] ++ tail) = some tail from by
      intro tail
      rfl) suffix13329
  | decide +kernel

theorem ok_root_9_2_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13329 = some suffix13360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.l ([0, 1499362014531198982, 2156640607829794822, 1724427577870360582, 2192616739934543878, 1337408246886400006, 2093721956990885894, 2156693358668382214, 675538256054440030, 1445406745539723270, 1134738017300430854, 1706457125457887238, 549437423529980190, 1379, 1598502581407670278, 843, 923, 1670402017611710470, 2255649448101126150, 843, 843, 1553449053253443590, 2210727629338673158, 360277855538131230, 1292354812995092486, 900665400852615174, 1643441949507076102, 843, 843, 792605337953611926, 1517499369490186246] ++ tail) = some tail from by
      intro tail
      rfl) suffix13360
  | decide +kernel

theorem ok_root_9_2_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13360 = some suffix13393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.l T4_2.l.r T5_11.l.r ([0, 2714884054282895366, 1163, 2606797920949035014, 2975960719392604166, 1379, 3219084180670234806, 2624900082887376902, 3048097203440230406, 1163, 1163, 2192643076665647110, 2615813864748834822, 1379, 1379, 2156728465722720262, 2642931987675226118, 1163, 1163, 2741861731736641542, 3165058860862676998, 1379, 1379, 2768979854679801862, 3246176147287646238, 1163, 143, 2237678987073576966, 1163, 1379, 1163, 2201764346091044870, 2769006174214283270] ++ tail) = some tail from by
      intro tail
      rfl) suffix13393
  | decide +kernel

theorem ok_root_9_2_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13393 = some suffix13409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.l ([0, 1379, 1379, 1379, 1379, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13409
  | decide +kernel

theorem ok_root_9_2_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13409 = some suffix13432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.l T5_11.l.r ([0, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 843, 1379, 1379, 1379, 1379, 1163, 1379, 1163, 1379, 1379, 1379, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13432
  | decide +kernel

theorem ok_root_9_2_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13432 = some suffix13442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.l ([0, 1379, 843, 843, 2183837762642206726, 843, 843, 702542064189788470, 1382567156659953670, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13442
  | decide +kernel

theorem ok_root_9_2_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13442 = some suffix13460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.l T3_9.l.r T4_2.l.r T5_11.l.r ([0, 1379, 1379, 1379, 1379, 1379, 2814121103522766854, 3210024204857278798, 1379, 1379, 1379, 1379, 2165884842252738566, 2823163375446982662, 1379, 1379, 2148037243252563974, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13460
  | decide +kernel

theorem ok_root_9_2_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13460 = some suffix13485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.l ([0, 21, 1163, 8452219977053434, 1163, 1379, 21, 1379, 1163, 21, 7489510754294202, 1163, 8065457895093994, 1163, 1379, 1163, 1379, 1379, 21, 1163, 7876453325183010, 1163, 1379, 21, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13485
  | decide +kernel

theorem ok_root_9_2_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13485 = some suffix13518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.l T5_11.l.r ([0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1379, 1163, 1163, 143, 143, 143, 1163, 1163, 1163, 1163, 1163, 143, 143, 143, 1163, 1163, 1163, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix13518
  | decide +kernel

theorem ok_root_9_2_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13518 = some suffix13545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.l ([0, 45034982456496662, 621495077563310294, 531423360044495046, 1071757991244652550, 21, 477379837947830686, 918732326644621398, 21, 8953425858024118, 486387380850028830, 21, 8672199980774366, 324257837205950878, 279222094536290686, 855682172463280166, 8566517923296442, 1379, 153121266298425886, 747595712670126302, 8320527655941610, 8645785705542754, 8777804745528206, 252200488031220182, 21, 8522520060351810, 108085269882196606] ++ tail) = some tail from by
      intro tail
      rfl) suffix13545
  | decide +kernel

theorem ok_root_9_2_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13545 = some suffix13578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.l T4_2.l.r T5_11.l.r ([0, 1163, 1163, 1670472291707412486, 2174663836741697542, 1379, 1163, 1553528123417026566, 2138749200037371910, 522415945722978662, 1163, 972766786125742086, 1607492265643245574, 360286307598017078, 1035825409831862518, 846674749685932214, 1454536875356856326, 143, 143, 1589469114090962950, 143, 1163, 143, 1454528113740890118, 2156789888075251718, 143, 143, 143, 143, 54041833567507246, 143, 684545326342721862, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix13578
  | decide +kernel

theorem ok_root_9_2_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l suffix13578 = some suffix13585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.l ([0, 1379, 1379, 843, 1379, 1379, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13585
  | decide +kernel

theorem ok_root_9_2_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r suffix13585 = some suffix13607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.l T5_11.l.r ([0, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 1163, 1379, 1163, 1379, 1379, 1379, 1379, 1379, 1163, 1379, 1163, 1379, 1379, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13607
  | decide +kernel

theorem ok_root_9_2_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l suffix13607 = some suffix13608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.l ([8433481127528178] ++ tail) = some tail from by
      intro tail
      rfl) suffix13608
  | decide +kernel

theorem ok_root_9_2_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r suffix13608 = some suffix13630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_9.r.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.l.r T2_9.r.r T3_9.l.r T4_2.l.r T5_11.l.r ([0, 1379, 1379, 2093862501230919686, 21, 900717292161728990, 1379, 1379, 1319551911805304902, 1379, 1379, 1379, 1379, 1379, 1379, 1379, 567451667303215614, 1238487144148287678, 1379, 1379, 21, 1379] ++ tail) = some tail from by
      intro tail
      rfl) suffix13630
  | decide +kernel

theorem ok_root_9_2_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.l suffix13238 = some suffix13630 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.l suffix13239 = some suffix13630
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13253)
            · exact ok_root_9_2_11_b8_b0
            · exact ok_root_9_2_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13255)
            · exact ok_root_9_2_11_b8_b2
            · exact ok_root_9_2_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13257)
            · exact ok_root_9_2_11_b8_b4
            · exact ok_root_9_2_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13258)
            · exact ok_root_9_2_11_b8_b6
            · exact ok_root_9_2_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13259)
            · exact ok_root_9_2_11_b8_b8
            · exact ok_root_9_2_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13261)
            · exact ok_root_9_2_11_b8_b10
            · exact ok_root_9_2_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13262)
            · exact ok_root_9_2_11_b8_b12
            · exact ok_root_9_2_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13263)
            · exact ok_root_9_2_11_b8_b14
            · exact ok_root_9_2_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13460)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13393)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13296)
            · exact ok_root_9_2_11_b8_b16
            · exact ok_root_9_2_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13360)
            · exact ok_root_9_2_11_b8_b18
            · exact ok_root_9_2_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13409)
            · exact ok_root_9_2_11_b8_b20
            · exact ok_root_9_2_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13442)
            · exact ok_root_9_2_11_b8_b22
            · exact ok_root_9_2_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13485)
            · exact ok_root_9_2_11_b8_b24
            · exact ok_root_9_2_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13545)
            · exact ok_root_9_2_11_b8_b26
            · exact ok_root_9_2_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13585)
            · exact ok_root_9_2_11_b8_b28
            · exact ok_root_9_2_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13608)
            · exact ok_root_9_2_11_b8_b30
            · exact ok_root_9_2_11_b8_b31

theorem ok_root_9_2_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.r suffix13630 = some suffix13772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.l T5_11.r ([0, 2408576984515261302, 2643080825099382902, 2300063982954813122, 972773884085777278, 1877750362283004806, 1643810237908361310, 2301211873388122206, 711379632065419042, 1391563913902842774, 0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 1163, 1163, 1163, 1163, 3047344861078869522, 2930809823604888214, 3101651939976483838, 2596879345602664466, 2849001759738861554, 2732312790326683098, 13, 0, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 1163, 143, 1163, 143, 143, 1163, 1163, 143, 1163, 143, 143, 143, 143, 1163, 1163, 143, 143, 2318566571968034274, 0, 1163, 1163, 2597825845920120838, 2930951111389601798, 1163, 1163, 2624943925896855558, 143, 1163, 2129671829497888774, 17, 1163, 1163, 2075769148211814406, 2570953498328244230, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 2607025639046672990, 0, 1163, 2966227291622102514, 1379, 3029576754029171694, 8977287260145602, 1868083456177059538, 1175435799549190886, 2300692904008504126, 1163, 1163, 1163, 1163, 1379, 1379, 1379, 1379, 1163, 1163, 1163, 1163, 1379, 2155465008781810322, 1379, 1379, 2164964789505652882, 454753618767341006, 2417364281351779850] ++ tail) = some tail from by
      intro tail
      rfl) suffix13772
  | decide +kernel

theorem ok_root_9_2_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.l suffix13772 = some suffix13780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.l ([0, 1913385128065318918, 2516769883214323718, 1634416402529526142, 2445001607073841478, 765610180008071262, 1634557672057217030, 1274515335577092590] ++ tail) = some tail from by
      intro tail
      rfl) suffix13780
  | decide +kernel

theorem ok_root_9_2_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.r suffix13780 = some suffix13781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.l T4_2.r T5_11.r ([1968068883003089474] ++ tail) = some tail from by
      intro tail
      rfl) suffix13781
  | decide +kernel

theorem ok_root_9_2_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.l suffix13781 = some suffix13786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.l ([0, 1939274635621960314, 2191916019808159674, 7974498647592070, 99074853430192338] ++ tail) = some tail from by
      intro tail
      rfl) suffix13786
  | decide +kernel

theorem ok_root_9_2_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.r suffix13786 = some suffix13792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.l T5_11.r ([0, 2524645829813094778, 1354316857090247442, 2128663313879480818, 1786921906556545066, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix13792
  | decide +kernel

theorem ok_root_9_2_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.l suffix13792 = some suffix13793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.l ([1192622678337341866] ++ tail) = some tail from by
      intro tail
      rfl) suffix13793
  | decide +kernel

theorem ok_root_9_2_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.r suffix13793 = some suffix13794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.l T2_9.r T3_9.r T4_2.r T5_11.r ([1305159893063824658] ++ tail) = some tail from by
      intro tail
      rfl) suffix13794
  | decide +kernel

theorem ok_root_9_2_11_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.l suffix13795 = some suffix13813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.l ([0, 4176560895493952858, 843, 843, 843, 923, 843, 843, 843, 17, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13813
  | decide +kernel

theorem ok_root_9_2_11_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.r suffix13813 = some suffix13814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.l T5_11.l.r ([3933111428758837258] ++ tail) = some tail from by
      intro tail
      rfl) suffix13814
  | decide +kernel

theorem ok_root_9_2_11_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.l suffix13814 = some suffix13831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.l ([0, 923, 3790104548898607902, 3416983320232943622, 3610470737576435982, 843, 3726992581447406574, 4311536943020315978, 3997103006266933878, 843, 923, 3925203742142357942, 3844121356215046910, 843, 843, 3808048579162669798, 3772028577804936126] ++ tail) = some tail from by
      intro tail
      rfl) suffix13831
  | decide +kernel

theorem ok_root_9_2_11_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.r suffix13831 = some suffix13832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.l T4_2.l.r T5_11.l.r ([3789603171562579410] ++ tail) = some tail from by
      intro tail
      rfl) suffix13832
  | decide +kernel

theorem ok_root_9_2_11_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.l suffix13832 = some suffix13833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.l ([3887288182645828250] ++ tail) = some tail from by
      intro tail
      rfl) suffix13833
  | decide +kernel

theorem ok_root_9_2_11_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.r suffix13833 = some suffix13834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.l T5_11.l.r ([3671955427055044946] ++ tail) = some tail from by
      intro tail
      rfl) suffix13834
  | decide +kernel

theorem ok_root_9_2_11_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.l suffix13834 = some suffix13835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.l ([3708098574088103850] ++ tail) = some tail from by
      intro tail
      rfl) suffix13835
  | decide +kernel

theorem ok_root_9_2_11_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.r suffix13835 = some suffix13836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.l T3_9.l.r T4_2.l.r T5_11.l.r ([3555389602643257250] ++ tail) = some tail from by
      intro tail
      rfl) suffix13836
  | decide +kernel

theorem ok_root_9_2_11_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.l suffix13836 = some suffix13869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.l ([0, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13869
  | decide +kernel

theorem ok_root_9_2_11_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.r suffix13869 = some suffix13902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.l T5_11.l.r ([0, 923, 4068465707706742602, 923, 3888743935454287274, 843, 4005388924694738874, 843, 3843672754816816698, 843, 923, 843, 923, 843, 1163, 843, 3789691131956327946, 843, 923, 843, 923, 843, 4239083523739851090, 843, 4032410522484094882, 843, 923, 843, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13902
  | decide +kernel

theorem ok_root_9_2_11_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.l suffix13902 = some suffix13935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.l ([0, 843, 843, 2984818514166398982, 3475609073975410694, 843, 843, 843, 3426016667122835694, 843, 843, 843, 923, 843, 843, 843, 843, 843, 843, 843, 923, 843, 843, 843, 843, 843, 843, 843, 599, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix13935
  | decide +kernel

theorem ok_root_9_2_11_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.r suffix13935 = some suffix13968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_9.l.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_6.r.l T2_9.l.r T3_9.l.l T4_2.l.r T5_11.l.r ([0, 923, 3745006979697013802, 3583405159212921254, 3619240441958978246, 3672993366275077170, 13, 3529309187092726382, 13, 923, 3691086929571533726, 3462089444523171942, 3556357173094175222, 843, 3636990957459723346, 3398959884839797102, 3511259604127310526, 923, 3906767130090321298, 3763109339354739550, 3745024571916596242, 843, 3852706342392534546, 3700032556284015622, 3699962187363751066, 843, 923, 599, 599, 843, 843, 843, 3655022948197159986] ++ tail) = some tail from by
      intro tail
      rfl) suffix13968
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
