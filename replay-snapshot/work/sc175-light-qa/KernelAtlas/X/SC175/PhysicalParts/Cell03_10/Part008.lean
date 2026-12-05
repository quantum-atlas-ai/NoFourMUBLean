import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_1_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l suffix9843 = some suffix9843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9843
  | decide +kernel

theorem ok_root_9_1_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r suffix9843 = some suffix9844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9844
  | decide +kernel

theorem ok_root_9_1_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l suffix9844 = some suffix9845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.l.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.l ([8161279993523206] ++ tail) = some tail from by
      intro tail
      rfl) suffix9845
  | decide +kernel

theorem ok_root_9_1_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r suffix9845 = some suffix9846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.r.v).add T2_10.r.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_2.r.r.v) T1_3.r.r T2_10.r.r T3_9.l.r T4_1.r.r T5_2.r.r ([7717327016323730] ++ tail) = some tail from by
      intro tail
      rfl) suffix9846
  | decide +kernel

theorem ok_root_9_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.l T4_1.r T5_2.r suffix9520 = some suffix9846 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.r T2_10.r T3_9.l T4_1.r T5_2.r suffix9521 = some suffix9846
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9718)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9621)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9522)
            · exact ok_root_9_1_2_b27_b0
            · exact ok_root_9_1_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9588)
            · exact ok_root_9_1_2_b27_b2
            · exact ok_root_9_1_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9622)
            · exact ok_root_9_1_2_b27_b4
            · exact ok_root_9_1_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
            · exact ok_root_9_1_2_b27_b6
            · exact ok_root_9_1_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9720)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9719)
            · exact ok_root_9_1_2_b27_b8
            · exact ok_root_9_1_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9721)
            · exact ok_root_9_1_2_b27_b10
            · exact ok_root_9_1_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_9_1_2_b27_b12
            · exact ok_root_9_1_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
            · exact ok_root_9_1_2_b27_b14
            · exact ok_root_9_1_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
            · exact ok_root_9_1_2_b27_b16
            · exact ok_root_9_1_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_9_1_2_b27_b18
            · exact ok_root_9_1_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9806)
            · exact ok_root_9_1_2_b27_b20
            · exact ok_root_9_1_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
            · exact ok_root_9_1_2_b27_b22
            · exact ok_root_9_1_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
            · exact ok_root_9_1_2_b27_b24
            · exact ok_root_9_1_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
            · exact ok_root_9_1_2_b27_b26
            · exact ok_root_9_1_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_9_1_2_b27_b28
            · exact ok_root_9_1_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_9_1_2_b27_b30
            · exact ok_root_9_1_2_b27_b31

theorem ok_root_9_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.l suffix9846 = some suffix9846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9846
  | decide +kernel

theorem ok_root_9_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.r suffix9846 = some suffix9847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.l.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.l T5_2.r ([6740876338793010] ++ tail) = some tail from by
      intro tail
      rfl) suffix9847
  | decide +kernel

theorem ok_root_9_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.l suffix9847 = some suffix9848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.l.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.l ([7812822355266218] ++ tail) = some tail from by
      intro tail
      rfl) suffix9848
  | decide +kernel

theorem ok_root_9_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.r suffix9848 = some suffix9945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_9.r.v).add T4_1.r.v).add T5_2.r.v) T1_3.r T2_10.r T3_9.r T4_1.r T5_2.r ([0, 21, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 8036444168019582, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 21, 0, 491, 491, 491, 491, 491, 491, 491, 491, 21, 8424664592772662, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 21, 21, 0, 21, 491, 491, 491, 491, 491, 491, 491, 491, 491, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9945
  | decide +kernel

theorem ok_root_9_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_9.v).add T4_1.v).add T5_2.v) T1_3 T2_10 T3_9 T4_1 T5_2 suffix5530 = some suffix9945 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_9 T4_1 T5_2 suffix5531 = some suffix9945
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8538)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5626)
            · exact ok_root_9_1_2_b0
            · exact ok_root_9_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6459)
            · exact ok_root_9_1_2_b2
            · exact ok_root_9_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_9_1_2_b4
            · exact ok_root_9_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
            · exact ok_root_9_1_2_b6
            · exact ok_root_9_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_9_1_2_b8
            · exact ok_root_9_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7853)
            · exact ok_root_9_1_2_b10
            · exact ok_root_9_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
            · exact ok_root_9_1_2_b12
            · exact ok_root_9_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8430)
            · exact ok_root_9_1_2_b14
            · exact ok_root_9_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8542)
            · exact ok_root_9_1_2_b16
            · exact ok_root_9_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
            · exact ok_root_9_1_2_b18
            · exact ok_root_9_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9346)
            · exact ok_root_9_1_2_b20
            · exact ok_root_9_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_9_1_2_b22
            · exact ok_root_9_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
            · exact ok_root_9_1_2_b24
            · exact ok_root_9_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_9_1_2_b26
            · exact ok_root_9_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9847)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
            · exact ok_root_9_1_2_b28
            · exact ok_root_9_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9848)
            · exact ok_root_9_1_2_b30
            · exact ok_root_9_1_2_b31

theorem ok_root_9_1_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.l suffix9946 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.l ([0, 2386915365178557986, 17, 1630311215716870250, 2022124383347775842, 2558052318488372914, 17, 1954569921092307170, 17, 1549246414275380322, 1387116638694639082, 527070688560736082, 851189090210334234, 1783433715123684634, 346785897409022026, 662037631070906250, 1603289575393248866] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_9_1_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.r suffix9963 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_9_1_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l suffix9964 = some suffix9965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l ([3134512457131599074] ++ tail) = some tail from by
      intro tail
      rfl) suffix9965
  | decide +kernel

theorem ok_root_9_1_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r suffix9965 = some suffix9965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9965
  | decide +kernel

theorem ok_root_9_1_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l suffix9965 = some suffix9966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l ([3986228566971180038] ++ tail) = some tail from by
      intro tail
      rfl) suffix9966
  | decide +kernel

theorem ok_root_9_1_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r suffix9966 = some suffix9966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9966
  | decide +kernel

theorem ok_root_9_1_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l suffix9966 = some suffix9967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l ([2873303446782404210] ++ tail) = some tail from by
      intro tail
      rfl) suffix9967
  | decide +kernel

theorem ok_root_9_1_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r suffix9967 = some suffix9967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9967
  | decide +kernel

theorem ok_root_9_1_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l suffix9967 = some suffix9968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l ([3697927512837801410] ++ tail) = some tail from by
      intro tail
      rfl) suffix9968
  | decide +kernel

theorem ok_root_9_1_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r suffix9968 = some suffix9968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9968
  | decide +kernel

theorem ok_root_9_1_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l suffix9968 = some suffix10001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l ([0, 91, 3562371902525252534, 91, 3949997726100644870, 1583, 3508311037492978738, 91, 3904935255648543866, 91, 91, 91, 91, 91, 3679482956173550866, 91, 4157233471545005426, 91, 2990397578444645046, 91, 3499488650689495742, 91, 2927347106326881102, 91, 3440915389945217862, 91, 91, 91, 91, 91, 2945361582120362998, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix10001
  | decide +kernel

theorem ok_root_9_1_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10001 = some suffix10002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r ([3224584818919810514] ++ tail) = some tail from by
      intro tail
      rfl) suffix10002
  | decide +kernel

theorem ok_root_9_1_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10002 = some suffix10035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l ([0, 91, 4328616367601161306, 4608573365086107130, 4608191027382744274, 491, 4283562676062221522, 4608546843705005658, 4608155722785133874, 91, 91, 91, 4608520794661049914, 91, 4607962397742175714, 91, 4608485490071836306, 91, 3941175227619590942, 91, 4346824228617589638, 91, 491, 491, 4301770528488719366, 91, 91, 91, 91, 91, 91, 91, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10035
  | decide +kernel

theorem ok_root_9_1_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10035 = some suffix10036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r ([4121090900842091762] ++ tail) = some tail from by
      intro tail
      rfl) suffix10036
  | decide +kernel

theorem ok_root_9_1_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10036 = some suffix10067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l ([0, 491, 17, 491, 3850865594531652850, 491, 491, 491, 3616414883304998290, 491, 491, 491, 17, 491, 491, 491, 2873303842053792734, 491, 491, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10067
  | decide +kernel

theorem ok_root_9_1_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10067 = some suffix10068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r ([2963375834348848914] ++ tail) = some tail from by
      intro tail
      rfl) suffix10068
  | decide +kernel

theorem ok_root_9_1_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10068 = some suffix10099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l ([0, 491, 491, 491, 9, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10099
  | decide +kernel

theorem ok_root_9_1_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10099 = some suffix10100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r ([3823791469316839034] ++ tail) = some tail from by
      intro tail
      rfl) suffix10100
  | decide +kernel

theorem ok_root_9_1_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l suffix10100 = some suffix10101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.l ([2278829176463737398] ++ tail) = some tail from by
      intro tail
      rfl) suffix10101
  | decide +kernel

theorem ok_root_9_1_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r suffix10101 = some suffix10102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.l T5_3.l.r ([2630109921553089102] ++ tail) = some tail from by
      intro tail
      rfl) suffix10102
  | decide +kernel

theorem ok_root_9_1_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l suffix10102 = some suffix10103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.l ([3297213601061945550] ++ tail) = some tail from by
      intro tail
      rfl) suffix10103
  | decide +kernel

theorem ok_root_9_1_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r suffix10103 = some suffix10104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.l T4_1.r.r T5_3.l.r ([3368963718391087238] ++ tail) = some tail from by
      intro tail
      rfl) suffix10104
  | decide +kernel

theorem ok_root_9_1_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l suffix10104 = some suffix10105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.l ([1990598538260300906] ++ tail) = some tail from by
      intro tail
      rfl) suffix10105
  | decide +kernel

theorem ok_root_9_1_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r suffix10105 = some suffix10105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10105
  | decide +kernel

theorem ok_root_9_1_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l suffix10105 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.l ([2945826976363168550] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_9_1_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r suffix10106 = some suffix10107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.l T3_9.l.r T4_1.r.r T5_3.l.r ([3098606788512203374] ++ tail) = some tail from by
      intro tail
      rfl) suffix10107
  | decide +kernel

theorem ok_root_9_1_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l suffix10107 = some suffix10140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.l ([0, 91, 2341879682924421566, 91, 2927373675145765190, 491, 2278829219396575838, 91, 491, 91, 91, 91, 91, 91, 2080671050456679134, 91, 91, 950268273914106062, 1621304223439458502, 91, 2206771840275062822, 878210602549957006, 1558253768493142382, 491, 2116699778966233318, 91, 1170944647081824526, 91, 91, 91, 1103390583934980542, 91, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10140
  | decide +kernel

theorem ok_root_9_1_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10140 = some suffix10141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.l T5_3.l.r ([2449966254218363782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10141
  | decide +kernel

theorem ok_root_9_1_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l suffix10141 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.l ([0, 91, 3463653359127216574, 91, 3950384694064267822, 91, 491, 491, 491, 91, 91, 91, 91, 91, 91, 91, 91, 91, 2873532772577108022, 635, 1039, 491, 491, 491, 491, 91, 91, 91, 91, 91, 91, 91, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_9_1_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r suffix10174 = some suffix10175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.l T4_1.r.r T5_3.l.r ([3423042330219200982] ++ tail) = some tail from by
      intro tail
      rfl) suffix10175
  | decide +kernel

theorem ok_root_9_1_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l suffix10175 = some suffix10208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.l ([0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491, 491, 1513217703474762262, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10208
  | decide +kernel

theorem ok_root_9_1_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r suffix10208 = some suffix10209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.l T5_3.l.r ([2152728455431726402] ++ tail) = some tail from by
      intro tail
      rfl) suffix10209
  | decide +kernel

theorem ok_root_9_1_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l suffix10209 = some suffix10242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.l ([0, 491, 491, 491, 491, 491, 491, 491, 491, 91, 491, 91, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 91, 491, 491, 491, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10242
  | decide +kernel

theorem ok_root_9_1_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r suffix10242 = some suffix10243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.r T2_10.l.r T3_9.l.r T4_1.r.r T5_3.l.r ([3053650128873817062] ++ tail) = some tail from by
      intro tail
      rfl) suffix10243
  | decide +kernel

theorem ok_root_9_1_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.l suffix9963 = some suffix10243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.l suffix9964 = some suffix10243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10100)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9965)
            · exact ok_root_9_1_3_b2_b0
            · exact ok_root_9_1_3_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9966)
            · exact ok_root_9_1_3_b2_b2
            · exact ok_root_9_1_3_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9967)
            · exact ok_root_9_1_3_b2_b4
            · exact ok_root_9_1_3_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9968)
            · exact ok_root_9_1_3_b2_b6
            · exact ok_root_9_1_3_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10036)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_9_1_3_b2_b8
            · exact ok_root_9_1_3_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10035)
            · exact ok_root_9_1_3_b2_b10
            · exact ok_root_9_1_3_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10067)
            · exact ok_root_9_1_3_b2_b12
            · exact ok_root_9_1_3_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10099)
            · exact ok_root_9_1_3_b2_b14
            · exact ok_root_9_1_3_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10101)
            · exact ok_root_9_1_3_b2_b16
            · exact ok_root_9_1_3_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10103)
            · exact ok_root_9_1_3_b2_b18
            · exact ok_root_9_1_3_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10105)
            · exact ok_root_9_1_3_b2_b20
            · exact ok_root_9_1_3_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
            · exact ok_root_9_1_3_b2_b22
            · exact ok_root_9_1_3_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10140)
            · exact ok_root_9_1_3_b2_b24
            · exact ok_root_9_1_3_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_9_1_3_b2_b26
            · exact ok_root_9_1_3_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
            · exact ok_root_9_1_3_b2_b28
            · exact ok_root_9_1_3_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10242)
            · exact ok_root_9_1_3_b2_b30
            · exact ok_root_9_1_3_b2_b31

theorem ok_root_9_1_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.r suffix10243 = some suffix10244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.l.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.l T4_1.r T5_3.r ([3017419523605562874] ++ tail) = some tail from by
      intro tail
      rfl) suffix10244
  | decide +kernel

theorem ok_root_9_1_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.l suffix10244 = some suffix10247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.l ([0, 1792440171373750682, 544943817521572010] ++ tail) = some tail from by
      intro tail
      rfl) suffix10247
  | decide +kernel

theorem ok_root_9_1_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.r suffix10247 = some suffix10247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10247
  | decide +kernel

theorem ok_root_9_1_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.l suffix10247 = some suffix10326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.l.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.l ([0, 2648123302180030378, 3432153338833635122, 2513015416471128498, 2747202897591183386, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 3544515283933681610, 3198124238776134234, 1765418350699783706, 2630495588502021394, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 1918541098689676978, 0, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 2720304351093163442, 905231002277210418, 1117892464303098806, 2422996235143956266] ++ tail) = some tail from by
      intro tail
      rfl) suffix10326
  | decide +kernel

theorem ok_root_9_1_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.r suffix10326 = some suffix10327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_9.r.v).add T4_1.r.v).add T5_3.r.v) T1_3.l T2_10.l T3_9.r T4_1.r T5_3.r ([2431951224079780010] ++ tail) = some tail from by
      intro tail
      rfl) suffix10327
  | decide +kernel

theorem ok_root_9_1_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.l suffix10327 = some suffix10373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.l.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.l ([0, 1112397885206285066, 1792441223031679850, 2458973461575673954, 950268066919230330, 1477188922941688854, 2224786109212551474, 906041559329713502, 1514097877767806782, 2341880455131151194, 1032045437647339518, 1981592244578769906, 248542402357889386, 0, 212768692020450858, 91, 1148541049332736902, 149656724653184642, 770423398339761298, 91, 1049365100582831094, 6214308122990626, 91, 824871213719094706, 6214239453771890, 91, 707716050806629930, 13, 91, 13, 6011929700464258, 5897640704628298, 428545650560693314, 91, 6504287109863418, 6477916002252826, 104801048244532738, 1324093473760069330, 5198480535030306, 68187311416191554, 1076368925670918154, 32998540274125682, 285349652895550470, 1086115176393623914, 6055944356088934, 689648875813423698] ++ tail) = some tail from by
      intro tail
      rfl) suffix10373
  | decide +kernel

theorem ok_root_9_1_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.r suffix10373 = some suffix10374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_9.l.v).add T4_1.l.v).add T5_3.r.v) T1_3.l T2_10.r T3_9.l T4_1.l T5_3.r ([1729390588078566082] ++ tail) = some tail from by
      intro tail
      rfl) suffix10374
  | decide +kernel

theorem ok_root_9_1_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l suffix10375 = some suffix10408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.l ([0, 91, 91, 91, 91, 91, 3958741257312499298, 91, 91, 91, 91, 91, 91, 91, 4247200228593113234, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix10408
  | decide +kernel

theorem ok_root_9_1_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r suffix10408 = some suffix10409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.l T5_3.l.r ([3386714727567996946] ++ tail) = some tail from by
      intro tail
      rfl) suffix10409
  | decide +kernel

theorem ok_root_9_1_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l suffix10409 = some suffix10438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.l ([0, 91, 91, 91, 91, 91, 91, 91, 5, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix10438
  | decide +kernel

theorem ok_root_9_1_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r suffix10438 = some suffix10439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.l.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.l T4_1.r.r T5_3.l.r ([3950631447877916618] ++ tail) = some tail from by
      intro tail
      rfl) suffix10439
  | decide +kernel

theorem ok_root_9_1_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l suffix10439 = some suffix10472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.l ([0, 4183947180282845602, 3859653157748233962, 91, 4463583507264083810, 491, 3760573871456860010, 491, 491, 3725762971339594822, 4202076134050896162, 91, 4356077554696722770, 3671649261147135190, 4147936061349181874, 491, 4347008654025693626, 91, 2891318395122771386, 91, 491, 491, 491, 491, 491, 91, 2909332982475945986, 91, 91, 491, 2792239237579094186, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10472
  | decide +kernel

theorem ok_root_9_1_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r suffix10472 = some suffix10473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.l T5_3.l.r ([3017419296164428074] ++ tail) = some tail from by
      intro tail
      rfl) suffix10473
  | decide +kernel

theorem ok_root_9_1_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l suffix10473 = some suffix10506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.l ([0, 91, 491, 491, 491, 491, 491, 491, 491, 91, 5, 91, 5, 491, 491, 491, 491, 91, 91, 91, 491, 491, 491, 491, 491, 91, 91, 91, 91, 491, 491, 491, 491] ++ tail) = some tail from by
      intro tail
      rfl) suffix10506
  | decide +kernel

theorem ok_root_9_1_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r suffix10506 = some suffix10507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.l.v).add T3_9.l.r.v).add T4_1.r.r.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.l T3_9.l.r T4_1.r.r T5_3.l.r ([3842298517385124074] ++ tail) = some tail from by
      intro tail
      rfl) suffix10507
  | decide +kernel

theorem ok_root_9_1_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l suffix10507 = some suffix10508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.l.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.l ([2730943687247797574] ++ tail) = some tail from by
      intro tail
      rfl) suffix10508
  | decide +kernel

theorem ok_root_9_1_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r suffix10508 = some suffix10509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.r.r.v).add T3_9.l.l.v).add T4_1.r.l.v).add T5_3.l.r.v) T1_3.l.l T2_10.r.r T3_9.l.l T4_1.r.l T5_3.l.r ([3135463009707629194] ++ tail) = some tail from by
      intro tail
      rfl) suffix10509
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
