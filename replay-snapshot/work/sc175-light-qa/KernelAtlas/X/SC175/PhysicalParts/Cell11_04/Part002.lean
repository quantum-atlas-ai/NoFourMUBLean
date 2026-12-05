import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add T5_9.v) T1_11 T2_4 T3_1 T4_1 T5_9 suffix1880 = some suffix2720 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_4 T3_1 T4_1 T5_9 suffix1881 = some suffix2720
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2421)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1968)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1882)
            · exact ok_root_1_1_9_b0
            · exact ok_root_1_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1967)
            · exact ok_root_1_1_9_b2
            · exact ok_root_1_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1969)
            · exact ok_root_1_1_9_b4
            · exact ok_root_1_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
            · exact ok_root_1_1_9_b6
            · exact ok_root_1_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2212)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2070)
            · exact ok_root_1_1_9_b8
            · exact ok_root_1_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_1_1_9_b10
            · exact ok_root_1_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2213)
            · exact ok_root_1_1_9_b12
            · exact ok_root_1_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
            · exact ok_root_1_1_9_b14
            · exact ok_root_1_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2422)
            · exact ok_root_1_1_9_b16
            · exact ok_root_1_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
            · exact ok_root_1_1_9_b18
            · exact ok_root_1_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2461)
            · exact ok_root_1_1_9_b20
            · exact ok_root_1_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_1_1_9_b22
            · exact ok_root_1_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
            · exact ok_root_1_1_9_b24
            · exact ok_root_1_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
            · exact ok_root_1_1_9_b26
            · exact ok_root_1_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_1_1_9_b28
            · exact ok_root_1_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2713)
            · exact ok_root_1_1_9_b30
            · exact ok_root_1_1_9_b31

theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix2720 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix51 = some suffix2721 := by
  have h12 : allH [] run_root_1_1 suffix2721 = some suffix2721 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

noncomputable def run_root_1_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_2.v).add v.v) T1_11 T2_4 T3_1 T4_2 v

theorem ok_root_1_2_0 : run_root_1_2 T5_0 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_1 : run_root_1_2 T5_1 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_2 : run_root_1_2 T5_2 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_3 : run_root_1_2 T5_3 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_4 : run_root_1_2 T5_4 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_5 : run_root_1_2 T5_5 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_6 : run_root_1_2 T5_6 suffix2721 = some suffix2721 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2721
  | decide +kernel

theorem ok_root_1_2_7 : run_root_1_2 T5_7 suffix2721 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_7 ([0, 7888757946566522, 8696684623262606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_1_2_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.l suffix2725 = some suffix2862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.l ([0, 7577437115177442, 21, 7858577286129650, 0, 927, 679, 679, 927, 927, 679, 679, 679, 235, 679, 679, 927, 679, 679, 679, 235, 679, 927, 927, 679, 235, 235, 679, 927, 235, 679, 679, 21, 0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 7995243404908458, 7907359826318986, 8610489480323950, 0, 8144889112352266, 59, 679, 59, 927, 59, 679, 59, 8637342009291614, 59, 679, 59, 567408357104308254, 59, 679, 59, 235, 235, 679, 235, 235, 235, 679, 235, 235, 235, 235, 235, 679, 235, 8487567558525398, 0, 679, 679, 679, 679, 679, 679, 679, 59, 679, 679, 59, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 21, 0, 235, 679, 235, 235, 235, 235, 235, 21, 21, 0, 235, 235, 235, 235, 679, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 679, 679, 679, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix2862
  | decide +kernel

theorem ok_root_1_2_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix2863 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l ([7340242974251898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_1_2_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix2864 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r ([358154915099114766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_1_2_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix2865 = some suffix2866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l ([7181999224642194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2866
  | decide +kernel

theorem ok_root_1_2_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix2866 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r ([475002214831647766] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_1_2_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix2867 = some suffix2900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l ([0, 927, 466082976423001350, 679, 679, 927, 927, 679, 679, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 679, 679, 235, 235, 679, 679, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix2900
  | decide +kernel

theorem ok_root_1_2_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix2900 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r ([0, 699944701302554142, 960801635650502454, 717906323245604334, 987752864670641926, 987744068221226990, 1496351415178088446, 1023711292631076734, 1487243138137894910, 59, 59, 59, 59, 59, 59, 59, 59, 573870300090719822, 834727234455437150, 591823125949136414, 861678463467188022, 870685585131638782, 1388308944607735806, 852574506891620318, 1379191871474520062, 235, 717897527244643958, 679, 744848756256407102, 235, 235, 59, 1113624878270115838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

theorem ok_root_1_2_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix2933 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l ([0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 59, 679, 679, 679, 59, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_1_2_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix2965 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r ([0, 735867945197047214, 1005705690524864214, 679, 1023667312476303014, 679, 1478112879438319614, 679, 1469000212924780542, 59, 59, 679, 924852003779210638, 59, 59, 679, 679, 679, 879622493224201990, 679, 906582518337359566, 679, 1370070400286420990, 679, 1369956136934608894, 679, 771799985268170246, 679, 679, 679, 679, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_1_2_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix2998 = some suffix2999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l ([7788809844857194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2999
  | decide +kernel

theorem ok_root_1_2_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix2999 = some suffix3000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r ([304569116893952882] ++ tail) = some tail from by
      intro tail
      rfl) suffix3000
  | decide +kernel

theorem ok_root_1_2_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix3000 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l ([7639379384956978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_1_2_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix3001 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r ([421407620525144634] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_1_2_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix3002 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_1_2_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix3035 = some suffix3068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix3068
  | decide +kernel

theorem ok_root_1_2_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix3068 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l ([0, 59, 59, 679, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 679, 59, 679, 679, 59, 59, 679, 59, 59, 59, 679, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_1_2_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix3101 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_1_2_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l suffix3134 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.l ([7243099563514858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_1_2_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r suffix3135 = some suffix3136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.l T5_8.r.r ([6838839759527430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3136
  | decide +kernel

theorem ok_root_1_2_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l suffix3136 = some suffix3137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3137
  | decide +kernel

theorem ok_root_1_2_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r suffix3137 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_2.l.r T5_8.r.r ([15582276491386182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_1_2_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l suffix3138 = some suffix3168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.l ([0, 235, 235, 679, 213881397424520510, 235, 235, 679, 679, 235, 235, 235, 235, 235, 235, 235, 235, 235, 21, 235, 235, 21, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3168
  | decide +kernel

theorem ok_root_1_2_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r suffix3168 = some suffix3201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.l T5_8.r.r ([0, 235, 708635241065947022, 465739928644279886, 735586470077697894, 235, 1289256072507764734, 735507236282167294, 1280138990784622590, 235, 235, 235, 618756762850139774, 235, 235, 235, 235, 235, 591541650821398478, 339647935229632142, 618484083740135326, 235, 1226223175547179006, 672474304966053886, 1217106102413971454, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3201
  | decide +kernel

theorem ok_root_1_2_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l suffix3201 = some suffix3218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.l ([0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 235, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix3218
  | decide +kernel

theorem ok_root_1_2_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r suffix3218 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_2.l.r T5_8.r.r ([0, 474694351332593174, 762528902996430646, 679, 1280024718851264510, 679, 1279910446917906430, 679, 645707991861902918, 679, 679, 679, 679, 679, 679, 21, 627332867220131838, 1216991821890678782, 679, 519598406269599374, 679, 546549635281358422, 235, 942408773229981694, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_1_2_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l suffix3244 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.l ([7612484333222490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_1_2_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r suffix3245 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.l T5_8.r.r ([7269771452447870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_1_2_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l suffix3246 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.l ([7471832778045786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_1_2_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r suffix3247 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_2.l.r T5_8.r.r ([7023609730734978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_1_2_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l suffix3248 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 59, 235, 59, 235, 59, 235, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_1_2_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r suffix3281 = some suffix3314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.l T5_8.r.r ([0, 235, 235, 235, 235, 235, 235, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3314
  | decide +kernel

theorem ok_root_1_2_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l suffix3314 = some suffix3344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.l ([0, 235, 235, 679, 679, 235, 235, 679, 679, 235, 59, 679, 679, 235, 59, 679, 59, 235, 679, 235, 235, 679, 679, 235, 235, 679, 235, 235, 679, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3344
  | decide +kernel

theorem ok_root_1_2_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r suffix3344 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_2.l.r T5_8.r.r ([0, 235, 679, 679, 679, 59, 59, 679, 679, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 679, 679, 235, 235, 679, 679, 235, 235, 679, 679, 235, 59, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_1_2_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.r suffix2862 = some suffix3377 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.l T4_2.l T5_8.r suffix2863 = some suffix3377
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_1_2_8_b1_b0
            · exact ok_root_1_2_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
            · exact ok_root_1_2_8_b1_b2
            · exact ok_root_1_2_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_1_2_8_b1_b4
            · exact ok_root_1_2_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_1_2_8_b1_b6
            · exact ok_root_1_2_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
            · exact ok_root_1_2_8_b1_b8
            · exact ok_root_1_2_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
            · exact ok_root_1_2_8_b1_b10
            · exact ok_root_1_2_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
            · exact ok_root_1_2_8_b1_b12
            · exact ok_root_1_2_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
            · exact ok_root_1_2_8_b1_b14
            · exact ok_root_1_2_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
            · exact ok_root_1_2_8_b1_b16
            · exact ok_root_1_2_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
            · exact ok_root_1_2_8_b1_b18
            · exact ok_root_1_2_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
            · exact ok_root_1_2_8_b1_b20
            · exact ok_root_1_2_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
            · exact ok_root_1_2_8_b1_b22
            · exact ok_root_1_2_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_1_2_8_b1_b24
            · exact ok_root_1_2_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_1_2_8_b1_b26
            · exact ok_root_1_2_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_1_2_8_b1_b28
            · exact ok_root_1_2_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3344)
            · exact ok_root_1_2_8_b1_b30
            · exact ok_root_1_2_8_b1_b31

theorem ok_root_1_2_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.l suffix3377 = some suffix3380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.l ([0, 7436983061849762, 8189041360503046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3380
  | decide +kernel

theorem ok_root_1_2_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.r suffix3380 = some suffix3513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_2.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_2.r T5_8.r ([0, 70100461227886986, 564889489459456794, 0, 679, 679, 679, 679, 679, 679, 679, 679, 0, 679, 1450889151847845870, 679, 933824018670349630, 679, 679, 679, 1352109027644567030, 679, 679, 679, 679, 679, 88545868806932202, 538290104638171394, 628238951925532618, 0, 679, 679, 679, 679, 679, 679, 679, 59, 679, 679, 59, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 59, 679, 0, 679, 679, 679, 826054287356431202, 59, 59, 679, 679, 59, 59, 679, 679, 59, 59, 679, 59, 679, 679, 679, 679, 679, 679, 679, 679, 59, 59, 679, 679, 59, 59, 679, 679, 601806692796932726, 604164045531767574, 0, 679, 4757803839179302, 21, 69845374848739922, 0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 59, 59, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 4868005049627950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3513
  | decide +kernel

theorem ok_root_1_2_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_8.l suffix3513 = some suffix3746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_2.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_2.l T5_8.l ([0, 8732762313917546, 0, 927, 927, 927, 679, 927, 927, 927, 927, 927, 819, 679, 679, 927, 819, 927, 927, 927, 927, 927, 679, 927, 927, 927, 927, 927, 235, 679, 679, 927, 819, 927, 679, 8416764440642062, 0, 679, 679, 679, 927, 679, 679, 679, 927, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 684280088056820922, 0, 927, 927, 927, 927, 819, 927, 927, 4006101408598463610, 927, 927, 927, 657522119579436422, 819, 927, 927, 3915976639551567114, 927, 0, 927, 927, 927, 927, 1616349690639564806, 0, 819, 819, 679, 679, 819, 819, 927, 679, 819, 59, 2003360432091004934, 59, 819, 819, 3002775901129039878, 819, 1319341054773084166, 235, 679, 679, 3192071499610193926, 819, 927, 679, 1958500040059854854, 235, 679, 235, 819, 235, 3092869591943585798, 679, 1723970386739322886, 0, 679, 679, 679, 679, 679, 679, 679, 679, 59, 679, 927, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 3389943889399943454, 0, 3727485163008885046, 819, 927, 927, 819, 927, 819, 819, 3664302826746446430, 819, 927, 927, 819, 927, 819, 819, 3826238899100873398, 1300789684166717998, 21, 0, 21, 7636565370628670, 927, 160982913356134858, 927, 21, 235, 21, 679, 8687024458118962, 8585826078193734, 21, 927, 21, 21, 235, 235, 235, 21107245479622778, 0, 679, 679, 679, 679, 679, 0, 741903215896819958, 927, 643483349016377246, 927, 431510469803505850, 602071558395000822, 0, 927, 1166287580269265270, 0, 235, 235, 679, 235, 3173894253020086614, 235, 3209962632583528550, 679, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 0, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 235, 679, 716068245588481250, 858996725791061106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3746
  | decide +kernel

theorem ok_root_1_2_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix3747 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l ([0, 819, 819, 679, 927, 819, 819, 927, 927, 819, 59, 679, 59, 819, 819, 679, 819, 927, 927, 679, 679, 927, 819, 927, 927, 235, 235, 679, 235, 819, 235, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_1_2_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r suffix3780 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.r ([0, 2009651245582708734, 2360703116143472638, 927, 2360571264917344254, 819, 9, 927, 9, 59, 59, 59, 59, 819, 819, 819, 3545051695294897542, 1892601524285116414, 2261659031588515838, 927, 2261518388564324350, 3153361784684932806, 3216297941927931582, 927, 3234180484941467310, 235, 819, 679, 2261553538618585086, 819, 819, 819, 3589946773691711006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_1_2_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l suffix3813 = some suffix3846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.l ([0, 679, 679, 679, 679, 679, 927, 679, 679, 679, 59, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix3846
  | decide +kernel

theorem ok_root_1_2_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r suffix3846 = some suffix3879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_2.l.r T5_8.r.r ([0, 927, 2378471391527006174, 679, 2387381902478028726, 927, 3243187847404949014, 927, 3270112756865441270, 59, 59, 679, 679, 679, 3580939832134974806, 679, 3634859968260521238, 679, 2279400927249362942, 679, 2288267483463151614, 927, 3261079014712827542, 679, 3287995128080301686, 679, 679, 679, 679, 679, 3634833339463310830, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix3879
  | decide +kernel

theorem ok_root_1_2_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l suffix3879 = some suffix3907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.l ([0, 927, 819, 927, 927, 819, 819, 927, 819, 819, 819, 927, 927, 927, 927, 927, 927, 4230621682034382898, 4473420237152041442, 927, 819, 819, 927, 819, 819, 819, 927, 927] ++ tail) = some tail from by
      intro tail
      rfl) suffix3907
  | decide +kernel

theorem ok_root_1_2_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r suffix3907 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.l T5_8.r.r ([4158239241228090098] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_1_2_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l suffix3908 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.l ([0, 927, 927, 927, 927, 927, 679, 679, 927, 927, 927, 927, 927, 679, 679, 679, 679, 927, 927] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_1_2_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r suffix3927 = some suffix3948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_2.l.r T5_8.r.r ([0, 927, 9, 927, 4481693786635680666, 927, 4580641062812367714, 927, 9, 927, 927, 4031237569386192142, 927, 927, 4580684777073408978, 679, 927, 927, 4608163411392395730, 927, 4608128304413563266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3948
  | decide +kernel

theorem ok_root_1_2_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l suffix3948 = some suffix3981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.l ([0, 59, 59, 59, 59, 819, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 59, 59, 59, 235, 235, 679, 59, 59, 59, 59, 59, 235, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix3981
  | decide +kernel

theorem ok_root_1_2_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r suffix3981 = some suffix4014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.l T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix4014
  | decide +kernel

theorem ok_root_1_2_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l suffix4014 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.l ([0, 59, 59, 679, 59, 679, 59, 679, 59, 59, 59, 59, 59, 59, 59, 59, 59, 679, 59, 679, 59, 679, 59, 679, 679, 59, 59, 59, 59, 59, 59, 679, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_1_2_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r suffix4047 = some suffix4080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_2.l.r T5_8.r.r ([0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix4080
  | decide +kernel

theorem ok_root_1_2_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l suffix4080 = some suffix4113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 59, 819, 59, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 59, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix4113
  | decide +kernel

theorem ok_root_1_2_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r suffix4113 = some suffix4146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.l T5_8.r.r ([0, 819, 819, 59, 59, 819, 819, 819, 819, 59, 59, 59, 59, 819, 819, 819, 59, 819, 819, 819, 819, 819, 819, 819, 819, 59, 59, 59, 59, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix4146
  | decide +kernel

theorem ok_root_1_2_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l suffix4146 = some suffix4179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.l ([0, 679, 679, 679, 679, 927, 927, 927, 927, 679, 59, 679, 59, 927, 819, 927, 927, 679, 679, 679, 679, 927, 927, 679, 679, 679, 59, 679, 59, 927, 819, 679, 679] ++ tail) = some tail from by
      intro tail
      rfl) suffix4179
  | decide +kernel

theorem ok_root_1_2_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r suffix4179 = some suffix4212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_2.l.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_2.l.r T5_8.r.r ([0, 59, 59, 679, 59, 927, 4608537030974969818, 927, 4608501923987756930, 59, 59, 59, 59, 59, 59, 927, 59, 679, 59, 679, 679, 927, 4500494611965097954, 679, 927, 59, 59, 59, 59, 819, 59, 679, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix4212
  | decide +kernel

theorem ok_root_1_2_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l suffix4212 = some suffix4245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_2.l.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_2.l.l T5_8.r.l ([0, 235, 235, 679, 927, 417336351105481518, 3135346819240050630, 927, 927, 235, 235, 235, 235, 235, 235, 679, 235, 235, 235, 21, 6238175429066078, 214418989562985514, 3162324054530441214, 416650363899214514, 3189108333801324542, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix4245
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
