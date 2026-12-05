import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_02.Part014

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.l suffix16952 = some suffix16953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16953
  | decide +kernel

theorem ok_root_10_3_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.r suffix16953 = some suffix16953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16953
  | decide +kernel

theorem ok_root_10_3_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.l suffix16953 = some suffix16954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16954
  | decide +kernel

theorem ok_root_10_3_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.r suffix16954 = some suffix16954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16954
  | decide +kernel

theorem ok_root_10_3_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.l suffix16954 = some suffix16958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.l ([0, 89074708309341362, 287070295938822942, 106776484982552106] ++ tail) = some tail from by
      intro tail
      rfl) suffix16958
  | decide +kernel

theorem ok_root_10_3_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.r suffix16958 = some suffix16958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.l T2_2.r T3_10.r T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16958
  | decide +kernel

theorem ok_root_10_3_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.l suffix16958 = some suffix16960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix16960
  | decide +kernel

theorem ok_root_10_3_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.r suffix16960 = some suffix16960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16960
  | decide +kernel

theorem ok_root_10_3_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.l suffix16960 = some suffix17013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.l ([0, 3517319365768992722, 4175918249529421830, 2883520752812933126, 0, 295, 295, 295, 295, 295, 295, 295, 295, 1243351650181183234, 0, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 979, 295, 2666964301840835706, 295, 295, 295, 295, 295, 2523086711355712546, 295, 295, 295, 1172503089387663678, 3735185387174735878, 9, 1317295379107287510, 871157841669353582, 3886614235110946162, 9, 2892838285499643238, 1261840341929776490, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix17013
  | decide +kernel

theorem ok_root_10_3_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.r suffix17013 = some suffix17014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.l T4_3.r T5_5.r ([1604228941424349254] ++ tail) = some tail from by
      intro tail
      rfl) suffix17014
  | decide +kernel

theorem ok_root_10_3_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.l suffix17014 = some suffix17017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.l ([0, 437329547356388298, 5849908346952530] ++ tail) = some tail from by
      intro tail
      rfl) suffix17017
  | decide +kernel

theorem ok_root_10_3_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.r suffix17017 = some suffix17017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17017
  | decide +kernel

theorem ok_root_10_3_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.l suffix17017 = some suffix17114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.l ([0, 0, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 979, 295, 295, 295, 275881580512147506, 0, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 295, 727270625390884226, 159640532157462986, 132425824115620074, 538611334770587642, 493347043897505570, 6069853873920290, 23996755175536578, 0, 295, 295, 295, 295, 295, 295, 295, 295, 931, 931, 931, 295, 295, 295, 295, 295, 295, 502284252583294250, 6694238444001650, 6536303906576546, 331542629235816386, 286313514111334130, 590680014630574986, 9, 799072282554095762, 753772979023771482, 285283693184908050, 231021024878000690, 709404909908154650, 565043757787904082, 511035463490861114, 9, 421297687724292338, 367035019417352226] ++ tail) = some tail from by
      intro tail
      rfl) suffix17114
  | decide +kernel

theorem ok_root_10_3_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.r suffix17114 = some suffix17122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.l.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.l T3_10.r T4_3.r T5_5.r ([0, 356915926664214338, 736075862423631050, 132276608395376690, 466141054681216618, 259125099876054602, 771611867981280890, 537811414635509658] ++ tail) = some tail from by
      intro tail
      rfl) suffix17122
  | decide +kernel

theorem ok_root_10_3_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.l suffix17122 = some suffix17122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17122
  | decide +kernel

theorem ok_root_10_3_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.r suffix17122 = some suffix17122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17122
  | decide +kernel

theorem ok_root_10_3_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.l suffix17122 = some suffix17123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17123
  | decide +kernel

theorem ok_root_10_3_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.r suffix17123 = some suffix17123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.l.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.l T4_3.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17123
  | decide +kernel

theorem ok_root_10_3_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.l suffix17123 = some suffix17123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17123
  | decide +kernel

theorem ok_root_10_3_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.r suffix17123 = some suffix17123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.l.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17123
  | decide +kernel

theorem ok_root_10_3_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.l suffix17123 = some suffix17126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.l.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.l ([0, 259511655807841674, 160493907438729098] ++ tail) = some tail from by
      intro tail
      rfl) suffix17126
  | decide +kernel

theorem ok_root_10_3_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.r suffix17126 = some suffix17127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_2.r.v).add T3_10.r.v).add T4_3.r.v).add T5_5.r.v) T1_11.r T2_2.r T3_10.r T4_3.r T5_5.r ([303994378882380670] ++ tail) = some tail from by
      intro tail
      rfl) suffix17127
  | decide +kernel

theorem ok_root_10_3_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_3.v).add T5_5.v) T1_11 T2_2 T3_10 T4_3 T5_5 suffix16519 = some suffix17127 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_2 T3_10 T4_3 T5_5 suffix16520 = some suffix17127
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16958)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16692)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16557)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16557)
            · exact ok_root_10_3_5_b0
            · exact ok_root_10_3_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16691)
            · exact ok_root_10_3_5_b2
            · exact ok_root_10_3_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16734)
            · exact ok_root_10_3_5_b4
            · exact ok_root_10_3_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16951)
            · exact ok_root_10_3_5_b6
            · exact ok_root_10_3_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16952)
            · exact ok_root_10_3_5_b8
            · exact ok_root_10_3_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16953)
            · exact ok_root_10_3_5_b10
            · exact ok_root_10_3_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16954)
            · exact ok_root_10_3_5_b12
            · exact ok_root_10_3_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16958)
            · exact ok_root_10_3_5_b14
            · exact ok_root_10_3_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16960)
            · exact ok_root_10_3_5_b16
            · exact ok_root_10_3_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17013)
            · exact ok_root_10_3_5_b18
            · exact ok_root_10_3_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
            · exact ok_root_10_3_5_b20
            · exact ok_root_10_3_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17114)
            · exact ok_root_10_3_5_b22
            · exact ok_root_10_3_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17122)
            · exact ok_root_10_3_5_b24
            · exact ok_root_10_3_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
            · exact ok_root_10_3_5_b26
            · exact ok_root_10_3_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17123)
            · exact ok_root_10_3_5_b28
            · exact ok_root_10_3_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
            · exact ok_root_10_3_5_b30
            · exact ok_root_10_3_5_b31

theorem ok_root_10_3_6 : run_root_10_3 T5_6 suffix17127 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3_7 : run_root_10_3 T5_7 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3_8 : run_root_10_3 T5_8 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3_9 : run_root_10_3 T5_9 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3_10 : run_root_10_3 T5_10 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3_11 : run_root_10_3 T5_11 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix14403 = some suffix17128 := by
  have h12 : allH [] run_root_10_3 suffix17128 = some suffix17128 := rfl
  have h11 := prepend (f := run_root_10_3) ok_root_10_3_11 h12
  have h10 := prepend (f := run_root_10_3) ok_root_10_3_10 h11
  have h9 := prepend (f := run_root_10_3) ok_root_10_3_9 h10
  have h8 := prepend (f := run_root_10_3) ok_root_10_3_8 h9
  have h7 := prepend (f := run_root_10_3) ok_root_10_3_7 h8
  have h6 := prepend (f := run_root_10_3) ok_root_10_3_6 h7
  have h5 := prepend (f := run_root_10_3) ok_root_10_3_5 h6
  have h4 := prepend (f := run_root_10_3) ok_root_10_3_4 h5
  have h3 := prepend (f := run_root_10_3) ok_root_10_3_3 h4
  have h2 := prepend (f := run_root_10_3) ok_root_10_3_2 h3
  have h1 := prepend (f := run_root_10_3) ok_root_10_3_1 h2
  have h0 := prepend (f := run_root_10_3) ok_root_10_3_0 h1
  exact h0

noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_2.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_2 T3_10 T4_4 v

theorem ok_root_10_4_0 : run_root_10_4 T5_0 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_4_1 : run_root_10_4 T5_1 suffix17128 = some suffix17128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17128
  | decide +kernel

theorem ok_root_10_4_2 : run_root_10_4 T5_2 suffix17128 = some suffix17129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_2 ([2840686905182394994] ++ tail) = some tail from by
      intro tail
      rfl) suffix17129
  | decide +kernel

theorem ok_root_10_4_3 : run_root_10_4 T5_3 suffix17129 = some suffix17130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17130
  | decide +kernel

theorem ok_root_10_4_4 : run_root_10_4 T5_4 suffix17130 = some suffix17325 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_4 ([0, 0, 3382200744070120254, 3427235929035228442, 3436243356258403434, 0, 4232696597786169350, 1, 3021912911609454726, 2598011794755387398, 2895759448941477894, 2453808714737106950, 4610937235188093230, 3718850435001647110, 2985883260361744926, 0, 3183831984453681158, 295, 2157221276407902550, 295, 1, 3129718446080827398, 1, 931, 295, 3192926878480711686, 295, 1896011952836702734, 295, 2013105706222793174, 1941048193856475406, 3147820573734903814, 2868359876783300614, 1859983241792524742, 295, 1986084172950155670, 1896012257779396814, 2508159017456611334, 4475838034230644934, 3538706407191994374, 2886804262168404342, 2336864065679007750, 0, 2022112304198497650, 1949640830443697954, 1850711172415772306, 0, 1706860493709849470, 1418630358328389902, 1008555659928532466, 936243434635654346, 1526716620577698550, 1184443281077891222, 17, 711063539367801986, 1598421632370177394, 0, 295, 295, 1571752685093155502, 295, 1053284230982792578, 295, 1220137370876114074, 295, 931, 295, 1508702333326750334, 1472673639420621278, 931, 295, 1161573026534257794, 1152530780379935770, 979, 295, 1400413254391428038, 295, 979, 295, 13, 295, 931, 295, 1346378906537554838, 1328285497868415790, 931, 295, 1098293744572036466, 1080244290573038866, 1625672263476965886, 1219635478773012322, 917929531229074994, 1219960994260841722, 1382407180157285570, 1044487984012849878, 1418559534703571310, 1008045461266462482, 710790431280985586, 1035313495597380794, 3683941208046048314, 2741968242198020102, 2093738427213367058, 0, 1301535952635155430, 864537581868544470, 846021427914864314, 548713707262178714, 3656469905731688386, 0, 4340241312641979514, 4187154213182877702, 2895634247063053474, 0, 3220071166507261982, 4483879378934706182, 979, 295, 1760903577586209422, 1661815684255969718, 3192970524315779078, 2778296319828615174, 3786748840574755322, 3669316858707329030, 1616788552853459310, 2688285037055434758, 979, 979, 2643178865428324358, 3687111096978916346, 3596727049573167726, 2301317786635997190, 3944030219446947846, 2895810383956665262, 2157000340798558214, 2193126143303217158, 4610201637783474630, 13, 4100817740067374186, 2057102700267365522, 2868339971137159350, 2944949542502701682, 0, 1696849913623918426, 0, 979, 295, 13, 1282950168353698954, 979, 295, 13, 1062053678363440626, 295, 13, 1228915811909891178, 979, 295, 13, 1025981021104895474, 979, 979, 13, 979, 979, 979, 13, 979, 13, 1580152147440153682, 13, 1124668460819527546, 13, 1552857870992963314, 1124998314475713882, 1382116909289214926, 13, 899576440490358586, 13, 13, 13, 13, 1327189706805901106, 13, 13, 2147113119656285626, 3719784501451167482, 3157019137978785830, 2291448210090248234, 0, 1498981801366050418, 963062242096256162, 13, 710517615209871090, 990004674687792602, 1976169848072320298] ++ tail) = some tail from by
      intro tail
      rfl) suffix17325
  | decide +kernel

theorem ok_root_10_4_5 : run_root_10_4 T5_5 suffix17325 = some suffix17438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_5 ([0, 0, 1, 2174206893960089606, 1, 2030100605207351302, 0, 1346159799183585286, 1, 891005523527201710, 854792322238378662, 1174961561169424390, 665825619644248950, 2629126935521783814, 1165298812843979094, 1553298517114482878, 1, 854659663751279906, 818442111635420202, 1174740701066294222, 1143057534911771310, 990031947788972502, 962711682419781902, 1355166607873142870, 647529359871046898, 611320603823043594, 981094799224337310, 1498011564437532678, 2057068705111068678, 1, 1052924266992537606, 0, 3146338699715764230, 0, 295, 295, 295, 295, 295, 295, 1, 295, 295, 1, 4388569330730491910, 2011931794126450694, 295, 295, 1472083898065220374, 295, 3335136104996028842, 295, 1418075938482025166, 1705238444969275398, 2084424463871979526, 1741825536180047878, 1, 1, 3272034431600132102, 3843523730191843910, 1497579735855657454, 1832134082381738270, 1381277003944030526, 1272628530299007294, 2110017406049308678, 2435120479807361030, 0, 3141933649384853678, 1106329431846155110, 1444859818799002326, 1408576373311664582, 872387837301880434, 827141130041685378, 1160974437789463850, 1115767312939480098, 935596879729652734, 908285483417596702, 1264777500962058878, 1, 683289541246711362, 629053218302719330, 980856944136811778, 935663004828038150, 1160292638004327978, 1105950890805687586, 1408531585459811474, 1363236577005794190, 1034209440481261458, 871895385210091186, 13, 1142559920386733402, 953259065339803090, 907924534529619170, 1246481249686516802, 1201195037300355926, 791120613803505506, 682832273485067922, 13, 962468806381270338, 1371637404921753830, 1868021884654620966, 1903502072544407558, 2218903941023514630, 0, 773586134990058350, 521212834357442058, 466985307489695026, 836777034997822658, 782254281108485474, 602048637291198250, 953189775093788774, 1508041786587574278, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix17438
  | decide +kernel

theorem ok_root_10_4_6 : run_root_10_4 T5_6 suffix17438 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_6 ([0, 1398219803591700550] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4_7 : run_root_10_4 T5_7 suffix17440 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4_8 : run_root_10_4 T5_8 suffix17440 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4_9 : run_root_10_4 T5_9 suffix17440 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4_10 : run_root_10_4 T5_10 suffix17440 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4_11 : run_root_10_4 T5_11 suffix17440 = some suffix17440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17440
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix17128 = some suffix17440 := by
  have h12 : allH [] run_root_10_4 suffix17440 = some suffix17440 := rfl
  have h11 := prepend (f := run_root_10_4) ok_root_10_4_11 h12
  have h10 := prepend (f := run_root_10_4) ok_root_10_4_10 h11
  have h9 := prepend (f := run_root_10_4) ok_root_10_4_9 h10
  have h8 := prepend (f := run_root_10_4) ok_root_10_4_8 h9
  have h7 := prepend (f := run_root_10_4) ok_root_10_4_7 h8
  have h6 := prepend (f := run_root_10_4) ok_root_10_4_6 h7
  have h5 := prepend (f := run_root_10_4) ok_root_10_4_5 h6
  have h4 := prepend (f := run_root_10_4) ok_root_10_4_4 h5
  have h3 := prepend (f := run_root_10_4) ok_root_10_4_3 h4
  have h2 := prepend (f := run_root_10_4) ok_root_10_4_2 h3
  have h1 := prepend (f := run_root_10_4) ok_root_10_4_1 h2
  have h0 := prepend (f := run_root_10_4) ok_root_10_4_0 h1
  exact h0

theorem ok_root_10_5 : run_root_10 T4_5 suffix17440 = some suffix17444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 0, 1, 2290197415916711942] ++ tail) = some tail from by
      intro tail
      rfl) suffix17444
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix17444 = some suffix17446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([2903443564929216558, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix17446
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix17446 = some suffix17447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([2876351065701430834] ++ tail) = some tail from by
      intro tail
      rfl) suffix17447
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix17447 = some suffix17448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([2471548229095603026] ++ tail) = some tail from by
      intro tail
      rfl) suffix17448
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix17448 = some suffix17460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 2155896017849315286, 2686731436016217230, 2407596220133600250, 0, 1777558944951144446, 1088683643484106710, 701400935585116158, 2524575460741139790, 2155421029062061214, 1885266623719009630, 1399744431778430646] ++ tail) = some tail from by
      intro tail
      rfl) suffix17460
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix17460 = some suffix17483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 1885496546980569086, 1183189701185060862, 2695685859340607382, 5, 2245519410600414710, 1948221267979018046, 0, 1408009664730087422, 647156058239086590, 142753213011914750, 448857835263352830, 2344176630044561406, 2109761966997331966, 1777083476459876126, 1308647679624146942, 1416611819548180478, 988594143227031550, 1975373801283423830, 1588152194016849662, 1633100857053265918, 1218743448900898814, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17483
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix17483 = some suffix17485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17485
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14399 = some suffix17485 := by
  have h12 : allH [] run_root_10 suffix17485 = some suffix17485 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix17485 = some suffix17543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7382699170455462, 7663684806385230, 0, 0, 0, 0, 233215219721140946, 7363162042349930, 1228537125254621578, 368270432085293122, 21, 882041429166942538, 8167480643459026, 1245957787938371786, 818450075011455106, 0, 6923980237051962, 7521406036055626, 7082284418970826, 7609809204901474, 6386796296083778, 367430405826991986, 240811531636307426, 7485886866134834, 5759872347420322, 0, 0, 1759926696702462170, 1246551523898799898, 1543894652336973962, 800915063441847954, 1705527259809495026, 13, 1435513592440993706, 1768771168647505722, 0, 647537873037292534, 638078538464883126, 80295581125178254, 1201044937147799050, 862950051196957558, 1687636006804100378, 1417358809130594630, 683434445402527122, 358846149089555310, 1318529953548530850, 989697327729996086, 0, 871518180332270078, 0, 0, 2578216840731054086, 3434437823534944262, 2515430429649499698, 2209789680257404886, 1642494457160191814, 1552239631829835718, 1115706586703110142] ++ tail) = some tail from by
      intro tail
      rfl) suffix17543
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_2.v) T1_11 T2_2 L3 L4 L5 suffix0 = some suffix17543 := by
  have h12 : allH [] run_root suffix17543 = some suffix17543 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_02
