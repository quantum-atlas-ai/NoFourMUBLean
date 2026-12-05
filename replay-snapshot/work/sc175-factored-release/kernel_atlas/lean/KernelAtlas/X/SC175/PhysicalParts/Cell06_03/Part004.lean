import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_03.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_6 T2_3 T3_2 T4_3 T5_6 suffix312 = some suffix4831 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_3 T3_2 T4_3 T5_6 suffix313 = some suffix4831
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix733)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1293)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.l suffix4832 = some suffix4845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.l ([0, 2162936286355135510, 2315684985685679262, 2280179208367905786, 2396960661872581742, 2387452926986558394, 2180656522579680042, 2378243443429219366, 2486839561221577602, 2361050732532079370, 2675524707201063966, 2486716347283676130, 3323664624406215026] ++ tail) = some tail from by
      intro tail
      rfl) suffix4845
  | decide +kernel

theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.r suffix4845 = some suffix4846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.l T5_7.r ([3215578422714316186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4846
  | decide +kernel

theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.l suffix4846 = some suffix4941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.l ([0, 9, 9, 2027828198871407734, 834263638802941926, 9, 9, 2181117462836157526, 9, 9, 1208419362606228578, 3459238381853562018, 835134503551710398, 9, 973252203590210818, 3404729349273409234, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1379041237702800426, 1677087791673222466, 9, 9, 9, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 3589376693887858642, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1802669375528736014] ++ tail) = some tail from by
      intro tail
      rfl) suffix4941
  | decide +kernel

theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.r suffix4941 = some suffix4942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.l T4_3.r T5_7.r ([3351195627665523158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4942
  | decide +kernel

theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.l suffix4942 = some suffix4943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.l ([2621103331476855602] ++ tail) = some tail from by
      intro tail
      rfl) suffix4943
  | decide +kernel

theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.r suffix4943 = some suffix4943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4943
  | decide +kernel

theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.l suffix4943 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.l ([0, 2180489053147766078, 382905912213686678, 2918366677475269298, 1747950249634176734, 2288830251737816310, 1883958957844733238, 2891898825348225818, 17, 1982541560977301030, 17, 2152852561869208862, 17, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1206972675774882998, 2413938039774158046, 603490848502245542, 17, 2324481241916644542, 3323664426762508642, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 2513017077393096142, 17, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.r suffix5061 = some suffix5062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.l T3_2.r T4_3.r T5_7.r ([3197563100435686906] ++ tail) = some tail from by
      intro tail
      rfl) suffix5062
  | decide +kernel

theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.l suffix5062 = some suffix5066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.l ([0, 2514383869671643874, 2595075043637599138, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5066
  | decide +kernel

theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.r suffix5066 = some suffix5066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5066
  | decide +kernel

theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.l suffix5066 = some suffix5088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.l ([0, 9, 9, 9, 9, 2415330868705893218, 3463838343047944370, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 2586643250022456114, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5088
  | decide +kernel

theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.r suffix5088 = some suffix5089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.l T4_3.r T5_7.r ([3653261665435181990] ++ tail) = some tail from by
      intro tail
      rfl) suffix5089
  | decide +kernel

theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.l suffix5089 = some suffix5090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.l ([2738768307011197842] ++ tail) = some tail from by
      intro tail
      rfl) suffix5090
  | decide +kernel

theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.r suffix5090 = some suffix5090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5090
  | decide +kernel

theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.l suffix5090 = some suffix5178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.l ([0, 2388098336210033846, 2091265020485704934, 9, 17, 2162927125147950502, 17, 9, 2568070814595292398, 2307209207096548670, 2477946208841112662, 3422787427540933202, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 3508724548302280962, 2603528359421943110, 17, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 3323664147765533378, 2604279759928040454, 3306186044717669018, 2361559845347269654, 3396644327126997426, 2675919831441611974, 17, 2361102929248656662, 3288022009606314834] ++ tail) = some tail from by
      intro tail
      rfl) suffix5178
  | decide +kernel

theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.r suffix5178 = some suffix5179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.l T2_3.r T3_2.r T4_3.r T5_7.r ([3413735728097748914] ++ tail) = some tail from by
      intro tail
      rfl) suffix5179
  | decide +kernel

theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.l suffix5179 = some suffix5198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.l ([0, 13, 2504801835882895058, 13, 2639540388302432362, 2900687594708949162, 2873982416341440234, 4418039274282221686, 3026427709783210410, 2927480494029535506, 3859592936883995794, 13, 3117928706067537926, 13, 3734091019866218638, 3406343040583950342, 13, 3760980675874799798, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5198
  | decide +kernel

theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.r suffix5198 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.l T5_7.r ([3342760658685984774] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.l suffix5199 = some suffix5421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.l ([0, 2127066816253153902, 3653697474811486214, 1579419913240215566, 3325787012520673286, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 263, 263, 263, 263, 4174845081752216278, 263, 263, 263, 263, 263, 263, 4084957576085700614, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1677999498099175430, 263, 263, 263, 263, 290221651837923442, 263, 263, 263, 263, 1144889889992175766, 1533325001369162246, 3924018516354490374, 1020428489441723090, 3564609210474110982, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 4508172388442578950, 0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 0, 263, 9, 263, 263, 263, 263, 263, 263, 263, 1, 9, 263, 263, 263, 9, 263, 263, 263, 263, 1150678134679814150, 552222090635022342, 1298685958483001626, 1, 380448150343970822, 1, 1569842281427320838, 1, 881353831565488134, 1, 0, 1461088224475537562, 1, 263, 1, 263, 263, 263, 263, 1708961950120558598, 1, 263, 1762881412209164294, 263, 263, 263, 263, 1, 1, 1, 1, 3788735972858466310, 13, 3370744881025323014, 1, 1, 1, 1398806779095314438, 1, 1934062941785583722, 1, 263, 1, 3726097754991853574, 0, 263, 1, 7488657307799594, 1, 263, 263, 263, 263, 263, 263, 263, 898849187958247430, 263, 263, 263, 263, 1, 1, 1, 263, 1, 2642493078497103878, 1, 971294277326254086, 1, 2939844072178167814, 1, 263, 263, 263, 263, 1785218690827456518] ++ tail) = some tail from by
      intro tail
      rfl) suffix5421
  | decide +kernel

theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.r suffix5421 = some suffix5422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.l T4_3.r T5_7.r ([3208333443581067270] ++ tail) = some tail from by
      intro tail
      rfl) suffix5422
  | decide +kernel

theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.l suffix5422 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.l ([0, 13, 13, 2936355605315279418, 3562355335238133466, 2954369788716092090, 13, 13, 3449942029929293066, 4246902555481178478, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.r suffix5433 = some suffix5433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5433
  | decide +kernel

theorem ok_root_2_3_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix5434 = some suffix5451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5451
  | decide +kernel

theorem ok_root_2_3_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix5451 = some suffix5452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r ([3724485067634959334] ++ tail) = some tail from by
      intro tail
      rfl) suffix5452
  | decide +kernel

theorem ok_root_2_3_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix5452 = some suffix5472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5472
  | decide +kernel

theorem ok_root_2_3_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix5472 = some suffix5473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r ([1085376245747904810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5473
  | decide +kernel

theorem ok_root_2_3_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix5473 = some suffix5474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l ([2531286870514182674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5474
  | decide +kernel

theorem ok_root_2_3_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix5474 = some suffix5474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5474
  | decide +kernel

theorem ok_root_2_3_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix5474 = some suffix5481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5481
  | decide +kernel

theorem ok_root_2_3_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix5481 = some suffix5482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r ([3607391579765687222] ++ tail) = some tail from by
      intro tail
      rfl) suffix5482
  | decide +kernel

theorem ok_root_2_3_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix5482 = some suffix5515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5515
  | decide +kernel

theorem ok_root_2_3_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix5515 = some suffix5516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r ([3832571184283174082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5516
  | decide +kernel

theorem ok_root_2_3_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix5516 = some suffix5549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5549
  | decide +kernel

theorem ok_root_2_3_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix5549 = some suffix5577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5577
  | decide +kernel

theorem ok_root_2_3_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix5577 = some suffix5578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l ([2684154128775564082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5578
  | decide +kernel

theorem ok_root_2_3_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix5578 = some suffix5579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r ([3499304888638793530] ++ tail) = some tail from by
      intro tail
      rfl) suffix5579
  | decide +kernel

theorem ok_root_2_3_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix5579 = some suffix5612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5612
  | decide +kernel

theorem ok_root_2_3_7_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix5612 = some suffix5631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5631
  | decide +kernel

theorem ok_root_2_3_7_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix5631 = some suffix5632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.l ([1586502917704913750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5632
  | decide +kernel

theorem ok_root_2_3_7_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix5632 = some suffix5633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.l T5_7.l.r ([3887423533347868678] ++ tail) = some tail from by
      intro tail
      rfl) suffix5633
  | decide +kernel

theorem ok_root_2_3_7_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix5633 = some suffix5646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 2362835576366821934, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5646
  | decide +kernel

theorem ok_root_2_3_7_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix5646 = some suffix5647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.l T4_3.r.r T5_7.l.r ([3460456097179234310] ++ tail) = some tail from by
      intro tail
      rfl) suffix5647
  | decide +kernel

theorem ok_root_2_3_7_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix5647 = some suffix5648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5648
  | decide +kernel

theorem ok_root_2_3_7_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix5648 = some suffix5648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5648
  | decide +kernel

theorem ok_root_2_3_7_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix5648 = some suffix5649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.l ([2163324213245007130] ++ tail) = some tail from by
      intro tail
      rfl) suffix5649
  | decide +kernel

theorem ok_root_2_3_7_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix5649 = some suffix5650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.l T3_2.r.r T4_3.r.r T5_7.l.r ([3752386075750494214] ++ tail) = some tail from by
      intro tail
      rfl) suffix5650
  | decide +kernel

theorem ok_root_2_3_7_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix5650 = some suffix5682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 13, 263, 263, 263, 263, 263, 263, 4319707262763585542, 219, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5682
  | decide +kernel

theorem ok_root_2_3_7_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix5682 = some suffix5683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.l T5_7.l.r ([4094527239090929670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5683
  | decide +kernel

theorem ok_root_2_3_7_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix5683 = some suffix5716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5716
  | decide +kernel

theorem ok_root_2_3_7_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix5716 = some suffix5739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.l T4_3.r.r T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5739
  | decide +kernel

theorem ok_root_2_3_7_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix5739 = some suffix5759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 13, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5759
  | decide +kernel

theorem ok_root_2_3_7_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix5759 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.l T5_7.l.r ([4102787401278825078] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_2_3_7_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix5760 = some suffix5792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5792
  | decide +kernel

theorem ok_root_2_3_7_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix5792 = some suffix5809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_3.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.r T2_3.l.r T3_2.r.r T4_3.r.r T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5809
  | decide +kernel

theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.l suffix5433 = some suffix5809 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.l suffix5434 = some suffix5809
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5631)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5482)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5473)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5451)
            · exact ok_root_2_3_7_b22_b0
            · exact ok_root_2_3_7_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_2_3_7_b22_b2
            · exact ok_root_2_3_7_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
            · exact ok_root_2_3_7_b22_b4
            · exact ok_root_2_3_7_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5481)
            · exact ok_root_2_3_7_b22_b6
            · exact ok_root_2_3_7_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
            · exact ok_root_2_3_7_b22_b8
            · exact ok_root_2_3_7_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5549)
            · exact ok_root_2_3_7_b22_b10
            · exact ok_root_2_3_7_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_2_3_7_b22_b12
            · exact ok_root_2_3_7_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
            · exact ok_root_2_3_7_b22_b14
            · exact ok_root_2_3_7_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5650)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5632)
            · exact ok_root_2_3_7_b22_b16
            · exact ok_root_2_3_7_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_2_3_7_b22_b18
            · exact ok_root_2_3_7_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5648)
            · exact ok_root_2_3_7_b22_b20
            · exact ok_root_2_3_7_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5649)
            · exact ok_root_2_3_7_b22_b22
            · exact ok_root_2_3_7_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5682)
            · exact ok_root_2_3_7_b22_b24
            · exact ok_root_2_3_7_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_2_3_7_b22_b26
            · exact ok_root_2_3_7_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
            · exact ok_root_2_3_7_b22_b28
            · exact ok_root_2_3_7_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5792)
            · exact ok_root_2_3_7_b22_b30
            · exact ok_root_2_3_7_b22_b31

theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.r suffix5809 = some suffix5810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_6.r T2_3.l T3_2.r T4_3.r T5_7.r ([3643938475627806726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5810
  | decide +kernel

theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.l suffix5810 = some suffix5827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.l ([0, 3045153991131404474, 3090624831863920442, 3206676930594085362, 3098994782123333954, 4057751063238530346, 3262121561850648434, 3189514709845940546, 4112594969302360070, 3699304899312173062, 4102787814751626006, 4328459845135409158, 4220785963932311558, 3996814346668302342, 4607234387397333670, 4608077768977977510, 4446062247506018310] ++ tail) = some tail from by
      intro tail
      rfl) suffix5827
  | decide +kernel

theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.r suffix5827 = some suffix5827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_6.r T2_3.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5827
  | decide +kernel

theorem ok_root_2_3_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.l suffix5828 = some suffix5829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.l ([2037960547429778282] ++ tail) = some tail from by
      intro tail
      rfl) suffix5829
  | decide +kernel

theorem ok_root_2_3_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.r suffix5829 = some suffix5830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.l T5_7.l.r ([4221413820600991750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5830
  | decide +kernel

theorem ok_root_2_3_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.l suffix5830 = some suffix5831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.l ([1533961494047646726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5831
  | decide +kernel

theorem ok_root_2_3_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.r suffix5831 = some suffix5832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.l T4_3.r.r T5_7.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5832
  | decide +kernel

theorem ok_root_2_3_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.l suffix5832 = some suffix5865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 2991562433300011698, 9, 263, 9, 263, 263, 263, 263, 263, 4607514621288440678, 263, 263, 219, 263, 219, 263, 219, 4607769244439778270, 219, 4311370931446719238, 219, 263, 219, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5865
  | decide +kernel

theorem ok_root_2_3_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.r suffix5865 = some suffix5866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.l T5_7.l.r ([4553550754149859718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5866
  | decide +kernel

theorem ok_root_2_3_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.l suffix5866 = some suffix5898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 9, 2732427140939662730, 9, 219, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix5898
  | decide +kernel

theorem ok_root_2_3_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.r suffix5898 = some suffix5899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_6.r.l T2_3.r.l T3_2.l.r T4_3.r.r T5_7.l.r ([4149566834588123142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5899
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_03
