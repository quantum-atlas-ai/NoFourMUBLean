import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_02.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.l suffix6538 = some suffix6539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.l ([3225899659145701842] ++ tail) = some tail from by
      intro tail
      rfl) suffix6539
  | decide +kernel

theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.r suffix6539 = some suffix6540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.r ([3190661823303846418] ++ tail) = some tail from by
      intro tail
      rfl) suffix6540
  | decide +kernel

theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6540 = some suffix6642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.l ([0, 2982234825730001842, 3009585924795116582, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 9, 723, 723, 723, 723, 723, 723, 4022239733160295034, 3986588807363934962, 4130765559644026922, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 3090615963212458578, 9, 2955903944606373962, 0, 899, 899, 723, 723, 723, 899, 723, 723, 9, 899, 899, 899, 899, 723, 723, 3869495904246937946, 3824754276441676258, 4077043902404417218, 4041287371952158690, 2658454816290622558, 3608427451030928210, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6642
  | decide +kernel

theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.r suffix6642 = some suffix6743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.r ([0, 3027943027334982782, 9, 0, 731, 731, 723, 731, 723, 731, 723, 731, 899, 899, 723, 899, 899, 899, 723, 899, 9, 723, 731, 9, 731, 723, 731, 9, 899, 723, 899, 0, 731, 731, 731, 731, 731, 731, 731, 899, 899, 731, 731, 731, 731, 731, 731, 3941943902222170954, 3906275448664292234, 0, 723, 731, 723, 723, 899, 899, 723, 731, 899, 899, 723, 899, 899, 899, 723, 899, 3950339884681010446, 3914434164244847902, 723, 731, 4607811799138425794, 4589894071710907362, 723, 4608172086999898842, 899, 899, 723, 899, 899, 899, 723, 4599173838297627346, 4131815313932835554, 9, 0, 899, 899, 899, 723, 899, 899, 899, 9, 9, 3978535692144285898, 3924764879146678658, 2703754386117266614, 9, 3590724995996081066, 3582034172622232554, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6743
  | decide +kernel

theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_9 T2_2 T3_1 T4_4 T5_11 suffix857 = some suffix6743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_1 T4_4 T5_11 suffix858 = some suffix6743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1602)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6413)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

theorem ok_root_1_4 : run_root_1 T4_4 suffix49 = some suffix6743 := by
  have h12 : allH [] run_root_1_4 suffix6743 = some suffix6743 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_5.v).add v.v) T1_9 T2_2 T3_1 T4_5 v

theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix6743 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_0 ([0, 215984368199921662, 0, 13, 2182856043072514938, 13, 2426327499536861858, 3164315306146285658, 2975340043992590226, 0, 3353827130519487890, 2895141664822298906, 3416666418592126802, 3209738330705913354, 3629897052180088418, 3772679487178937818, 3556818967004795854, 2697255960647431394, 233383670678040574, 0, 1903386574908452590, 13, 2200870440085065558, 1597788313210170718, 3191099408904157754, 3101124173421832818, 2903097731607062898, 2092090269606154238, 3262822750631623886, 2839801045615516642, 2263991204338011206, 1678681582815153066, 1804991101713976314, 0, 2732339828718718302, 2030749602972290126, 3546998128151665058, 3407474500733909522, 3218525627022915674, 3002389518111984290, 2760316068863805682, 4069600402075179194, 3682669066968233642, 2506422002033339814, 1912500635713736398, 3591629821051419718, 3263262555156970362, 3137276114992593826, 9, 3556067457480751634, 3020996274216508250, 0, 2903511148138497890, 3345228949129155794, 2777190455458314866, 3390023051490466002] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_4 : run_root_1_5 T5_4 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_5 : run_root_1_5 T5_5 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix6799 = some suffix6799 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6799
  | decide +kernel

theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix6799 = some suffix6826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_10 ([0, 0, 21, 21, 7885593658130782, 7243426443224546, 0, 881423981392183302, 1705442060898934790, 2993206331150622726, 853893166949842950, 0, 935565311860105222, 1, 619856275326165910, 1299987779662332310, 224040456703721478, 0, 2155731697443028998, 1, 1, 1939295637542215686, 3344144405882015750, 2407687496208588806, 1660371180427149318, 502657130674619602, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6826
  | decide +kernel

theorem ok_root_1_5_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.l suffix6827 = some suffix6940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.l ([0, 21, 7725038714033666, 0, 731, 731, 21, 731, 723, 731, 723, 731, 731, 723, 723, 21, 7656637075494546, 7788449588033426, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 8267837273863458, 723, 731, 723, 585158709614457158, 8364774769603574, 8435083434464290, 723, 540281257763344566, 723, 756339467329744990, 723, 731, 723, 723, 723, 723, 723, 7960214074955474, 723, 723, 723, 723, 723, 8206092950839750, 8478411124187806, 21, 0, 731, 723, 723, 723, 21, 7410191231404514, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 21, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 21, 7814322387838714] ++ tail) = some tail from by
      intro tail
      rfl) suffix6940
  | decide +kernel

theorem ok_root_1_5_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.r suffix6940 = some suffix6995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.r ([0, 0, 731, 731, 731, 731, 731, 731, 8643925834013330, 0, 731, 612373855784710422, 731, 731, 731, 731, 8021726630033170, 731, 731, 161996631573967358, 279220998422263802, 8538139381807874, 7905439657438622, 7541986522176234, 0, 731, 731, 731, 731, 731, 731, 731, 731, 723, 731, 8258869105579498, 731, 731, 731, 723, 731, 731, 731, 7199574238878666, 731, 723, 731, 723, 731, 0, 731, 731, 731, 731, 8038240457336906] ++ tail) = some tail from by
      intro tail
      rfl) suffix6995
  | decide +kernel

theorem ok_root_1_5_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.l suffix6995 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.l ([7594046442759762] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_1_5_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.r suffix6996 = some suffix6996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6996
  | decide +kernel

theorem ok_root_1_5_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.l suffix6996 = some suffix7242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.l ([0, 0, 723, 723, 723, 335, 335, 723, 723, 723, 335, 335, 0, 723, 731, 2894983518082342918, 731, 723, 731, 335, 731, 2759911065786859526, 723, 731, 723, 731, 723, 723, 723, 723, 723, 723, 723, 723, 1044453497113797030, 3254492852976357854, 3173392874967401610, 0, 723, 723, 723, 335, 335, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 335, 723, 0, 723, 723, 723, 1751387457172602886, 335, 723, 723, 2732828144362102790, 723, 723, 723, 1886381191105986566, 335, 723, 723, 723, 723, 723, 723, 723, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 1561753062754836486, 1679224215210926086, 3353704561481281542, 3475415524952986046, 3156007595134656518, 0, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 8352886453347890, 0, 335, 0, 731, 723, 723, 723, 335, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 494558684545204230, 8269773179380954, 0, 335, 723, 335, 723, 335, 723, 0, 335, 723, 723, 723, 335, 335, 723, 335, 723, 723, 723, 335, 335, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7242
  | decide +kernel

theorem ok_root_1_5_11_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l suffix7243 = some suffix7263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7263
  | decide +kernel

theorem ok_root_1_5_11_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r suffix7263 = some suffix7264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r ([2228265874004166626] ++ tail) = some tail from by
      intro tail
      rfl) suffix7264
  | decide +kernel

theorem ok_root_1_5_11_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l suffix7264 = some suffix7264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7264
  | decide +kernel

theorem ok_root_1_5_11_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r suffix7264 = some suffix7264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7264
  | decide +kernel

theorem ok_root_1_5_11_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l suffix7264 = some suffix7265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l ([3110333683898099218] ++ tail) = some tail from by
      intro tail
      rfl) suffix7265
  | decide +kernel

theorem ok_root_1_5_11_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r suffix7265 = some suffix7266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7266
  | decide +kernel

theorem ok_root_1_5_11_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l suffix7266 = some suffix7266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7266
  | decide +kernel

theorem ok_root_1_5_11_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r suffix7266 = some suffix7266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7266
  | decide +kernel

theorem ok_root_1_5_11_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l suffix7266 = some suffix7297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l ([0, 731, 731, 1832531192014520326, 731, 731, 2813954278402916358, 2904087603116933126, 731, 731, 1940503371133345798, 2967023846024536070, 731, 2777872953841598470, 2840984715142725638, 731, 731, 731, 731, 723, 731, 731, 731, 723, 731, 1495, 731, 723, 731, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7297
  | decide +kernel

theorem ok_root_1_5_11_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r suffix7297 = some suffix7308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7308
  | decide +kernel

theorem ok_root_1_5_11_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l suffix7308 = some suffix7309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l ([1805922130028822534] ++ tail) = some tail from by
      intro tail
      rfl) suffix7309
  | decide +kernel

theorem ok_root_1_5_11_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r suffix7309 = some suffix7309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7309
  | decide +kernel

theorem ok_root_1_5_11_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l suffix7309 = some suffix7340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l ([0, 3475406729077793286, 731, 3417071040435413222, 13, 3610198058239857494, 13, 3511532283178754350, 3466461102457446878, 3426179437776699398, 3408129811878346910, 3637290024773464774, 3592236436271756086, 3592429950578209238, 13, 731, 731, 3475371544755978798, 731, 3700058944370242618, 731, 3637175675564086134, 13, 723, 731, 723, 3475450709593186782, 3727142114794050494, 3682114914588177426, 3664276438199096014, 3619240441891820342] ++ tail) = some tail from by
      intro tail
      rfl) suffix7340
  | decide +kernel

theorem ok_root_1_5_11_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r suffix7340 = some suffix7341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r ([3236592802945951170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7341
  | decide +kernel

theorem ok_root_1_5_11_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l suffix7341 = some suffix7342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l ([3155897446139036302] ++ tail) = some tail from by
      intro tail
      rfl) suffix7342
  | decide +kernel

theorem ok_root_1_5_11_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r suffix7342 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r ([3092706313632507026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_1_5_11_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l suffix7343 = some suffix7368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l ([0, 731, 731, 731, 731, 731, 731, 731, 731, 723, 731, 731, 731, 731, 731, 731, 731, 723, 731, 731, 731, 723, 731, 723, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7368
  | decide +kernel

theorem ok_root_1_5_11_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r suffix7368 = some suffix7369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r ([454859261036944374] ++ tail) = some tail from by
      intro tail
      rfl) suffix7369
  | decide +kernel

theorem ok_root_1_5_11_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l suffix7369 = some suffix7370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l ([702002997838121114] ++ tail) = some tail from by
      intro tail
      rfl) suffix7370
  | decide +kernel

theorem ok_root_1_5_11_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r suffix7370 = some suffix7371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r ([1507742710225005026] ++ tail) = some tail from by
      intro tail
      rfl) suffix7371
  | decide +kernel

theorem ok_root_1_5_11_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l suffix7371 = some suffix7395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l ([0, 731, 731, 13, 731, 731, 731, 731, 731, 731, 731, 13, 13, 731, 731, 731, 723, 731, 723, 731, 731, 731, 13, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7395
  | decide +kernel

theorem ok_root_1_5_11_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r suffix7395 = some suffix7396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r ([3029040191792597162] ++ tail) = some tail from by
      intro tail
      rfl) suffix7396
  | decide +kernel

theorem ok_root_1_5_11_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l suffix7396 = some suffix7397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l ([2831075322645817122] ++ tail) = some tail from by
      intro tail
      rfl) suffix7397
  | decide +kernel

theorem ok_root_1_5_11_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r suffix7397 = some suffix7398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7398
  | decide +kernel

theorem ok_root_1_5_11_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l suffix7398 = some suffix7431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l ([0, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7431
  | decide +kernel

theorem ok_root_1_5_11_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r suffix7431 = some suffix7461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7461
  | decide +kernel

theorem ok_root_1_5_11_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l suffix7461 = some suffix7477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l ([0, 891464008955339174, 723, 2823022500645396734, 723, 1211377697424720030, 723, 2859121881148473350, 723, 21, 723, 731, 723, 549436235709077390, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7477
  | decide +kernel

theorem ok_root_1_5_11_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r suffix7477 = some suffix7478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r ([1643431241143699266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7478
  | decide +kernel

theorem ok_root_1_5_11_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l suffix7478 = some suffix7511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l ([0, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 731, 723, 3700102924835329066, 723, 731, 723, 731, 723, 731, 723, 731, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7511
  | decide +kernel

theorem ok_root_1_5_11_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r suffix7511 = some suffix7543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r ([0, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731, 731] ++ tail) = some tail from by
      intro tail
      rfl) suffix7543
  | decide +kernel

theorem ok_root_1_5_11_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l suffix7543 = some suffix7544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l ([657068164588237922] ++ tail) = some tail from by
      intro tail
      rfl) suffix7544
  | decide +kernel

theorem ok_root_1_5_11_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r suffix7544 = some suffix7545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r ([3020411224747525770] ++ tail) = some tail from by
      intro tail
      rfl) suffix7545
  | decide +kernel

theorem ok_root_1_5_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.r suffix7242 = some suffix7545 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.r suffix7243 = some suffix7545
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_1_5_11_b5_b0
            · exact ok_root_1_5_11_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
            · exact ok_root_1_5_11_b5_b2
            · exact ok_root_1_5_11_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_1_5_11_b5_b4
            · exact ok_root_1_5_11_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
            · exact ok_root_1_5_11_b5_b6
            · exact ok_root_1_5_11_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_1_5_11_b5_b8
            · exact ok_root_1_5_11_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
            · exact ok_root_1_5_11_b5_b10
            · exact ok_root_1_5_11_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_1_5_11_b5_b12
            · exact ok_root_1_5_11_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
            · exact ok_root_1_5_11_b5_b14
            · exact ok_root_1_5_11_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
            · exact ok_root_1_5_11_b5_b16
            · exact ok_root_1_5_11_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
            · exact ok_root_1_5_11_b5_b18
            · exact ok_root_1_5_11_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7395)
            · exact ok_root_1_5_11_b5_b20
            · exact ok_root_1_5_11_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_1_5_11_b5_b22
            · exact ok_root_1_5_11_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_1_5_11_b5_b24
            · exact ok_root_1_5_11_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_1_5_11_b5_b26
            · exact ok_root_1_5_11_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_1_5_11_b5_b28
            · exact ok_root_1_5_11_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
            · exact ok_root_1_5_11_b5_b30
            · exact ok_root_1_5_11_b5_b31

theorem ok_root_1_5_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.l suffix7545 = some suffix7546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.l ([8819392631976046] ++ tail) = some tail from by
      intro tail
      rfl) suffix7546
  | decide +kernel

theorem ok_root_1_5_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.r suffix7546 = some suffix7547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7547
  | decide +kernel

theorem ok_root_1_5_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.l suffix7547 = some suffix7632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.l ([0, 197036880587215970, 53145992891438450, 405322954867085394, 0, 8567222507311782, 17, 723, 783458028191633414, 1008365184513675270, 17, 8813685103407366, 1125432506620751878, 1098533994121457670, 1282952725714247686, 723, 8109902350530034, 723, 723, 723, 723, 152251573194814642, 98305134739789042, 723, 270215633822822430, 723, 711321531175301126, 827808388084056070, 702094472159354886, 1624699247986843654, 1562027050860371974, 124539481168709530, 7621812633344202, 0, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 0, 723, 61656212454250682, 723, 7823994636490578, 723, 723, 723, 723, 286809805485135794, 250842581125593098, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 385466784168098434, 723, 723, 723, 723, 8039576234353238, 8294336455549862, 1255145297267163734, 1261007286275646238, 899778655970574342, 693088130837143558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7632
  | decide +kernel

theorem ok_root_1_5_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.r suffix7632 = some suffix7664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.r ([0, 0, 1495, 17, 1495, 1495, 1495, 1472579503616094214, 0, 7683385678240018, 1495, 731, 8487765193184394, 205876953604323426, 1486186194342417890, 1711365900887320274, 8787081589699254, 169337982586403690, 723, 731, 723, 7841414537402714, 367496366098463474, 1098876935022589678, 385730666623105858, 115945698352592874, 8013230333474930, 135106912286628626, 8601787293582658, 1026468868233766066, 1193453244950435706, 612489281240391998] ++ tail) = some tail from by
      intro tail
      rfl) suffix7664
  | decide +kernel

theorem ok_root_1_5_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.l suffix7664 = some suffix7665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.l ([26405277341515782] ++ tail) = some tail from by
      intro tail
      rfl) suffix7665
  | decide +kernel

theorem ok_root_1_5_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.r suffix7665 = some suffix7666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.r ([126099460821385806] ++ tail) = some tail from by
      intro tail
      rfl) suffix7666
  | decide +kernel

theorem ok_root_1_5_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.l suffix7667 = some suffix7696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.l ([0, 723, 723, 723, 723, 723, 723, 723, 723, 1, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7696
  | decide +kernel

theorem ok_root_1_5_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.r suffix7696 = some suffix7729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.r ([0, 723, 1495, 723, 1994379698407890950, 723, 723, 723, 2705701366959161350, 2084337530498162694, 2093432570474340358, 1, 2084381399403126790, 723, 2831758158696128518, 1, 1, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723, 723] ++ tail) = some tail from by
      intro tail
      rfl) suffix7729
  | decide +kernel

theorem ok_root_1_5_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.l suffix7729 = some suffix7730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.l ([2047944073177849862] ++ tail) = some tail from by
      intro tail
      rfl) suffix7730
  | decide +kernel

theorem ok_root_1_5_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.r suffix7730 = some suffix7731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.r ([2147273541381373958] ++ tail) = some tail from by
      intro tail
      rfl) suffix7731
  | decide +kernel

theorem ok_root_1_5_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.l suffix7731 = some suffix7732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.l ([3245583677256572934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7732
  | decide +kernel

theorem ok_root_1_5_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.r suffix7732 = some suffix7733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.r ([3547570399823966214] ++ tail) = some tail from by
      intro tail
      rfl) suffix7733
  | decide +kernel

theorem ok_root_1_5_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.l suffix7733 = some suffix7734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7734
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
