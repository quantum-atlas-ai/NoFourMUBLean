import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_2_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_2.v).add T5_4.v) T1_10 T2_1 T3_10 T4_2 T5_4 suffix2237 = some suffix4418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_1 T3_10 T4_2 T5_4 suffix2238 = some suffix4418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2977)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_10_2_4_b0
            · exact ok_root_10_2_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_10_2_4_b2
            · exact ok_root_10_2_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2710)
            · exact ok_root_10_2_4_b4
            · exact ok_root_10_2_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2720)
            · exact ok_root_10_2_4_b6
            · exact ok_root_10_2_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2728)
            · exact ok_root_10_2_4_b8
            · exact ok_root_10_2_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
            · exact ok_root_10_2_4_b10
            · exact ok_root_10_2_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
            · exact ok_root_10_2_4_b12
            · exact ok_root_10_2_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2965)
            · exact ok_root_10_2_4_b14
            · exact ok_root_10_2_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3581)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
            · exact ok_root_10_2_4_b16
            · exact ok_root_10_2_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
            · exact ok_root_10_2_4_b18
            · exact ok_root_10_2_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3582)
            · exact ok_root_10_2_4_b20
            · exact ok_root_10_2_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3615)
            · exact ok_root_10_2_4_b22
            · exact ok_root_10_2_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
            · exact ok_root_10_2_4_b24
            · exact ok_root_10_2_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
            · exact ok_root_10_2_4_b26
            · exact ok_root_10_2_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4243)
            · exact ok_root_10_2_4_b28
            · exact ok_root_10_2_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_10_2_4_b30
            · exact ok_root_10_2_4_b31

theorem ok_root_10_2_5 : run_root_10_2 T5_5 suffix4418 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_5 ([0, 0, 6221871653509386, 1396123068676221618, 0, 1909533606098561546, 3260614572453767106, 1094382280206596322, 17, 17, 1774425137066953410, 4774340549188466, 0, 482788660601682618, 5965635112630658, 17, 13516678323149902, 0, 4994999074133786, 2801246715319019890, 1179950021058562650, 364948065539131818, 0, 6458267970189434, 5459602908486290, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_6 : run_root_10_2 T5_6 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_7 : run_root_10_2 T5_7 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_8 : run_root_10_2 T5_8 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_9 : run_root_10_2 T5_9 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_10 : run_root_10_2 T5_10 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2_11 : run_root_10_2 T5_11 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2185 = some suffix4445 := by
  have h12 : allH [] run_root_10_2 suffix4445 = some suffix4445 := rfl
  have h11 := prepend (f := run_root_10_2) ok_root_10_2_11 h12
  have h10 := prepend (f := run_root_10_2) ok_root_10_2_10 h11
  have h9 := prepend (f := run_root_10_2) ok_root_10_2_9 h10
  have h8 := prepend (f := run_root_10_2) ok_root_10_2_8 h9
  have h7 := prepend (f := run_root_10_2) ok_root_10_2_7 h8
  have h6 := prepend (f := run_root_10_2) ok_root_10_2_6 h7
  have h5 := prepend (f := run_root_10_2) ok_root_10_2_5 h6
  have h4 := prepend (f := run_root_10_2) ok_root_10_2_4 h5
  have h3 := prepend (f := run_root_10_2) ok_root_10_2_3 h4
  have h2 := prepend (f := run_root_10_2) ok_root_10_2_2 h3
  have h1 := prepend (f := run_root_10_2) ok_root_10_2_1 h2
  have h0 := prepend (f := run_root_10_2) ok_root_10_2_0 h1
  exact h0

noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_10.v).add T4_3.v).add v.v) T1_10 T2_1 T3_10 T4_3 v

theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix4445 = some suffix4445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4445
  | decide +kernel

theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix4445 = some suffix4446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_2 ([3557752832775953998] ++ tail) = some tail from by
      intro tail
      rfl) suffix4446
  | decide +kernel

theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix4446 = some suffix4492 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_3 ([0, 0, 9, 9, 4051756788524226810, 3128944526238304642, 0, 3736940255573022442, 3952686436200749162, 4097100682413537090, 3084225352521795906, 3201274867879421930, 3700414385781479402, 3048689463128979674, 1823507169582771162, 0, 4159227307342437138, 3934047240594659906, 4285847169249843538, 3583539730455305286, 3462175559672588762, 3735396048814742282, 3970049516308011594, 3780783063592607438, 3601430940713290490, 2822742357653138854, 0, 3744913571528579482, 4051571916597631154, 3601805006795185230, 3575038358089128362, 5, 3844362267814533178, 3227896338880404202, 3746606410184612178, 3609383186053732970, 3816927077785934258, 3465619154227174702, 3934881902703418406, 5, 5, 3236014841525181418, 3610508475462851306, 3526315476618299790, 1959062295226388110, 2769710038671715406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4492
  | decide +kernel

theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.l suffix4493 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.l ([0, 9, 3592653363295159946, 3601704706223932714, 9, 2723805552607151634, 3871436761310435474, 3943415405259601794, 9, 9, 0, 203, 203, 203, 203, 203, 203, 203, 9, 4105756192566212602, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3880787016783091410, 3934874373165405538, 0, 9, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 9, 203, 1175, 203, 203, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 9, 3057010275071788602] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_10_3_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.r suffix4594 = some suffix4696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.l T5_4.r ([0, 9, 9, 3610778082334974822, 2597784099676947602, 4042398114916546058, 4159342532432651270, 3826664802446836954, 3925770623046410966, 0, 203, 203, 9, 9, 9, 9, 9, 203, 203, 203, 203, 203, 203, 203, 203, 1951483601492727210, 9, 3002844183349658622, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3943345672607081150, 3997986572528149350, 4097145238405398710, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 0, 203, 203, 203, 203, 2328245120550367670, 203, 203, 203, 203, 203, 203, 2985040830942913658, 2886076215983694374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4696
  | decide +kernel

theorem ok_root_10_3_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.l suffix4696 = some suffix4697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.l ([3191480658817787970] ++ tail) = some tail from by
      intro tail
      rfl) suffix4697
  | decide +kernel

theorem ok_root_10_3_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.r suffix4697 = some suffix4698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_3.r T5_4.r ([3218616803360318738] ++ tail) = some tail from by
      intro tail
      rfl) suffix4698
  | decide +kernel

theorem ok_root_10_3_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.l suffix4698 = some suffix4703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.l ([0, 9, 1949501942177434010, 1607298850911008914, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4703
  | decide +kernel

theorem ok_root_10_3_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.r suffix4703 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.l T5_4.r ([0, 1868059269072623626, 1480741076824995490, 9, 9, 1143516222021342986, 809977360135746930, 1994652708567700914, 1697564847131743142, 440769207097882754] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_10_3_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.l suffix4713 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_10_3_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.r suffix4713 = some suffix4714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_3.r T5_4.r ([2579219429957846826] ++ tail) = some tail from by
      intro tail
      rfl) suffix4714
  | decide +kernel

theorem ok_root_10_3_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.l suffix4714 = some suffix4858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.l ([0, 3718987584333698426, 3701070149006128022, 2661019057794205298, 2471999986638988490, 4069806698167015226, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 4115168020690056674, 4160279007092937710, 0, 3165519127701521594, 203, 203, 203, 203, 3219659217692009538, 203, 203, 2013107057899349162, 3566119837024437666, 203, 3476144459766695130, 203, 2220193269619893890, 203, 2499337436298413450, 203, 3701324797616887074, 203, 3566295767474971746, 203, 2121193302885082674, 203, 2445435029797905698, 203, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3093267753329116850, 2967290280864040186, 3781541009364620978, 3889742179052033178, 4268462215486510290, 4259578410667618910, 0, 3255846597788377838, 3881565823202423938, 3809569887715160982, 3701483118701540318, 3647501555953918742, 2076157409849853418, 1877999034927990090, 17, 2265308722989884498, 4034873375162815166, 3809728148670321246, 1859984773999920370, 17, 0, 203, 203, 203, 203, 1823955968240485350, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3872787812051259822, 203, 3737758592872206686, 203, 1652819208413267018, 203, 2103179256865031022, 203, 3030648581852128658, 2796699114784236302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4858
  | decide +kernel

theorem ok_root_10_3_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.r suffix4858 = some suffix4929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.l T5_4.r ([0, 2219965760907362958, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3646275223446184302, 4223461652509356326, 3781901923713990662, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1679349612016635910, 2814335255524467334, 2553135436690882566, 3664535912710648422, 3989336045057265686, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1107313003414421510, 2445453700289118294, 2120648968217796614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4929
  | decide +kernel

theorem ok_root_10_3_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.l suffix4929 = some suffix4932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.l ([0, 3129393376091251778, 3084779764081263230] ++ tail) = some tail from by
      intro tail
      rfl) suffix4932
  | decide +kernel

theorem ok_root_10_3_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.r suffix4932 = some suffix4933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_3.r T5_4.r ([3075174873302450182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4933
  | decide +kernel

theorem ok_root_10_3_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.l suffix4933 = some suffix4942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.l ([0, 1292530404480190802, 792630983474485202, 2048915462823847866, 1733839522437920314, 819652487201826978, 234184647573427994, 1625796957570893594, 1265509107858838922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4942
  | decide +kernel

theorem ok_root_10_3_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.r suffix4942 = some suffix4952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.l T5_4.r ([0, 234132059566634482, 251548530559153354, 1400617302444504154, 1044833129702838846, 8370875493496842, 8635436897105314, 8204591967286450, 891710510829482934, 504365939182006710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4952
  | decide +kernel

theorem ok_root_10_3_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.l suffix4952 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.l ([2273594530746320906] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_10_3_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.r suffix4953 = some suffix4954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_3.r T5_4.r ([1643565863996535614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4954
  | decide +kernel

theorem ok_root_10_3_4_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l suffix4955 = some suffix4956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l ([4249079603781442202] ++ tail) = some tail from by
      intro tail
      rfl) suffix4956
  | decide +kernel

theorem ok_root_10_3_4_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r suffix4956 = some suffix4989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r ([0, 1175, 1051, 1175, 1051, 1175, 203, 1175, 1051, 203, 203, 203, 203, 203, 203, 203, 203, 1051, 1051, 1175, 1051, 1175, 1051, 1175, 1051, 203, 203, 1175, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix4989
  | decide +kernel

theorem ok_root_10_3_4_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l suffix4989 = some suffix4990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l ([4123576802151479530] ++ tail) = some tail from by
      intro tail
      rfl) suffix4990
  | decide +kernel

theorem ok_root_10_3_4_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r suffix4990 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r ([4249581083802736586] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_10_3_4_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l suffix4991 = some suffix4992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l ([3452530746752961482] ++ tail) = some tail from by
      intro tail
      rfl) suffix4992
  | decide +kernel

theorem ok_root_10_3_4_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r suffix4992 = some suffix5022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r ([0, 1175, 1175, 1175, 1175, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 1051, 1175, 1051, 1175, 1175, 1175, 1175, 203, 203, 203, 203, 1175, 203, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5022
  | decide +kernel

theorem ok_root_10_3_4_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l suffix5022 = some suffix5023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5023
  | decide +kernel

theorem ok_root_10_3_4_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r suffix5023 = some suffix5034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 1175, 1175, 1175, 203, 1175, 1175, 1175, 203, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5034
  | decide +kernel

theorem ok_root_10_3_4_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l suffix5034 = some suffix5067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l ([0, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 4258271796521866874, 203, 203, 203, 1175, 203, 1175, 203, 1175, 1175, 1175, 203, 1175, 203, 1175, 203, 4050727801689479074, 203, 1175, 203, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5067
  | decide +kernel

theorem ok_root_10_3_4_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r suffix5067 = some suffix5100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5100
  | decide +kernel

theorem ok_root_10_3_4_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l suffix5100 = some suffix5101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l ([4411895414135986274] ++ tail) = some tail from by
      intro tail
      rfl) suffix5101
  | decide +kernel

theorem ok_root_10_3_4_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r suffix5101 = some suffix5134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r ([0, 203, 203, 9, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 4519779968045028610, 4564798423705851026, 203, 203, 4538348433945449522, 203, 203, 203, 4483698325899449602, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5134
  | decide +kernel

theorem ok_root_10_3_4_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l suffix5134 = some suffix5165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l ([0, 1175, 203, 1175, 203, 1175, 203, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 1175, 1175, 1175, 203, 1175, 203, 1175, 203, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5165
  | decide +kernel

theorem ok_root_10_3_4_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r suffix5165 = some suffix5198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5198
  | decide +kernel

theorem ok_root_10_3_4_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l suffix5198 = some suffix5214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l ([0, 203, 9, 203, 9, 203, 1175, 1175, 1175, 1175, 1175, 203, 1175, 1175, 203, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5214
  | decide +kernel

theorem ok_root_10_3_4_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r suffix5214 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_10_3_4_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l suffix5244 = some suffix5245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.l ([3924142788811168706] ++ tail) = some tail from by
      intro tail
      rfl) suffix5245
  | decide +kernel

theorem ok_root_10_3_4_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r suffix5245 = some suffix5274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.l T5_4.l.r ([0, 1051, 1051, 1051, 1051, 1051, 1051, 1175, 1051, 1051, 1051, 979, 1051, 1175, 1051, 1175, 1051, 1051, 1051, 1051, 1051, 979, 979, 979, 979, 979, 979, 979, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix5274
  | decide +kernel

theorem ok_root_10_3_4_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l suffix5274 = some suffix5275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.l ([4213041813319064226] ++ tail) = some tail from by
      intro tail
      rfl) suffix5275
  | decide +kernel

theorem ok_root_10_3_4_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r suffix5275 = some suffix5292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_3.l.r T5_4.l.r ([0, 1051, 1051, 4086668775158454154, 1051, 4276154425443096114, 1175, 1051, 4528822265546020338, 4564771975129470338, 1051, 979, 979, 979, 979, 979, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix5292
  | decide +kernel

theorem ok_root_10_3_4_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l suffix5292 = some suffix5293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.l ([3843173759771418622] ++ tail) = some tail from by
      intro tail
      rfl) suffix5293
  | decide +kernel

theorem ok_root_10_3_4_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r suffix5293 = some suffix5319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.l T5_4.l.r ([0, 1175, 1051, 1175, 1051, 1175, 1175, 1175, 1051, 1175, 1051, 1175, 1175, 1175, 1175, 1051, 1051, 1175, 1175, 1051, 979, 979, 1175, 1175, 1175, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix5319
  | decide +kernel

theorem ok_root_10_3_4_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l suffix5319 = some suffix5320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.l ([3790335576760122470] ++ tail) = some tail from by
      intro tail
      rfl) suffix5320
  | decide +kernel

theorem ok_root_10_3_4_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r suffix5320 = some suffix5338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_3.l.r T5_4.l.r ([0, 1051, 1175, 1175, 1051, 1175, 1175, 1175, 1175, 1175, 1051, 979, 979, 1175, 979, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5338
  | decide +kernel

theorem ok_root_10_3_4_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l suffix5338 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.l ([0, 1175, 1175, 1175, 979, 1175, 1175, 1175, 1175, 1175, 1175, 3888307815504156802, 1175, 1175, 1175, 1175, 1175, 979, 979, 979, 979, 5, 979, 3752971042608388402, 979, 1175, 979, 1175, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_10_3_4_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r suffix5367 = some suffix5400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.l T5_4.l.r ([0, 979, 203, 979, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 203, 979, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5400
  | decide +kernel

theorem ok_root_10_3_4_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l suffix5400 = some suffix5401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.l ([4041948931045726690] ++ tail) = some tail from by
      intro tail
      rfl) suffix5401
  | decide +kernel

theorem ok_root_10_3_4_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r suffix5401 = some suffix5434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_3.l.r T5_4.l.r ([0, 979, 979, 4240143134752773746, 4276136790387070506, 979, 203, 1175, 4519700743095063914, 979, 203, 4222102296521086570, 4258104748235822618, 203, 203, 4429619808543184346, 203, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 203, 979, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix5434
  | decide +kernel

theorem ok_root_10_3_4_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l suffix5434 = some suffix5455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.l ([0, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 979, 1175, 1175, 1175, 979, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5455
  | decide +kernel

theorem ok_root_10_3_4_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r suffix5455 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 979, 979, 979, 979, 1175, 1175, 1175, 979, 979, 203, 979, 203, 1175, 203, 979, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_10_3_4_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l suffix5488 = some suffix5507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.l ([0, 1175, 1175, 1175, 1175, 1175, 4214268833357624978, 1175, 1175, 1175, 1175, 979, 1175, 1175, 1175, 979, 979, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5507
  | decide +kernel

theorem ok_root_10_3_4_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r suffix5507 = some suffix5540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 1175, 203, 1175, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203, 979, 979, 979, 979, 979, 979, 1175, 979, 979, 203, 979, 203, 979, 203, 979, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5540
  | decide +kernel

theorem ok_root_10_3_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.l suffix4954 = some suffix5540 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_3.l T5_4.l suffix4955 = some suffix5540
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5034)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_10_3_4_b16_b0
            · exact ok_root_10_3_4_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4990)
            · exact ok_root_10_3_4_b16_b2
            · exact ok_root_10_3_4_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
            · exact ok_root_10_3_4_b16_b4
            · exact ok_root_10_3_4_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5023)
            · exact ok_root_10_3_4_b16_b6
            · exact ok_root_10_3_4_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5067)
            · exact ok_root_10_3_4_b16_b8
            · exact ok_root_10_3_4_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5101)
            · exact ok_root_10_3_4_b16_b10
            · exact ok_root_10_3_4_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5165)
            · exact ok_root_10_3_4_b16_b12
            · exact ok_root_10_3_4_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_10_3_4_b16_b14
            · exact ok_root_10_3_4_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_10_3_4_b16_b16
            · exact ok_root_10_3_4_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5275)
            · exact ok_root_10_3_4_b16_b18
            · exact ok_root_10_3_4_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_10_3_4_b16_b20
            · exact ok_root_10_3_4_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_10_3_4_b16_b22
            · exact ok_root_10_3_4_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
            · exact ok_root_10_3_4_b16_b24
            · exact ok_root_10_3_4_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5401)
            · exact ok_root_10_3_4_b16_b26
            · exact ok_root_10_3_4_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5455)
            · exact ok_root_10_3_4_b16_b28
            · exact ok_root_10_3_4_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_3_4_b16_b30
            · exact ok_root_10_3_4_b16_b31

theorem ok_root_10_3_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix5541 = some suffix5574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l ([0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 203, 203, 203, 203, 203, 203, 203, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 1051, 203, 1051, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5574
  | decide +kernel

theorem ok_root_10_3_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix5574 = some suffix5591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r ([0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix5591
  | decide +kernel

theorem ok_root_10_3_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix5591 = some suffix5612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l ([0, 1051, 1051, 203, 1051, 203, 203, 9, 9, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 203, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix5612
  | decide +kernel

theorem ok_root_10_3_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix5612 = some suffix5613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r ([4465420181552591862] ++ tail) = some tail from by
      intro tail
      rfl) suffix5613
  | decide +kernel

theorem ok_root_10_3_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix5613 = some suffix5646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l ([0, 1051, 1051, 1051, 1051, 1175, 2432826539121355490, 1175, 9, 203, 203, 203, 203, 203, 203, 203, 203, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix5646
  | decide +kernel

theorem ok_root_10_3_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix5646 = some suffix5675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r ([0, 1051, 1051, 2220753286112090546, 9, 1051, 1051, 203, 1051, 1671477366099888482, 1536290419048740842, 1051, 2390934875519693462, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix5675
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
