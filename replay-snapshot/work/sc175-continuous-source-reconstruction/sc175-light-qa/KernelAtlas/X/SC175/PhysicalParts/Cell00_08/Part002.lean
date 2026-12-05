import KernelAtlas.X.SC175.PhysicalParts.Cell00_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_10_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_6.l suffix2340 = some suffix2346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_6.l ([0, 4314445090732045514, 5, 4287423910015807982, 3754245638838032058, 3288958500872395578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2346
  | decide +kernel

theorem ok_root_7_10_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_6.r suffix2346 = some suffix2455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_6.r ([0, 3445178954750879434, 2291492190186416330, 3953190207448160202, 3467582603644189154, 3427077076606261594, 5, 3010216554379157382, 0, 151, 151, 2165260135382525690, 139, 139, 139, 151, 139, 139, 0, 1531219861639530234, 43, 1208979013162069134, 916412162991406102, 827927864341927682, 43, 43, 151, 43, 139, 646046651918941294, 1426915411544778818, 2370195346020216406, 1559978309463543166, 0, 151, 151, 2080281750579189186, 5, 2534625759432021958, 151, 151, 151, 5, 151, 5, 139, 139, 151, 151, 139, 139, 151, 151, 151, 151, 151, 139, 139, 151, 0, 43, 43, 1607781652262692650, 43, 2048658671012993438, 43, 1796308086580000898, 1014858036640566894, 43, 43, 43, 43, 2467036725944261210, 43, 5, 43, 43, 43, 43, 43, 139, 43, 151, 43, 43, 43, 43, 43, 43, 43, 151, 43, 2097619399811904818, 0, 43, 43, 151, 43, 5, 43, 0, 5, 139, 139, 139, 139, 5, 2207543010307915774, 2162736013167157182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2455
  | decide +kernel

theorem ok_root_7_10_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_6.l suffix2455 = some suffix2456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_6.l ([4609798355810378950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2456
  | decide +kernel

theorem ok_root_7_10_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_6.r suffix2456 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_6.r ([0, 4071208313156870966, 3602780771625862210, 4134302834668589766, 3602877640502551510, 4611605015499912290, 4016539194863656442, 4611543632204338250, 3120903832872164474, 9, 3936012492254381098, 4260095520225990074, 5, 4611658058219779386, 4035170969153135078, 3512717781330068278, 4062245515508744534, 3463266283990893214, 0, 151, 151, 151, 43, 151, 487, 151, 151, 4557193702468456918, 487, 4611175394174120390, 4350142236890771910, 4592496873914242014, 487, 5, 4610735469582480238, 151, 151, 151, 43, 151, 151, 151, 151, 487, 487, 151, 151, 487, 487, 151, 151, 0, 43, 43, 43, 43, 487, 43, 43, 43, 487, 487, 43, 43, 487, 487, 1599, 43, 43, 43, 43, 43, 151, 43, 43, 43, 487, 487, 43, 43, 487, 487, 43, 43, 4611394553923080942, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 4224049766676316918, 3719584614853493766, 4557562751828341206, 3881951927878312734, 4610893318178641042, 4304982292155962618, 4349455876235465962, 4611473744026809410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_7_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_6.l suffix2582 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_6.l ([3782107203029177626] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_7_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_6.r suffix2583 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_6.r ([0, 4152317379508564614, 3530820184205263766, 5, 2382291882626521678, 5, 5, 4035224081263325430, 3346172848608199246, 3265108218834354694, 4196746763790455702, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 5, 1697741016544581242, 3954159313371378286, 5, 4133687624122504410, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_7_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_6.l suffix2632 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_6.l ([0, 5, 5, 3996974160399046618, 3771829354988836826, 3536326987398257474, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_7_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_6.r suffix2639 = some suffix2819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_6.r ([0, 4385171360117168162, 4611014329360562522, 3997650840952248362, 4241438089257425242, 4050276307563454070, 5, 3590988873158630734, 4511448122618026146, 4024751671987935386, 0, 1599, 1599, 151, 151, 3797927582213609858, 1599, 5, 1599, 1599, 5, 1599, 1599, 151, 151, 151, 151, 3725575379365140978, 1599, 151, 151, 21, 487, 151, 151, 21, 1599, 5, 1599, 0, 1599, 1599, 1599, 43, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 1599, 487, 487, 43, 43, 487, 487, 151, 1599, 487, 487, 151, 43, 487, 487, 1599, 487, 0, 151, 151, 151, 151, 5, 1599, 151, 5, 5, 151, 5, 151, 151, 151, 151, 139, 151, 151, 151, 151, 151, 151, 151, 151, 151, 151, 0, 43, 43, 43, 43, 1599, 43, 1599, 43, 1599, 43, 43, 43, 1599, 1599, 5, 43, 43, 43, 43, 43, 151, 43, 43, 43, 43, 43, 43, 43, 151, 43, 151, 43, 3617083488198466726, 3616554623646687230, 3387672714910112782, 3537560635153850066, 4060094915109984306, 0, 4285433685370476154, 1599, 1599, 487, 487, 487, 487, 1599, 487, 1599, 1283, 4213138708666259082, 1283, 1283, 3798859757293410354, 0, 5, 4321611878456366746, 5, 43, 5, 1599, 5, 5, 4132012282701944530, 43, 151, 43, 1599, 1283, 5, 43, 5, 1283, 5, 1283, 5, 1283, 5, 3698289001573129398, 5, 3423807090664152070] ++ tail) = some tail from by
      intro tail
      rfl) suffix2819
  | decide +kernel

theorem ok_root_7_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_6.l suffix2819 = some suffix2820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2820
  | decide +kernel

theorem ok_root_7_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_6.r suffix2820 = some suffix2888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_6.r ([0, 5, 3727707061358696730, 5, 5, 5, 0, 151, 5, 151, 151, 151, 151, 151, 151, 151, 0, 43, 43, 43, 43, 5, 43, 5, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 151, 43, 43, 43, 43, 43, 151, 43, 151, 43, 5, 0, 43, 151, 43, 5, 43, 43, 43, 5, 2659763861250382938, 5, 5, 0, 43, 151, 43, 43, 43, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2888
  | decide +kernel

theorem ok_root_7_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_6.v) T1_0 T2_8 T3_7 T4_10 T5_6 suffix1030 = some suffix2888 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_8 T3_7 T4_10 T5_6 suffix1031 = some suffix2888
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1067)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_7_10_6_b0
            · exact ok_root_7_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_7_10_6_b2
            · exact ok_root_7_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_7_10_6_b4
            · exact ok_root_7_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_7_10_6_b6
            · exact ok_root_7_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1068)
            · exact ok_root_7_10_6_b8
            · exact ok_root_7_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1069)
            · exact ok_root_7_10_6_b10
            · exact ok_root_7_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_7_10_6_b12
            · exact ok_root_7_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1071)
            · exact ok_root_7_10_6_b14
            · exact ok_root_7_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_7_10_6_b16
            · exact ok_root_7_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
            · exact ok_root_7_10_6_b18
            · exact ok_root_7_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1911)
            · exact ok_root_7_10_6_b20
            · exact ok_root_7_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_7_10_6_b22
            · exact ok_root_7_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
            · exact ok_root_7_10_6_b24
            · exact ok_root_7_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_7_10_6_b26
            · exact ok_root_7_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2639)
            · exact ok_root_7_10_6_b28
            · exact ok_root_7_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2820)
            · exact ok_root_7_10_6_b30
            · exact ok_root_7_10_6_b31

theorem ok_root_7_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_7.l suffix2889 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_7.l ([1715867559059512866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_7_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_7.r suffix2890 = some suffix2890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.l T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2890
  | decide +kernel

theorem ok_root_7_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_7.l suffix2890 = some suffix2891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_7.l ([1405119855712283450] ++ tail) = some tail from by
      intro tail
      rfl) suffix2891
  | decide +kernel

theorem ok_root_7_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_7.r suffix2891 = some suffix2891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.l T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2891
  | decide +kernel

theorem ok_root_7_10_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_7.l suffix2891 = some suffix2892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_7.l ([3021048941054495090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2892
  | decide +kernel

theorem ok_root_7_10_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_7.r suffix2892 = some suffix2892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.r T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2892
  | decide +kernel

theorem ok_root_7_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_7.l suffix2892 = some suffix2893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_7.l ([2778100852116236738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2893
  | decide +kernel

theorem ok_root_7_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_7.r suffix2893 = some suffix2893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.l T3_7.r T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2893
  | decide +kernel

theorem ok_root_7_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_7.l suffix2893 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_7.l ([3665926815506507914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_7_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_7.r suffix2894 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.l T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_7_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_7.l suffix2894 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_7.l ([3111984354244270322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_7_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_7.r suffix2895 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.l T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_7_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_7.l suffix2895 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_7.l ([3882098589149624994] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_7_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_7.r suffix2896 = some suffix2896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.r T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2896
  | decide +kernel

theorem ok_root_7_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_7.l suffix2896 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_7.l ([3382199546691017466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_7_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_7.r suffix2897 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.l T2_8.r T3_7.r T4_10.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_7_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_7.l suffix2897 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_7.l ([0, 2373393435235366250, 17, 2229101501198079826, 1895887905599231818, 2778717912371594562, 2544530783581463834, 2742688295391373050, 1693349737523575970, 2148213694427149418, 1814947378121528394, 1850957462165403250, 1391607970004629098, 2580559734959481938, 2058141783131780554, 2292329427829187610, 1643810669280482746, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1724874341721184250, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1161924474589304850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_7_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_7.r suffix2982 = some suffix2982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.l T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2982
  | decide +kernel

theorem ok_root_7_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.l T4_10.r T5_7.l suffix2982 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.l T4_10.r T5_7.l ([0, 17, 17, 1400616226250750666, 17, 17, 981780541671585370, 2004099155050218486, 17, 17, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 567449461609617466, 0, 43, 43, 43, 43, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_7_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.l T4_10.r T5_7.r suffix3029 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.l T4_10.r T5_7.r ([8642966695357130] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_7_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.r T4_10.l T5_7.l suffix3030 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.r T4_10.l T5_7.l ([0, 13, 13, 2570539444552092162, 1895426111132860298, 1795555271329790394, 1417279291161426410, 13, 0, 1599, 43, 43, 1599, 1599, 13, 43, 43, 1599, 1599, 1599, 1203, 1203, 43, 43, 1203, 1203, 13, 43, 1203, 43, 43, 1203, 1203, 43, 43, 1696484875436120762, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1219112111321504538, 2046243923397291422, 1685824012172897926, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_7_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.r T4_10.l T5_7.r suffix3101 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.r T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_7_10_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_7.l suffix3101 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_7.l ([0, 1642652786542545378, 2003191445240081066, 1814251367399541458, 1034526099627964954, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 656197342591097754, 567449957801015794, 88858139045321730, 1262362502308622238, 996703064270098430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_7_10_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_7.r suffix3138 = some suffix3139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.l T3_7.r T4_10.r T5_7.r ([791643981018156034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3139
  | decide +kernel

theorem ok_root_7_10_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_7.l suffix3139 = some suffix3276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_7.l ([0, 3156906446963451226, 3030920066911937794, 3328156998039668410, 2197753333048745754, 2292328633234819098, 3382016566393341242, 3647614234421479090, 3765007037932684906, 3012809022872511602, 2517456657780262322, 2823754681655157770, 2184243113721013634, 0, 43, 43, 43, 43, 43, 43, 43, 43, 9, 43, 43, 3319080383380808794, 2688646220320834898, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 487, 43, 43, 487, 487, 43, 43, 2364386235510765458, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1080860393340989330, 9, 3264931943973577826, 2688479601216685458, 0, 9, 1283, 1283, 487, 43, 43, 487, 487, 43, 43, 1283, 1283, 1283, 2922516750042310482, 0, 43, 43, 43, 43, 43, 43, 43, 43, 3755772188223161054, 1283, 4404123773868430150, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1283, 1283, 43, 43, 1283, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 1283, 43] ++ tail) = some tail from by
      intro tail
      rfl) suffix3276
  | decide +kernel

theorem ok_root_7_10_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_7.r suffix3276 = some suffix3277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.l T4_10.l T5_7.r ([2256194488654055946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3277
  | decide +kernel

theorem ok_root_7_10_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_7.l suffix3277 = some suffix3390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_7.l ([0, 17, 1729379436530891918, 1887004795997825074, 2760703978618726026, 3647913688524617314, 5, 2580560439534715862, 1787926449927112050, 17, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 783623682853661374, 3175036070997443542, 2391409280602735946, 3021913890168882078, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1463637573845916234, 977279007408733274] ++ tail) = some tail from by
      intro tail
      rfl) suffix3390
  | decide +kernel

theorem ok_root_7_10_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_7.r suffix3390 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.l T4_10.r T5_7.r ([693551362740174326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_7_10_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_7.l suffix3391 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_7.l ([0, 3647524277187177170, 3467512233927494546, 4277792418360728138, 0, 1599, 1751192175283411354, 43, 43, 1599, 1599, 1599, 1599, 43, 43, 1599, 487, 1599, 43, 43, 1203, 1203, 43, 43, 487, 487, 43, 43, 487, 1599, 1283, 1283, 0, 1142854382304049690, 43, 961281033359277318, 1472012978692430338, 43, 1190700731614547478, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 2703017669519945726, 2369725321400438782, 1559784795106692934, 0, 1283, 487, 1283, 487, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 3300755901167873294, 0, 43, 43, 43, 43, 1599, 43, 43, 4267674227412309650, 4493685168262878874, 43, 43, 43, 43, 43, 43, 43, 43, 1283, 1283, 43, 43, 1283, 1283, 1283, 43, 0, 43, 43, 43, 43, 43, 1283, 43, 43, 3625922445053280254, 3261263272120164182, 2280009595937402878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_7_10_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_7.r suffix3532 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.r T4_10.l T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_7_10_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_7.l suffix3533 = some suffix3651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_7.l ([0, 3274112623100271758, 1625082590285515814, 2886302623206480738, 3619770332363102690, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 427838518380367526, 2081521720275845118, 1086801470447218686, 1928514021599133694, 789608227843944446, 0, 43, 43, 43, 43, 43, 43, 43, 43, 5, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 0, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 1782482116731214946, 891340251933499390, 2919306737737539086, 1901681264462635006, 5, 1622520055563132926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3651
  | decide +kernel

theorem ok_root_7_10_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_7.r suffix3651 = some suffix3653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_0.r T2_8.r T3_7.r T4_10.r T5_7.r ([0, 278673427209866846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3653
  | decide +kernel

theorem ok_root_7_10_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_7.v) T1_0 T2_8 T3_7 T4_10 T5_7 suffix2888 = some suffix3653 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_8 T3_7 T4_10 T5_7 suffix2889 = some suffix3653
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_7_10_7_b0
            · exact ok_root_7_10_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
            · exact ok_root_7_10_7_b2
            · exact ok_root_7_10_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_7_10_7_b4
            · exact ok_root_7_10_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
            · exact ok_root_7_10_7_b6
            · exact ok_root_7_10_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
            · exact ok_root_7_10_7_b8
            · exact ok_root_7_10_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2895)
            · exact ok_root_7_10_7_b10
            · exact ok_root_7_10_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2896)
            · exact ok_root_7_10_7_b12
            · exact ok_root_7_10_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_7_10_7_b14
            · exact ok_root_7_10_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_7_10_7_b16
            · exact ok_root_7_10_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_7_10_7_b18
            · exact ok_root_7_10_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
            · exact ok_root_7_10_7_b20
            · exact ok_root_7_10_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_7_10_7_b22
            · exact ok_root_7_10_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3276)
            · exact ok_root_7_10_7_b24
            · exact ok_root_7_10_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3390)
            · exact ok_root_7_10_7_b26
            · exact ok_root_7_10_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3532)
            · exact ok_root_7_10_7_b28
            · exact ok_root_7_10_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3651)
            · exact ok_root_7_10_7_b30
            · exact ok_root_7_10_7_b31

theorem ok_root_7_10_8 : run_root_7_10 T5_8 suffix3653 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_8 ([8994320412208574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_7_10_9 : run_root_7_10 T5_9 suffix3654 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_7_10_10 : run_root_7_10 T5_10 suffix3654 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_7_10_11 : run_root_7_10 T5_11 suffix3654 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix1022 = some suffix3654 := by
  have h12 : allH [] run_root_7_10 suffix3654 = some suffix3654 := rfl
  have h11 := prepend (f := run_root_7_10) ok_root_7_10_11 h12
  have h10 := prepend (f := run_root_7_10) ok_root_7_10_10 h11
  have h9 := prepend (f := run_root_7_10) ok_root_7_10_9 h10
  have h8 := prepend (f := run_root_7_10) ok_root_7_10_8 h9
  have h7 := prepend (f := run_root_7_10) ok_root_7_10_7 h8
  have h6 := prepend (f := run_root_7_10) ok_root_7_10_6 h7
  have h5 := prepend (f := run_root_7_10) ok_root_7_10_5 h6
  have h4 := prepend (f := run_root_7_10) ok_root_7_10_4 h5
  have h3 := prepend (f := run_root_7_10) ok_root_7_10_3 h4
  have h2 := prepend (f := run_root_7_10) ok_root_7_10_2 h3
  have h1 := prepend (f := run_root_7_10) ok_root_7_10_1 h2
  have h0 := prepend (f := run_root_7_10) ok_root_7_10_0 h1
  exact h0

theorem ok_root_7_11 : run_root_7 T4_11 suffix3654 = some suffix3679 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([4427044739852916994, 3350685186242521010, 3922642494032036954, 4608636603714883878, 0, 0, 3485782682120943218, 1400617245902066558, 0, 1976625896055903594, 0, 0, 17, 2589567210536171858, 927738798917539498, 1044742762271066906, 0, 2211265391409366354, 8222227419818690, 0, 2039028674384108234, 5, 1165585665056840958, 8010520545742054, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3679
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix332 = some suffix3679 := by
  have h12 : allH [] run_root_7 suffix3679 = some suffix3679 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

theorem ok_root_8 : run_root T3_8 suffix3679 = some suffix3718 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 3889421235620780658, 3528587907828025954, 3235713194695092818, 4573510982424713618, 3861300126627998218, 4608546267517552546, 4112670475113359698, 4553144749781288650, 4246899430124840954, 0, 0, 0, 4210896446352870790, 3279939950209895426, 0, 4048741668921730986, 4607830069355980386, 0, 3995855666848733690, 0, 4157531065516301630, 3198927933877398774, 3483298263837186706, 3109313338644241886, 3369961532652788578, 3517994521642147406, 3010157046965214194, 0, 2587150867507563458, 2145982822334885038, 3108508529981411326, 2406436004782317566, 3544339386573424698, 4607760224421042098, 3537843463275943938, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3718
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3718 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3761965848480262914, 4608493508633049698, 4140225001586432498, 4553144239203633618, 3859590102839618018, 3787533345595041914, 0, 0, 0, 0, 3906300936756996754, 4418036188547537562, 4553680190041606554, 0, 3735332232517130658, 0, 0, 3617991396287924978, 3465194464650447554, 4057747961230068618, 3941375358815185650, 0, 3806746757340015322, 4248293035526068994, 3553345259198803070, 4247611338258144654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_8.v).add T3_10.v).add v.v) T1_0 T2_8 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix3744 = some suffix3744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3744
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix3744 = some suffix3745 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3745
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix3745 = some suffix3854 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 4004770365999320830, 3404728552030366846, 2486321242157772630, 0, 0, 3081427431401877502, 2919741962197065726, 3235802713929293118, 0, 5, 5, 0, 0, 4237892606043004414, 4607318987077840454, 3350826394041692158, 3216061741277028350, 3035723516199301118, 2855975416018943998, 4138814277902248706, 3733490225548045382, 3958669897989180410, 3116498729777982918, 3062456067315322278, 2900325643078020710, 2783232392554532558, 0, 4355952814156295374, 2577442853437316846, 4373000613263870826, 0, 527, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 4608741224512243646, 4609033253809109550, 0, 2099627332414693374, 1902124061014629814, 1829498912407896062, 1640871113409961638, 1132052771495747390, 5, 2099319538059189878, 1883740492945218742, 1765877244024840166, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 1523663628753411430, 1424953873394596918, 1199369271428660782, 1141209461885508854, 1856169139258056486, 0, 5, 1794231261900839658, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 5, 5, 5, 0, 2803256059802687826] ++ tail) = some tail from by
      intro tail
      rfl) suffix3854
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix3854 = some suffix4002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 3405535778831446014, 1884240036296876030, 2927346442800721142, 1612613363988168702, 0, 0, 2865307082714435582, 2721618351034036222, 2631572351922450430, 3109498579648077822, 2856839268571131902, 2857235101552009214, 0, 1730915931397931006, 1542116668556189622, 1452044324022943742, 2010921300222024974, 1578372902170943486, 1821725723308596878, 0, 4057748320732397158, 4220176322056269446, 3833121841177374254, 2792634311946014718, 2612912488312827902, 2666603513535844350, 2495906412548583422, 17, 3787532790345272518, 3652424509743164774, 2711174141261582046, 2549044744140607430, 2603087415507660590, 2414068181620887550, 2558052269519327078, 0, 3842740369047768294, 2397263100123504638, 5, 2325257733056045054, 4129805718308556014, 4175439394403871814, 3949661303993814574, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 4099517425832171786, 2153334453006032894, 1947008957532872254, 2270042169824174078, 2198107210172252158, 2711172708465848230, 2711876198740844542, 0, 1613404960484663294, 1388634135400030086, 1496350613574541310, 1253525803182981118, 843839850359562166, 1060390512629915030, 1, 862232026089004582, 1531795247519834110, 1189926605934305198, 1405773236537311230, 1077388953931423742, 852556915992207110, 879991801665035670, 501223360144015358, 654811717368290878, 1612904279193182206, 1504887904903020542, 1163340431845498510, 960678354292317958, 0, 1488214438518463798, 1335056665094921750, 5, 5, 5, 0, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 527, 5, 1150084076011527638, 1299124887285144614, 1087491352792407042, 889324095877946526, 5, 1541493009407811110, 5, 1379310491796512494, 5, 5, 5, 0, 1307577343967346686, 727106290580463302, 1131475623244931070, 483648397354475246, 1910811682763059174, 2801475065672113926, 2064252819669523574, 1848018207441427838, 0, 2721926765499915218, 2703603662223056614, 5, 1821524126158822550, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4002
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix4002 = some suffix4005 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 1559927813203566454, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4005
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3744 = some suffix4005 := by
  have h12 : allH [] run_root_10 suffix4005 = some suffix4005 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix4005 = some suffix4031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2155264147669917254, 2011007972746248190, 3300123453339736202, 2651274386103962138, 1866831573848956062, 2912412830877661858, 1524556933008509802, 0, 0, 1686425821876591630, 5, 0, 0, 1416587359218048350, 1033807504611483254, 5, 1132430128379338030, 1560465327895092178, 682069946921918038, 1227172447074131198, 1596344462525602966, 0, 0, 0, 1123571780091387414, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4031
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_08
