import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_02.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.l suffix5709 = some suffix5716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.l ([0, 4608459641133767902, 4104839404143516338, 4490095231102581426, 4608015577070483834, 4607971887954876698, 4608671108848236546] ++ tail) = some tail from by
      intro tail
      rfl) suffix5716
  | decide +kernel

theorem ok_root_10_1_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.r suffix5716 = some suffix5801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.l T5_10.r ([0, 4267812778045276158, 3961814483751411030, 3620538945269727110, 3972696289796259838, 3628618070937812990, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 4438474280560237378, 4430319811871907110, 4601422498452479582, 4115077874732506058, 3881739215326936542, 4607858661623799266, 3836008327705148902, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 4350025375124823638, 4429687305501940306, 4430438962644917250] ++ tail) = some tail from by
      intro tail
      rfl) suffix5801
  | decide +kernel

theorem ok_root_10_1_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.l suffix5801 = some suffix5813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.l ([0, 5, 0, 647, 647, 647, 5, 647, 647, 647, 5, 4231028421372680026] ++ tail) = some tail from by
      intro tail
      rfl) suffix5813
  | decide +kernel

theorem ok_root_10_1_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.r suffix5813 = some suffix5926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.r T4_1.r T5_10.r ([0, 3682661865097272178, 3584510264868871678, 0, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647, 467, 647, 0, 647, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 0, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 4141483240655428154, 4133091393646107570, 5, 5, 3809593755544067174, 0, 647, 647, 647, 467, 647, 647, 5, 467, 1343, 467, 647, 5, 0, 467, 467, 647, 467, 467, 647, 467, 467, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 5, 2169546248070110066, 5, 4151176469986417362] ++ tail) = some tail from by
      intro tail
      rfl) suffix5926
  | decide +kernel

theorem ok_root_10_1_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_2.v).add T3_10.v).add T4_1.v).add T5_10.v) T1_4 T2_2 T3_10 T4_1 T5_10 suffix3745 = some suffix5926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_2 T3_10 T4_1 T5_10 suffix3746 = some suffix5926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3771)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3762)
            · exact ok_root_10_1_10_b0
            · exact ok_root_10_1_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3770)
            · exact ok_root_10_1_10_b2
            · exact ok_root_10_1_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3772)
            · exact ok_root_10_1_10_b4
            · exact ok_root_10_1_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_10_1_10_b6
            · exact ok_root_10_1_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
            · exact ok_root_10_1_10_b8
            · exact ok_root_10_1_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4538)
            · exact ok_root_10_1_10_b10
            · exact ok_root_10_1_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4851)
            · exact ok_root_10_1_10_b12
            · exact ok_root_10_1_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4890)
            · exact ok_root_10_1_10_b14
            · exact ok_root_10_1_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4962)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
            · exact ok_root_10_1_10_b16
            · exact ok_root_10_1_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
            · exact ok_root_10_1_10_b18
            · exact ok_root_10_1_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4960)
            · exact ok_root_10_1_10_b20
            · exact ok_root_10_1_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4961)
            · exact ok_root_10_1_10_b22
            · exact ok_root_10_1_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5709)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
            · exact ok_root_10_1_10_b24
            · exact ok_root_10_1_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5472)
            · exact ok_root_10_1_10_b26
            · exact ok_root_10_1_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5716)
            · exact ok_root_10_1_10_b28
            · exact ok_root_10_1_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
            · exact ok_root_10_1_10_b30
            · exact ok_root_10_1_10_b31

theorem ok_root_10_1_11 : run_root_10_1 T5_11 suffix5926 = some suffix5970 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_11 ([0, 0, 7145546350369958, 367635826016775502, 7427132467772702, 1453283892066143830, 1142737888046591646, 0, 7171909153164250, 7418293819247670, 7409463701949298, 791734271351213798, 296690276320333654, 0, 0, 2733250362211205118, 0, 9, 557033309560728686, 9, 1687757031611682118, 9, 9, 2138196159185726510, 0, 124846229626473590, 7761435743341514, 1498878560505392502, 1265025691546291630, 845527534143130498, 503452029174803306, 2075409664372853830, 2039715144658218070, 0, 2994002185715928686, 3084417084156890870, 9, 3327620539300699502, 0, 3283085443587374990, 3301135121436032654, 3620829332303650254, 3710945340128500990, 4196823441808039022] ++ tail) = some tail from by
      intro tail
      rfl) suffix5970
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix3739 = some suffix5970 := by
  have h12 : allH [] run_root_10_1 suffix5970 = some suffix5970 := rfl
  have h11 := prepend (f := run_root_10_1) ok_root_10_1_11 h12
  have h10 := prepend (f := run_root_10_1) ok_root_10_1_10 h11
  have h9 := prepend (f := run_root_10_1) ok_root_10_1_9 h10
  have h8 := prepend (f := run_root_10_1) ok_root_10_1_8 h9
  have h7 := prepend (f := run_root_10_1) ok_root_10_1_7 h8
  have h6 := prepend (f := run_root_10_1) ok_root_10_1_6 h7
  have h5 := prepend (f := run_root_10_1) ok_root_10_1_5 h6
  have h4 := prepend (f := run_root_10_1) ok_root_10_1_4 h5
  have h3 := prepend (f := run_root_10_1) ok_root_10_1_3 h4
  have h2 := prepend (f := run_root_10_1) ok_root_10_1_2 h3
  have h1 := prepend (f := run_root_10_1) ok_root_10_1_1 h2
  have h0 := prepend (f := run_root_10_1) ok_root_10_1_0 h1
  exact h0

theorem ok_root_10_2 : run_root_10 T4_2 suffix5970 = some suffix5997 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 0, 0, 5870764739233954, 906960564490999274, 0, 21, 6916789684382450, 6890817430800490, 21, 7576956146125498, 8710848969415974, 1474808536897690250, 0, 5, 2940029369529146542, 0, 0, 1462938993598404706, 864689668792122518, 5, 0, 5, 5, 0, 8962407339838798, 1274516239514983890] ++ tail) = some tail from by
      intro tail
      rfl) suffix5997
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix5997 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix5998 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix5998 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix5998 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix5998 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix5998 = some suffix5998 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5998
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix5998 = some suffix6000 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([3979425239999776122, 3826460847335958362] ++ tail) = some tail from by
      intro tail
      rfl) suffix6000
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix6000 = some suffix6005 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 0, 3951401345275355142, 4608236482177131294, 4041525871484889098] ++ tail) = some tail from by
      intro tail
      rfl) suffix6005
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix6005 = some suffix6022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([7813106049067730, 0, 8944782031059482, 8311223452818146, 8363222681856130, 17, 0, 2003397105225307978, 1678882686703245554, 1310546016890172358, 306243609550731098, 1868895183878231938, 1481172397263427850, 2876492244322358658, 3895621024320194018, 0, 3369856543316618010] ++ tail) = some tail from by
      intro tail
      rfl) suffix6022
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3663 = some suffix6022 := by
  have h12 : allH [] run_root_10 suffix6022 = some suffix6022 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix6022 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([810646062770510490, 1958035091196221810, 0, 3145133703991139002, 0, 4240545019989072842, 3637406044411402714, 0, 5, 0, 0, 2056475820133718426, 1903283347400956378, 7127235728967962, 21, 21, 8952578310585382, 0, 3688455492136970426] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_4.v).add T2_2.v) T1_4 T2_2 L3 L4 L5 suffix0 = some suffix6041 := by
  have h12 : allH [] run_root suffix6041 = some suffix6041 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
