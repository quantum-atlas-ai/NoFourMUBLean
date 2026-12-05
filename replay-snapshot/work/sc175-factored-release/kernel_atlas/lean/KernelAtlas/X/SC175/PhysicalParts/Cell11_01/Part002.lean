import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.r T4_9.r T5_6.r suffix1855 = some suffix1867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_8.r T4_9.r T5_6.r ([0, 3913634588716919762, 17, 4057749794300135618, 17, 3440757358649829786, 4427044276415548018, 3877605593840503814, 4035232105999669622, 3341677925809556526, 4580166230256626074, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1867
  | decide +kernel

theorem ok_root_8_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_6.v) T1_11 T2_1 T3_8 T4_9 T5_6 suffix415 = some suffix1867 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_8 T4_9 T5_6 suffix416 = some suffix1867
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_9_6_b0
            · exact ok_root_8_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_8_9_6_b2
            · exact ok_root_8_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_8_9_6_b4
            · exact ok_root_8_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_8_9_6_b6
            · exact ok_root_8_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix711)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_9_6_b8
            · exact ok_root_8_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_9_6_b10
            · exact ok_root_8_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
            · exact ok_root_8_9_6_b12
            · exact ok_root_8_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
            · exact ok_root_8_9_6_b14
            · exact ok_root_8_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b16
            · exact ok_root_8_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b18
            · exact ok_root_8_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
            · exact ok_root_8_9_6_b20
            · exact ok_root_8_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1825)
            · exact ok_root_8_9_6_b22
            · exact ok_root_8_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
            · exact ok_root_8_9_6_b24
            · exact ok_root_8_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_8_9_6_b26
            · exact ok_root_8_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1833)
            · exact ok_root_8_9_6_b28
            · exact ok_root_8_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1855)
            · exact ok_root_8_9_6_b30
            · exact ok_root_8_9_6_b31

theorem ok_root_8_9_7 : run_root_8_9 T5_7 suffix1867 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_7 ([0, 2774225613612591482, 3027715059060967986, 2945362321535003594, 3170541303421741666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_8_9_8 : run_root_8_9 T5_8 suffix1872 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_8_9_9 : run_root_8_9 T5_9 suffix1872 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_8_9_10 : run_root_8_9 T5_10 suffix1872 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_8_9_11 : run_root_8_9 T5_11 suffix1872 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix347 = some suffix1872 := by
  have h12 : allH [] run_root_8_9 suffix1872 = some suffix1872 := rfl
  have h11 := prepend (f := run_root_8_9) ok_root_8_9_11 h12
  have h10 := prepend (f := run_root_8_9) ok_root_8_9_10 h11
  have h9 := prepend (f := run_root_8_9) ok_root_8_9_9 h10
  have h8 := prepend (f := run_root_8_9) ok_root_8_9_8 h9
  have h7 := prepend (f := run_root_8_9) ok_root_8_9_7 h8
  have h6 := prepend (f := run_root_8_9) ok_root_8_9_6 h7
  have h5 := prepend (f := run_root_8_9) ok_root_8_9_5 h6
  have h4 := prepend (f := run_root_8_9) ok_root_8_9_4 h5
  have h3 := prepend (f := run_root_8_9) ok_root_8_9_3 h4
  have h2 := prepend (f := run_root_8_9) ok_root_8_9_2 h3
  have h1 := prepend (f := run_root_8_9) ok_root_8_9_1 h2
  have h0 := prepend (f := run_root_8_9) ok_root_8_9_0 h1
  exact h0

theorem ok_root_8_10 : run_root_8 T4_10 suffix1872 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([3600762217617692170, 0, 3824558717777481822, 3190521913742988938, 4193061706300067846, 4085783701001082050, 0, 3251607674505114818, 2675146294285985930, 0, 2055571673297459074, 1865778872017017298, 1938275703652883122, 2945424145334148470, 2649325656487237210, 2612378053770500418, 2568744012345251938, 2558950000545503946, 0, 1811185919979076622, 1748373019757198750, 1738855646394892094, 2522024250392554394, 17, 2540038700499697070, 2485995143548997134, 3386714718237099362, 17, 0, 3643420559498409106, 3206570913404405858, 3369553322364114882, 3386714692524669546, 3670440760170580322, 0, 17, 3089476914433567698, 17, 0, 2513016492381948842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1912 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix330 = some suffix1912 := by
  have h12 : allH [] run_root_8 suffix1912 = some suffix1912 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add v.v) T1_11 T2_1 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1912 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1912 = some suffix1912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1912
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1912 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 0, 3590238743396621326, 3463275919895575490, 3316279817854261914, 3459502499193428706, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1919 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 3528265616194542314, 5, 3510787538950297986, 0, 3483150682985339258, 0, 3689511569454013130, 3789017457314765298, 3599866032740637274, 3644673416595774034, 3690237160893454786, 3744104529134623114, 3599795741339425338, 0, 3770198251181972170, 3869800904630737306, 4013489679990003994, 3716445240840690234, 3815075978145700370, 3824949540478261546, 3950729453214111890, 17, 3662551570219801122, 3761182324713069042, 0, 3897587667604347042, 0, 4005524679790958554, 4185448994631063202, 21, 3932824997243918426, 3442838038508476626, 3645227501912856554, 3582608020971984850, 3861690718288352666, 0, 3654225990638377186, 5, 3599804477428734434, 3645271464770279786, 3699174017358371114, 5, 5, 5, 3654243496992184538, 3572906016309778914, 5, 0, 3717162113580406922, 3662608676222409154, 3743326161472592258, 3780063000560408770, 3887885680784709650, 3608758926062917970, 3680521988608104698, 3726151677800093786, 3834027134582527890, 3554280332645636762, 3626703015840324034, 3716410116749138298, 3599830882988333410, 3671580751385598226, 0, 3771627418075273426, 3852604362148812874, 21, 5, 3798631449616193530, 4006122607874152138, 3672266725803432242, 3645333011769071850, 3798754517567150082, 0, 3960585354783758202, 4122556843757147682, 4249282129613034898, 4546520065863848702, 3906630034428794642, 4068645512448841106, 4186293204611503402, 4474567939269333582, 3753155726185339066, 3878984026014357490, 21, 4185765550992922002, 3717241201158527074, 3834115069692614530, 3915777911000405746, 4122847011848328466, 3868599783447116666, 0, 3451537142730201642, 3689405737718520362, 0, 0, 3599857314091243938, 3698554047846947138, 3572958784378640722, 3662714272380623082, 3726433032417056826, 3879335740936558338, 0, 3431750598261270410, 4418461657493798918, 3895622008893453698, 3906181348902273030, 3724484196523877698, 3395721646958577826, 4589176060046348774, 2648123533165786514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2030 = some suffix2039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 4114648352635754082, 4448002982789304326, 4609788951203459646, 0, 1, 3451914945956855814, 3842053534513451014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2039
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2039 = some suffix2039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2039
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix2039 = some suffix2040 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2040
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2040 = some suffix2041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([2148107075588324290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2041
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix2041 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add T4_9.v).add v.v) T1_11 T2_1 T3_9 T4_9 v

theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix2043 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix2043 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix2043 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_9_9_3 : run_root_9_9 T5_3 suffix2043 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_9_9_4 : run_root_9_9 T5_4 suffix2043 = some suffix2043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2043
  | decide +kernel

theorem ok_root_9_9_5 : run_root_9_9 T5_5 suffix2043 = some suffix2047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_5 ([0, 4610120905484719690, 3452222362626299874, 4609100705523832738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2047
  | decide +kernel

theorem ok_root_9_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.l suffix2048 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_9_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.r suffix2048 = some suffix2048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2048
  | decide +kernel

theorem ok_root_9_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.l suffix2048 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.l ([3825010155536260034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.r suffix2049 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.l T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.l suffix2049 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.r suffix2049 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.l suffix2049 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.r suffix2049 = some suffix2049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.l T3_9.r T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2049
  | decide +kernel

theorem ok_root_9_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.l suffix2049 = some suffix2101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.l ([0, 4608925266751691570, 4608076906017623822, 0, 323, 323, 0, 1063, 323, 1063, 1063, 1063, 0, 1063, 19, 1063, 19, 19, 323, 19, 19, 19, 19, 1063, 19, 1063, 1063, 19, 1063, 323, 19, 1063, 19, 1063, 1063, 19, 4611071280333511234, 21, 4168230995660891682, 0, 1063, 1063, 1063, 1063, 1063, 19, 1063, 1063, 1063, 1063, 1063, 3843751919242201706] ++ tail) = some tail from by
      intro tail
      rfl) suffix2101
  | decide +kernel

theorem ok_root_9_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.r suffix2101 = some suffix2151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.l T5_6.r ([0, 3626371918881754694, 3735385004968328074, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3063813374420438398, 4331228244596538530, 9, 4230560108741548706, 0, 19, 19, 19, 19, 19, 19, 1063, 19, 19, 1063, 1063, 19, 1063, 19, 3923450185362234798, 4122438533387435326, 3797828340483849814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2151
  | decide +kernel

theorem ok_root_9_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.l suffix2151 = some suffix2302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.l ([0, 3343432816015711074, 3716189745047551998, 2685441897509428598, 0, 1063, 1063, 1063, 1063, 1063, 403, 1063, 0, 1063, 19, 1063, 19, 19, 19, 19, 19, 1063, 19, 1063, 19, 1063, 19, 1063, 19, 403, 19, 1063, 19, 1063, 1063, 403, 19, 403, 19, 1063, 19, 1063, 19, 5, 0, 5, 19, 19, 403, 403, 403, 1063, 403, 19, 403, 19, 0, 19, 19, 19, 1063, 19, 5, 4608182289762253770, 4607320632249757374, 5, 3679615591183818550, 0, 1063, 403, 403, 1063, 403, 1063, 1063, 403, 403, 403, 1063, 0, 403, 403, 403, 403, 1063, 1063, 1063, 1063, 403, 19, 403, 19, 1063, 19, 403, 19, 403, 403, 403, 1063, 1063, 1063, 403, 403, 403, 403, 1063, 1063, 403, 403, 3145520431893584074, 0, 403, 403, 403, 403, 1063, 1063, 5, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 3643735734772817918, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 4159338146184125002, 0, 1063, 1063, 1063, 1063, 1063, 1063, 5, 3163253028333559134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2302
  | decide +kernel

theorem ok_root_9_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.r suffix2302 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.l T4_9.r T5_6.r ([0, 3297187853176795134, 2720771730712256510, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 2748038900569124862, 0, 19, 19, 5, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 1685252255424823294, 1883252008388804606, 19, 19, 5, 1865387074774687742, 19, 19, 19, 19, 19, 19, 19, 19, 2171569993002676222, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 2667540957227806718, 3028959088894549814, 2154087315831529470, 4039735549372649294, 3395721670949941094, 0, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 403, 4147821098155892398, 403, 403, 1063, 1063, 3760512088647864286, 19, 19, 19, 19, 19, 19, 19, 19, 3769563397023772670, 0, 403, 19, 403, 403, 2666684017609560062, 19, 2144451767562846206, 2270411621770874878, 19, 19, 403, 19, 19, 19, 19, 19, 403, 403, 403, 403, 403, 3179680400043708414, 403, 2693441741148114942, 403, 19, 403, 403, 19, 19, 403, 19, 3053456834810261502, 0, 1063, 19, 19, 19, 19, 19, 19, 1063, 19, 19, 19, 1063, 19, 3554172951968837630, 4140582245419204606, 2937092813513797630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_9_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.l suffix2468 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_9_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.r suffix2468 = some suffix2469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.l T5_6.r ([3452660338802503374] ++ tail) = some tail from by
      intro tail
      rfl) suffix2469
  | decide +kernel

theorem ok_root_9_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.l suffix2469 = some suffix2470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2470
  | decide +kernel

theorem ok_root_9_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.r suffix2470 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.l T2_1.r T3_9.r T4_9.r T5_6.r ([0, 3681191744312872958, 3001026434686443518, 2856577338002804734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.l suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.r suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.l suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.r suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.l T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.l suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.r suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.l suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.r suffix2474 = some suffix2474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.l.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.l T3_9.r T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2474
  | decide +kernel

theorem ok_root_9_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.l suffix2474 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_9_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.r suffix2476 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.l T5_6.r ([0, 4437189130634705554] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

theorem ok_root_9_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.l suffix2478 = some suffix2492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.l ([0, 21, 4066757122896973174, 4572965624428144306, 4608295380346734930, 4608406213615482970, 4607416952796519338, 4122482515466365658, 4275746079783263074, 4608066905860120182, 21, 4608269353988933570, 4607539535291345426, 4608084068391226382] ++ tail) = some tail from by
      intro tail
      rfl) suffix2492
  | decide +kernel

theorem ok_root_9_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.r suffix2492 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.l.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.l T4_9.r T5_6.r ([0, 3670440535507283350, 4607521701195648062, 4219878529571999198, 3967677604434726222, 3535332366046375366, 4455014413294456190, 4535340746113359870, 4247155043328151550, 3796610971802292222, 4607644529039674074, 4228885790293421018, 3796540655093091446, 4607363148819762678, 4165835150084976198] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_9_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.l suffix2507 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_9_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.r suffix2507 = some suffix2507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.l.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2507
  | decide +kernel

theorem ok_root_9_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.l suffix2507 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.l.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.l ([3717607150433770710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_9_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.r suffix2508 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_1.r.v).add T3_9.r.v).add T4_9.r.v).add T5_6.r.v) T1_11.r T2_1.r T3_9.r T4_9.r T5_6.r ([0, 3896744608869437438, 3626194984612286462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_9_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_9.v).add T4_9.v).add T5_6.v) T1_11 T2_1 T3_9 T4_9 T5_6 suffix2047 = some suffix2511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_1 T3_9 T4_9 T5_6 suffix2048 = some suffix2511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
            · exact ok_root_9_9_6_b0
            · exact ok_root_9_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b2
            · exact ok_root_9_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b4
            · exact ok_root_9_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_9_9_6_b6
            · exact ok_root_9_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2101)
            · exact ok_root_9_9_6_b8
            · exact ok_root_9_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2302)
            · exact ok_root_9_9_6_b10
            · exact ok_root_9_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
            · exact ok_root_9_9_6_b12
            · exact ok_root_9_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
            · exact ok_root_9_9_6_b14
            · exact ok_root_9_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b16
            · exact ok_root_9_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b18
            · exact ok_root_9_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b20
            · exact ok_root_9_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2474)
            · exact ok_root_9_9_6_b22
            · exact ok_root_9_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2476)
            · exact ok_root_9_9_6_b24
            · exact ok_root_9_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2492)
            · exact ok_root_9_9_6_b26
            · exact ok_root_9_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2507)
            · exact ok_root_9_9_6_b28
            · exact ok_root_9_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
            · exact ok_root_9_9_6_b30
            · exact ok_root_9_9_6_b31

theorem ok_root_9_9_7 : run_root_9_9 T5_7 suffix2511 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_7 ([0, 2938354819903785762, 2964264442044649022, 2857307378278133638, 3598382528826223926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_9_8 : run_root_9_9 T5_8 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_9_9 : run_root_9_9 T5_9 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_9_10 : run_root_9_9 T5_10 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_9_11 : run_root_9_9 T5_11 suffix2516 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2043 = some suffix2516 := by
  have h12 : allH [] run_root_9_9 suffix2516 = some suffix2516 := rfl
  have h11 := prepend (f := run_root_9_9) ok_root_9_9_11 h12
  have h10 := prepend (f := run_root_9_9) ok_root_9_9_10 h11
  have h9 := prepend (f := run_root_9_9) ok_root_9_9_9 h10
  have h8 := prepend (f := run_root_9_9) ok_root_9_9_8 h9
  have h7 := prepend (f := run_root_9_9) ok_root_9_9_7 h8
  have h6 := prepend (f := run_root_9_9) ok_root_9_9_6 h7
  have h5 := prepend (f := run_root_9_9) ok_root_9_9_5 h6
  have h4 := prepend (f := run_root_9_9) ok_root_9_9_4 h5
  have h3 := prepend (f := run_root_9_9) ok_root_9_9_3 h4
  have h2 := prepend (f := run_root_9_9) ok_root_9_9_2 h3
  have h1 := prepend (f := run_root_9_9) ok_root_9_9_1 h2
  have h0 := prepend (f := run_root_9_9) ok_root_9_9_0 h1
  exact h0

theorem ok_root_9_10 : run_root_9 T4_10 suffix2516 = some suffix2554 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 3501242997901629562, 0, 0, 5, 2496483983156583306, 5, 0, 1811963841693621670, 1712264851055091710, 5, 2504528520814796534, 2477067100482297854, 2442194436365491910, 2423691978585309182, 5, 2614227582022851974, 0, 3154000063185820082, 3378225951665036358, 3180792687221546246, 4021720998730283922, 4472212026944396998, 0, 3251606294918651358, 3044440685711756782, 2729189472943013534, 3350984133026521086, 3170594011250577406, 3580368406300855366, 3913634220455571094, 3553346567540534830, 3316621131204533342, 3527423726603739086, 0, 2522023845919002622, 3053447558951963718, 3342020209594716158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2554
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2554 = some suffix2555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([2569165575804689154] ++ tail) = some tail from by
      intro tail
      rfl) suffix2555
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1912 = some suffix2555 := by
  have h12 : allH [] run_root_9 suffix2555 = some suffix2555 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add v.v) T1_11 T2_1 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix2555 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([475010169957269502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix2556 = some suffix2558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 4713369108581782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2558
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2558 = some suffix2609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 0, 0, 3449764833468423502, 2756209571999788630, 3499999320524987558, 3526466876366396702, 2711173636048281246, 0, 17, 17, 17, 3269620857198591086, 17, 2431950485001301318, 2206770503708683310, 0, 0, 1675344699825163886, 17, 1242998994190913270, 1139416481942875502, 0, 3423745964370828250, 3423297458350857270, 2612094521819463398, 3333577275156208498, 2504008251356749654, 0, 3368700203770166390, 3008412044703284098, 2260813733780835702, 1963576141262146630, 3296994453461408714, 3017419398765280106, 2017619414350925230, 1612295396415786070, 0, 1040785311164395518, 0, 571962452630933390, 436854768727637454, 5665439316851822, 194161555756928654, 4984227925032190, 0, 17, 1396122347428321930, 0, 1702367337172421450, 4756233629915738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2609
  | decide +kernel

noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_1.v).add T3_10.v).add T4_3.v).add v.v) T1_11 T2_1 T3_10 T4_3 v

theorem ok_root_10_3_0 : run_root_10_3 T5_0 suffix2609 = some suffix2609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2609
  | decide +kernel

theorem ok_root_10_3_1 : run_root_10_3 T5_1 suffix2609 = some suffix2609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2609
  | decide +kernel

theorem ok_root_10_3_2 : run_root_10_3 T5_2 suffix2609 = some suffix2609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2609
  | decide +kernel

theorem ok_root_10_3_3 : run_root_10_3 T5_3 suffix2609 = some suffix2618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_3 T5_3 ([0, 3924739784920014326, 0, 3663487876907145826, 5, 3501753384455642066, 3781802749524450170, 2489562612498763166, 2714918515401116530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2618
  | decide +kernel

theorem ok_root_10_3_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_4.l suffix2619 = some suffix2722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_1.l.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_11.l T2_1.l T3_10.l T4_3.l T5_4.l ([0, 3734494449724562582, 3788001234145778902, 0, 979, 979, 979, 979, 3269655113371582462, 4608374822926282338, 3626641120898849730, 3662261032937593826, 3798305723381717738, 0, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 3482107156524851198, 0, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 4059680450245828470, 0, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 979, 3544780324674215110, 3680504039562288066, 2981389519125520158, 3481746207784001534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2722
  | decide +kernel

theorem ok_root_10_3_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l suffix2723 = some suffix2724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.l ([3688455901263699070] ++ tail) = some tail from by
      intro tail
      rfl) suffix2724
  | decide +kernel

theorem ok_root_10_3_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r suffix2724 = some suffix2725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.l T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2725
  | decide +kernel

theorem ok_root_10_3_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l suffix2725 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.l ([0, 1051, 979, 979, 1051, 979, 979, 979, 979, 979, 979, 979, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_10_3_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r suffix2738 = some suffix2748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.l T4_3.l.r T5_4.r.r ([0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix2748
  | decide +kernel

theorem ok_root_10_3_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l suffix2748 = some suffix2763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.l ([0, 1051, 1051, 1051, 1051, 1051, 979, 1051, 1051, 1051, 1051, 1051, 979, 979, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix2763
  | decide +kernel

theorem ok_root_10_3_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r suffix2763 = some suffix2770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.l T5_4.r.r ([0, 1051, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix2770
  | decide +kernel

theorem ok_root_10_3_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l suffix2770 = some suffix2791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_11.l.l T2_1.l.l T3_10.l.r T4_3.l.r T5_4.r.l ([0, 1051, 1051, 1051, 1051, 979, 979, 979, 979, 979, 1051, 979, 1051, 979, 979, 979, 979, 979, 979, 979, 979] ++ tail) = some tail from by
      intro tail
      rfl) suffix2791
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_01
