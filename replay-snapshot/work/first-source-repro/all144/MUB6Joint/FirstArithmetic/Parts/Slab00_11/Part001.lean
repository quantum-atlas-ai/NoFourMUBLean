import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_1_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.r T4_1.l T5_5.r suffix925 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.r T4_1.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_5_1_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.r T4_1.r T5_5.l suffix925 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_5.r T4_1.r T5_5.l ([0, 4608129597988425046, 4608891043856104510, 3753505727709191398] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_5_1_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.r T4_1.r T5_5.r suffix929 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_5.r.v).add T4_1.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_5.r T4_1.r T5_5.r ([0, 4345980308551985802, 0, 4147822147522841702, 17, 4345980187320167758, 3535332512863611650, 4481088743017770182, 3760513000895220386, 4607409073885105502, 287, 3895620808891256166, 17, 17, 4228887464465309206, 3413736104507313050, 4057750318485695710, 3278627806977182378, 4228886666146811478, 3044440325974780674, 4445060281349397886, 3431750619492264570, 287, 287, 3589376352476372574, 2666138644428024754, 3760768658578611918, 2711175254906526690, 0, 2909332388601694466, 3188556011981899962, 3035433453029009482, 2458972898869036578, 2792239481097005434, 9, 2648124482599274458, 2008613310498039442, 9, 9, 1828469857609517234, 9, 4607717410773506322, 4093779735129351578, 0, 4607497644737944718, 4057750966967118450, 4607910691495496894, 287, 5, 4544140413657135610, 4608407945427475470, 4460168301930091622, 3679448899032865610, 4607304589996523198, 3670441768388484034, 5, 3976863186170215314, 5, 3697463822165080586, 4302154486966656286, 287, 5, 5, 291, 5, 2621780947942513386, 5, 0, 3332671590891104234, 2801246955657725394, 3589376736641557502, 2476987791500928034, 3571363058336007802, 2864298003472769958, 3589386493658088562, 2495152522732224718, 2882311946082052322, 2332872852255876754, 2945591649126709194, 2288048512079217898, 2612096519122097714, 291, 1280042022486360686, 2414967338287404266, 3892534276121432318, 1159109324117229686, 1702976384974731130, 1139982451676202178, 1676803609918502482, 1172286103014802382, 3422742986445610230, 2603088035198929362, 3315695191284783930, 2594090976784504706, 0, 3643911425518214950, 1891844621853309578, 2675463203894335946, 3181188931701972062, 2730608243922749802, 1469356243146512970, 9, 0, 9, 9, 0, 5, 5, 3131969990970840898, 1561301493858964970, 5, 5, 0, 9, 754409424991294398, 9, 538967148094632454, 502612534857507118, 555811923854579186, 637527627728753930, 9, 9, 107267735927018054, 763461059859191378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_5_1_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_5.v).add T4_1.v).add T5_5.v) T1_0 T2_11 T3_5 T4_1 T5_5 suffix82 = some suffix1053 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_11 T3_5 T4_1 T5_5 suffix83 = some suffix1053
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix411)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_5_1_5_b0
            · exact ok_root_5_1_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
            · exact ok_root_5_1_5_b2
            · exact ok_root_5_1_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix131)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix130)
            · exact ok_root_5_1_5_b4
            · exact ok_root_5_1_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix189)
            · exact ok_root_5_1_5_b6
            · exact ok_root_5_1_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix329)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
            · exact ok_root_5_1_5_b8
            · exact ok_root_5_1_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix327)
            · exact ok_root_5_1_5_b10
            · exact ok_root_5_1_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix329)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix329)
            · exact ok_root_5_1_5_b12
            · exact ok_root_5_1_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_5_1_5_b14
            · exact ok_root_5_1_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix919)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix499)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix413)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix412)
            · exact ok_root_5_1_5_b16
            · exact ok_root_5_1_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix454)
            · exact ok_root_5_1_5_b18
            · exact ok_root_5_1_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix501)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix500)
            · exact ok_root_5_1_5_b20
            · exact ok_root_5_1_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix607)
            · exact ok_root_5_1_5_b22
            · exact ok_root_5_1_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix919)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix919)
            · exact ok_root_5_1_5_b24
            · exact ok_root_5_1_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
            · exact ok_root_5_1_5_b26
            · exact ok_root_5_1_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix925)
            · exact ok_root_5_1_5_b28
            · exact ok_root_5_1_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix929)
            · exact ok_root_5_1_5_b30
            · exact ok_root_5_1_5_b31

theorem ok_root_5_1_6 : run_root_5_1 T5_6 suffix1053 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_6 ([0, 4607426375998808366, 3517318372648224290, 4373000288192866058, 0, 3215576649155350942, 1, 1, 0, 2531030226895914362, 2495389407610437638, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1_7 : run_root_5_1 T5_7 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1_8 : run_root_5_1 T5_8 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1_9 : run_root_5_1 T5_9 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1_10 : run_root_5_1 T5_10 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1_11 : run_root_5_1 T5_11 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix76 = some suffix1065 := by
  have h12 : allH [] run_root_5_1 suffix1065 = some suffix1065 := rfl
  have h11 := prepend (f := run_root_5_1) ok_root_5_1_11 h12
  have h10 := prepend (f := run_root_5_1) ok_root_5_1_10 h11
  have h9 := prepend (f := run_root_5_1) ok_root_5_1_9 h10
  have h8 := prepend (f := run_root_5_1) ok_root_5_1_8 h9
  have h7 := prepend (f := run_root_5_1) ok_root_5_1_7 h8
  have h6 := prepend (f := run_root_5_1) ok_root_5_1_6 h7
  have h5 := prepend (f := run_root_5_1) ok_root_5_1_5 h6
  have h4 := prepend (f := run_root_5_1) ok_root_5_1_4 h5
  have h3 := prepend (f := run_root_5_1) ok_root_5_1_3 h4
  have h2 := prepend (f := run_root_5_1) ok_root_5_1_2 h3
  have h1 := prepend (f := run_root_5_1) ok_root_5_1_1 h2
  have h0 := prepend (f := run_root_5_1) ok_root_5_1_0 h1
  exact h0

noncomputable def run_root_5_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_5.v).add T4_2.v).add v.v) T1_0 T2_11 T3_5 T4_2 v

theorem ok_root_5_2_0 : run_root_5_2 T5_0 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_2_1 : run_root_5_2 T5_1 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_2_2 : run_root_5_2 T5_2 suffix1065 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_5_2_3 : run_root_5_2 T5_3 suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_3 ([2912824202854689966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_5_2_4 : run_root_5_2 T5_4 suffix1066 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_2 T5_4 ([0, 4608976946790370710, 4465293479783828750, 3852928033540926790, 4014976665500388598, 4609909495791398326, 4070094482224226302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_5_2_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_2.l T5_5.l suffix1074 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_2.l T5_5.l ([0, 4608484434812709810, 4608467391878786310, 4608040678590246094, 4608528345920941478, 13, 13, 4419588148555410218, 4463801710215499102, 4608634260208061710, 4608233789211684078, 4122552882890042582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_5_2_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_2.l T5_5.r suffix1086 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_2.l T5_5.r ([0, 4608110480998947530, 4607380946259385414, 4454935247849897198, 4167219444150389234, 4148048359584824526, 4571536257744739422, 3877604182201883122, 3689978620860750778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_5_2_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_2.r T5_5.l suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.l T4_2.r T5_5.l ([3573588717197995334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_5_2_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_2.r T5_5.r suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.l T4_2.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_5_2_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_2.l T5_5.l suffix1097 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_2.l T5_5.l ([0, 4608792615619119858, 9, 4608423634743667742, 9, 9, 4609117959383067530, 4609003387171261074, 13, 4609329263259650426, 4608951228509072558, 0, 4608696330748316678, 4608511509908786066, 9, 4608880541954755458, 9, 4608722744847616842, 9, 4608459184070134942, 4608199665150970966, 9, 4608546754175462486, 9, 4608424077049465870, 9, 4608766793797241870, 4608854488707820574, 4608695970264828842, 13, 4609135250787560346, 4609021751788260338, 4608924840330963794, 9, 4609337775524285242, 4608599792784829654, 4608335824287960214, 4608924917346561254, 4608757568417262758, 4608793426956070054, 4608599852947983422, 4609100985109949614, 4609004039259360326, 9, 4537156726887763190, 9, 4609109858831190786, 4537553091903843290] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_5_2_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_2.l T5_5.r suffix1145 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_2.l T5_5.r ([0, 4608519902782830946, 4608933799926835122, 4607917911337503466, 4517116131491059810, 4608475809939954626, 4608450559969290554, 4607874828852221274, 4608977753825360394, 4608529381369460186, 4563800093830916274, 4437417830060094802, 3870879069938567434, 4609285214574544570, 4609162173157331342, 0, 4608234312988240594, 4607803193159899546, 4608686770479020722, 4509343481603881290, 4608511552967674466, 4608181622539417842, 4608950859268581954, 4608739504305911978, 4607803815455484882, 4607214486203402978, 4608234347104660426, 4607724010903771842, 4608120603485383530, 4607645649182992962, 4608529187851668314, 4608164030093310482, 4608431838693608130, 4607960913259575578, 4257801609334028858, 3816360885555173490, 4608757517288991282, 4608440609323391026, 4519247881897515506, 4059827944031623114, 4607909106712914958, 4571158936135260890, 4608449370464865294, 4409820087305427578, 4608287531793263490, 287, 4608819072458222450, 295, 0, 4535129830290478994, 4607662610668254866, 3958670070123731178, 4318957108171987130, 4354986854227048514, 3706468852204615210, 4607521812815574986, 4022167696169760338, 3379335800561636930, 4319774758762706106, 3369524730146058822, 3600346433619539218, 3670439445367420978, 3008410695952176642, 3616896549180667778, 2756736062284887290, 295, 3269619568837489706, 295, 2946239176099492694, 0, 13, 4519344638677621258, 4608713201414126522, 4464289892879915618, 4608986103468165946, 4608748291490240978, 9, 13, 13, 3979282119786490194, 3546962944421255058, 4176824776719891274, 3609274467390724450, 13, 13, 4474326234514279202, 3879789511851718874, 3925362069266729538, 3398458505742768210, 0, 3046139796855281426, 3298702015516710410, 0, 4608775598807575026, 4608538070288918594, 4609188559779088850, 4609065217252636674, 21, 21, 9, 4609355745852454754, 4608415409889446650, 4608050441075968402, 4608810821582629602, 4608546874695002466, 21, 4608415659157072106, 9, 4608898928692938938, 4609065603706726818, 4608889510496884554, 4609583954569054578, 4357399770637342450, 21, 4609294448406111834, 4609830519875234026, 4609979710270838258, 4608635166269844210, 287, 4609153572908018386, 295, 4608969632385092194, 291, 4609452889010907714, 295, 0, 4608155449357202834, 1, 4608836313225737482, 1, 1, 4607478841583179594, 4102785748086207602, 4608102629580994242, 4175352708015846206, 4607998034208245314, 1, 4608599887795451338, 1, 4608502285675180742, 1, 3879965434442494854, 1, 1, 1, 295, 3679447332522135766, 295, 3162856302485434654, 2975, 1, 295, 1, 0, 9, 4402444562672777162, 9, 4609109214578817314, 9, 4420529329565726930, 9, 4609417343946197122, 4204690799263172874, 3754383613717878514, 4015900255046555186, 4609715886996892338, 4213425319768774698, 4204831536390769170, 3637430760655509458, 4564917728706112018, 4610190721577858882, 9, 3935002587210889010, 0, 4608836235593446970, 4609294001570977106, 1, 3317569634914849914, 1, 3591875795619746986, 2785556056879657406, 3101528794062198082, 3988755512362373822, 1, 3363128998278804490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_5_2_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_2.r T5_5.l suffix1330 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.l T3_5.r T4_2.r T5_5.l ([3871160835433622822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_5_2_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_2.r T5_5.r suffix1331 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_5.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.l T3_5.r T4_2.r T5_5.r ([0, 3452290594698771170, 3898621946152245722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_5_2_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_2.l T5_5.l suffix1334 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_2.l T5_5.l ([0, 4607495831772818966, 4589964766795935534, 4607618612279504606, 4293074139224977406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_5_2_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_2.l T5_5.r suffix1339 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_2.l T5_5.r ([0, 4030727551938489470, 4291935620931346086, 3886612020651044134, 3071461047164324506, 3751749200886816766, 2585071501413325862, 3197562205585591550, 2639115542160256910, 1855489731948686338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_5_2_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_2.r T5_5.l suffix1349 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.l T4_2.r T5_5.l ([2956314771113197566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_5_2_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_2.r T5_5.r suffix1350 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.l T4_2.r T5_5.r ([1343081002288726014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_5_2_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_2.l T5_5.l suffix1351 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_11.r T3_5.r T4_2.l T5_5.l ([0, 4607988739038621038, 4248320678407212398, 4464423718841592934, 9, 4607461557421543142, 3968807900455136782, 4302026375404735838, 9, 4608758190977060358, 4608217188592004598, 9, 4284648057257447110, 4474090418913906006, 4608829032058457326, 3978940561529777334, 4436562274984341502, 3707871715051548662, 4383342037736300246, 3510408738191723950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_5_2_5_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.l suffix1372 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.l ([4571159686978194566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_5_2_5_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.r suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.r ([3715476239783152034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_5_2_5_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.l suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.l ([4535649343355633070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_5_2_5_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.r suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.r ([3823562175020497546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_5_2_5_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.l suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.l ([4607848671582063354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_5_2_5_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.r suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.r ([4282930324870965122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_5_2_5_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.l suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.l ([4158222855926647602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_5_2_5_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.r suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.r ([4607321077641344978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_5_2_5_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.l suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.l ([3904627621084114070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_5_2_5_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.r suffix1381 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_5_2_5_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.l suffix1381 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.l ([3994699449517248134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_5_2_5_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.r suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.r ([3098483511505357562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_5_2_5_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.l suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.l ([4517117684921519310] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_5_2_5_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.r suffix1384 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.r ([3616397975425075514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_5_2_5_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.l suffix1385 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.l ([3815541056194604110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_5_2_5_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.r suffix1386 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.l T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.r ([3535333353205983666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_5_2_5_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.l suffix1387 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.l ([0, 4607373305062984910, 4138814424023092058, 4607759920629599462, 4454065847860653050, 4607716464192072806, 4517116861085100914, 4608111901613116526, 4607548986372148098, 4363994696983309622, 17, 4607250331282435598, 3940656212116712486, 4607312316325588334, 4084771786680560594, 4607655054464331158, 4327965874144521326, 4607355601325075814, 3940655980591164274, 4607829993104862638, 4228885536136248390, 4607786772898770134, 295, 295, 295, 4228886768467643838, 3544339814795004874, 4517116714653077318, 3571361068794342526, 4607242076505566806, 3823563171795184634, 4607655063053954750, 295] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

theorem ok_root_5_2_5_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.r suffix1420 = some suffix1446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.l T5_5.r.r ([0, 17, 3724483009683986882, 3877605946644138346, 17, 4129807010163177826, 3458770984309610266, 17, 17, 3652426128408775234, 17, 3269619903097407834, 17, 3242597643984320826, 2549043680081524442, 295, 2927346727040951970, 295, 2756209383174624578, 17, 2864296160014215722, 17, 3197562987495999962, 17, 295, 2485994178374027130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1446
  | decide +kernel

theorem ok_root_5_2_5_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.l suffix1446 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.l ([0, 4608208052987661558, 4607565723843550270, 4608713304090647814, 4446183134982765546, 4608538086696660078, 4608084942213184362, 4482938304948120614, 4608721954306210626, 4607645760046452310, 4174842937100528902, 4428073142873386518, 4607205238111690382, 4599052105844813238, 4607338085912104238, 4302399187156659478, 4535913217556258078, 4608431752081165814, 4130526541421075542, 4068835142300343502, 3316610860171336346, 295, 295, 4366371878922472598, 295, 4499603074576633854, 1194035995770912766, 4158177728705236902, 3634796330410172406, 4473171072574877390, 295, 4068607534366551542, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_5_2_5_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.r suffix1479 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.l T4_2.l.r T5_5.r.r ([0, 3976683751122680290, 4607240346106009930, 3413734867264850586, 3481288174263229186, 3805548085991434874, 3116497610155907082, 4147820806761429738, 3017935579921774794, 2162287480248727010, 2532764623732463618, 295, 2369813775747380314, 2848438809719158530, 2612094031226903138, 1927547215102203826, 2099166475385305666, 1324600714055382738, 295, 2062655367081850474, 299, 1532127013794477410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_5_2_5_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.l suffix1501 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.l ([0, 4608050827236527106, 4607549622051998442, 4608424300194819074, 4608006546224917202, 4608354421135281050, 4607963184284969538, 4608723513235311506, 4608415744754321954, 4607673050460843278, 4445059919705500674, 4608024601872477478, 4607417877914651726, 4608016209598303398, 4607488736376925098, 4554346555764395158, 4607901800285064090, 4608191564783332430, 291, 4608679249461693526, 295, 4608574383631977410, 291, 4609048908530543546, 295, 4607699619178425798, 4237894629163887670, 4608156620534885902, 295, 4608139604024978750, 4607418861645663238, 4482544194452557078, 303] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_5_2_5_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.r suffix1534 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.l T5_5.r.r ([0, 4246901261815367906, 3643419135807637178, 4607294217837975714, 3832569882003994042, 4607356580762478594, 4003707389263791410, 4607910167461062546, 4436052489425908574, 3832570517146257890, 17, 4021721460701121018, 3395721302272329650, 4183851562631743874, 3598383732071147330, 4553146499682658690, 3733491566122813058, 295, 3143519801178948858, 295, 3089475987520131670, 291, 3490297492143940118, 295, 3270403193942028294, 3431750459975510386, 2855289837200918314, 295, 307, 3796542532018153642, 3035434298986595754, 303, 303] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_5_2_5_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.l suffix1567 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.l ([0, 4572826133592476642, 4608538159853980330, 9, 4600128497664563826, 9, 4608925411100486130, 9, 4446365288327392470, 4607909994957335630, 9, 4365388060828576730, 9, 4518352754139450218, 9, 4239727316431219426, 295, 295, 4240526639909907354, 295, 4357365869372894018, 295, 9, 4259068563483003090, 4302557911967427958, 295, 3987903685830225094, 299, 4167845962080488558, 303, 3916110223690877930, 299] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_5_2_5_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.r suffix1599 = some suffix1631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.l.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.l T3_5.r.r T4_2.l.r T5_5.r.r ([0, 4607970739368810538, 3905066490319074442, 4518755506679969690, 4608573567849969434, 4310830432829567598, 4609338033105966746, 3798488134883209950, 4391016157217294898, 3472282135060256506, 4607698270368217610, 3517616493955118562, 4607734502862375218, 4039735979730621730, 311, 4004471626484675558, 295, 2604462879885226558, 295, 2272242602403164838, 295, 2839283653773430790, 3673802605235975134, 2524998438198702198, 295, 307, 299, 299, 303, 303, 299, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1631
  | decide +kernel

theorem ok_root_5_2_5_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.l suffix1631 = some suffix1645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.l ([0, 1, 17, 4327966389455965622, 17, 4580167822090153662, 3886613609146477718, 1, 3170541329199320222, 4147822653653372510, 3472282813344599110, 4363995306398076910, 3449764729090403598, 3098484383583448350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1645
  | decide +kernel

theorem ok_root_5_2_5_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.r suffix1645 = some suffix1652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.l T5_5.r.r ([0, 17, 17, 17, 2783232096689228458, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1652
  | decide +kernel

theorem ok_root_5_2_5_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.l suffix1652 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.l ([0, 1, 3661433310013631734, 1, 3760512183564914198, 4490526562971455182, 4057750197007232374, 4157875633589931534, 4310021783444557510, 1, 3607390732813167974, 1, 3661433859160936070, 1, 3026425926199184806, 1, 2756209492921806782, 4139404285053505534, 299, 3797847173913939838, 299, 1, 1, 2909333259128598070, 1, 2585126905067401214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_5_2_5_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.r suffix1678 = some suffix1701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.l T4_2.l.r T5_5.r.r ([0, 17, 2981389646600981354, 3350685202424212242, 17, 3368699317172661138, 2693159562993760490, 17, 2954368787369216994, 17, 2296842950646672130, 17, 1711374664224226202, 1103388938752776338, 299, 1909533761186981978, 299, 1130410794139596698, 1540238728795327458, 2242800532322110346, 17, 1684354255854611494, 1161936691345754418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1701
  | decide +kernel

theorem ok_root_5_2_5_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.l suffix1701 = some suffix1724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.l ([0, 4607277690122579486, 4048743496337255502, 4607594125839625814, 4255908975722941702, 13, 13, 4490958001025756574, 4607339520278965550, 3841578153903942942, 13, 4571161331655049038, 3742499095627173022, 4562532119184613350, 3841578261269507494, 4607665297859043046, 4138816360611061014, 4365033511276314254, 4463075670482402966, 4057971202886041598, 3350686340320591294, 4202473650638798846, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1724
  | decide +kernel

theorem ok_root_5_2_5_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.r suffix1724 = some suffix1748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.l T5_5.r.r ([0, 17, 3598383534015859394, 17, 13, 17, 3949664600930011810, 3350685920002254906, 17, 13, 17, 3125506016110332506, 17, 2990398027205487242, 2413937335770195978, 3341679261870500378, 2783232908773271466, 3305650610654030386, 2531031475761907418, 2711175176843119418, 17, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1748
  | decide +kernel

theorem ok_root_5_2_5_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.l suffix1748 = some suffix1781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.l ([0, 4337914417755467214, 4580194330376932894, 4068203957764164910, 4175687962478243134, 4221221126985624838, 4391764485784513742, 9, 4068142634221210654, 4265461566466838246, 3976686133682220558, 3950763480123551270, 4003945088032730822, 4139844570606513662, 4283142250312314446, 9, 3923566355635875182, 4121939762482564846, 299, 3753295108785163798, 299, 4005347652552273342, 303, 3717618292925893894, 299, 3824293954888441854, 3269621718377783102, 3518651398907555734, 2945881342452330494, 3851812600468324150, 3553762314455310166, 3510101596489883214, 3189757556592287478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1781
  | decide +kernel

theorem ok_root_5_2_5_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.r suffix1781 = some suffix1814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_11.r.r.v).add T3_5.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.l.r T2_11.r.r T3_5.r.r T4_2.l.r T5_5.r.r ([0, 3706469778733755154, 3071462352389499034, 299, 3008411734142687282, 4228887669907819266, 3386714648125917122, 311, 307, 3305649828752460698, 17, 3296642616281689118, 2666138699441842562, 3634412944724020154, 13, 3778528192317262966, 2945362253935102202, 299, 307, 299, 299, 303, 303, 299, 307, 2395923357462219690, 1855491351435544818, 299, 1139419208495753346, 2576358051369085778, 1918691769291868178, 311, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix1814
  | decide +kernel

theorem ok_root_5_2_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_5.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_11.r T3_5.r T4_2.l T5_5.r suffix1371 = some suffix1814 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_11.r T3_5.r T4_2.l T5_5.r suffix1372 = some suffix1814
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1387)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1380)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1376)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1374)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1373)
            · exact ok_root_5_2_5_b13_b0
            · exact ok_root_5_2_5_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1375)
            · exact ok_root_5_2_5_b13_b2
            · exact ok_root_5_2_5_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1378)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1377)
            · exact ok_root_5_2_5_b13_b4
            · exact ok_root_5_2_5_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1379)
            · exact ok_root_5_2_5_b13_b6
            · exact ok_root_5_2_5_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1383)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1381)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1381)
            · exact ok_root_5_2_5_b13_b8
            · exact ok_root_5_2_5_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1382)
            · exact ok_root_5_2_5_b13_b10
            · exact ok_root_5_2_5_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1384)
            · exact ok_root_5_2_5_b13_b12
            · exact ok_root_5_2_5_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1386)
            · exact ok_root_5_2_5_b13_b14
            · exact ok_root_5_2_5_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1631)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1501)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1446)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1420)
            · exact ok_root_5_2_5_b13_b16
            · exact ok_root_5_2_5_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1479)
            · exact ok_root_5_2_5_b13_b18
            · exact ok_root_5_2_5_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1534)
            · exact ok_root_5_2_5_b13_b20
            · exact ok_root_5_2_5_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1599)
            · exact ok_root_5_2_5_b13_b22
            · exact ok_root_5_2_5_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1701)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1652)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1645)
            · exact ok_root_5_2_5_b13_b24
            · exact ok_root_5_2_5_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1678)
            · exact ok_root_5_2_5_b13_b26
            · exact ok_root_5_2_5_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1748)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1724)
            · exact ok_root_5_2_5_b13_b28
            · exact ok_root_5_2_5_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1781)
            · exact ok_root_5_2_5_b13_b30
            · exact ok_root_5_2_5_b13_b31


end MUB6Joint.Seed0Native.Slab00_11
