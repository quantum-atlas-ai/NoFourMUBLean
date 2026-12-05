import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_04.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_7.r suffix11545 = some suffix11546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_7.r ([3808171723748332270] ++ tail) = some tail from by
      intro tail
      rfl) suffix11546
  | decide +kernel

theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.l suffix11546 = some suffix11714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.l ([0, 0, 147, 147, 147, 147, 147, 751, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 4608362995598373150, 0, 147, 147, 147, 147, 147, 147, 147, 751, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 4590963627707183110, 4607567918563177794, 4607532580255847366, 4104518275619891726, 4607989572943008534, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 21, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 4609012700250349926, 21, 21, 0, 147, 147, 147, 147, 21, 21, 4490096564352337642, 1355, 147, 147, 147, 147, 21, 21, 21, 147, 147, 147, 147, 21, 147, 147, 147, 147, 21, 4608094508644344842, 4546033733693214726, 4374738695974424582, 4258418542753288198, 4168047681198411782, 9, 9, 4608653523087741086, 21, 21, 4609575477835149374, 4447226349944614918, 21, 21, 4608819979414270638, 4608635382147633550] ++ tail) = some tail from by
      intro tail
      rfl) suffix11714
  | decide +kernel

theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.r suffix11714 = some suffix11725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.r ([0, 21, 4401680725644259334, 4239489712629477382, 4607927923623997910, 21, 4608837019025592422, 21, 4068819084990853126, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11725
  | decide +kernel

theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.l suffix11725 = some suffix11774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.l ([0, 3403529452162443658, 4195490465040035854, 2426635362416506306, 3353941479452979774, 3361977786590051130, 4050470536680043366, 1930805142152542546, 3083163598743139578, 0, 147, 147, 1355, 147, 147, 1355, 1355, 147, 147, 147, 147, 147, 13, 147, 147, 1355, 147, 147, 147, 4177378932354675182, 13, 13, 4474062352407959274, 4608770531077814782, 2741249619562649858, 3664038942790432010, 3619505053301207414, 3952393348856983558, 3610655746162684046, 9, 3951857606527545806, 3290452554479039294, 4042701951571882390, 4276616676884639750, 13, 4456461919821230758, 4609232756088287454, 3407940693648209154, 4015522169567048190] ++ tail) = some tail from by
      intro tail
      rfl) suffix11774
  | decide +kernel

theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.r suffix11774 = some suffix11801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.r ([0, 4132079920446263302, 4041841055718854662, 3880484584554360838, 3862153982130081798, 4608547395070849166, 4509389133457346566, 3798831302577222134, 4176843452165615622, 4465363198441541638, 4258039732592988166, 13, 4096410922031493126, 4608582034870546934, 4608459074469949662, 4402251049998291350, 4546102716312334342, 3916100905622573062, 3772407436115906566, 4275844067012546566, 3817074584071434462, 4132273202841096198, 4015618807362539526, 3925336112368087046, 4572993093765820422, 4339464898531495942, 4186114225384067078] ++ tail) = some tail from by
      intro tail
      rfl) suffix11801
  | decide +kernel

theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_7 T2_4 T3_3 T4_4 T5_7 suffix7587 = some suffix11801 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_3 T4_4 T5_7 suffix7588 = some suffix11801
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11346)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8485)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9364)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11297)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11372)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11388)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11421)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11545)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11714)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix11801 = some suffix11811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_8 ([0, 4032103970091069446, 4032789055946010630, 3977660354040689454, 3762775087887397566, 4409864154752480298, 3808005396811460614, 4176482893981282510, 3952242931552309422, 4446671543207981486] ++ tail) = some tail from by
      intro tail
      rfl) suffix11811
  | decide +kernel

theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix11811 = some suffix11811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11811
  | decide +kernel

theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix11811 = some suffix11811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11811
  | decide +kernel

theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix11811 = some suffix11811 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11811
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix5456 = some suffix11811 := by
  have h12 : allH [] run_root_3_4 suffix11811 = some suffix11811 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

theorem ok_root_3_5 : run_root_3 T4_5 suffix11811 = some suffix11894 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 152089856086417406, 1804368955891805694, 0, 2281873662174083090, 3074208129613231394, 0, 1062115911210629106, 5, 8686525641653518, 1381879414030735506, 8028050552880742, 764570523601468338, 5, 5, 1814260351240238626, 107371175931026710, 1435497307649865914, 0, 5, 5, 5, 5, 2561299149118854290, 3326497781253665206, 2290582703810016946, 5, 5, 5, 2822560944339546838, 5, 5, 5, 2263683341360076922, 13, 13, 0, 13, 224243890505994238, 1291345626473372854, 13, 13, 8712698245881718, 1732905097588832650, 13, 13, 0, 13, 13, 2614805782863615938, 3537595105940550606, 13, 13, 13, 2939258607167862026, 3582851356500685382, 13, 5, 13, 13, 13, 2903475963607619018, 3529230021576643310, 2408019134706088218, 3407343057643762930, 13, 3398440914647069954, 3047124958451054858, 3474747021053023858, 13, 0, 3537885377345540766, 3483235740387636298, 5, 13, 3465317609677321730, 13, 3880387647461068926, 3825861189997425230, 3547050906383299406, 3744795873179718730, 13, 3762212464620466318] ++ tail) = some tail from by
      intro tail
      rfl) suffix11894
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix11894 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 2623672245032188026] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix11896 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix11896 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix11896 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix11896 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix11896 = some suffix11896 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11896
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2943 = some suffix11896 := by
  have h12 : allH [] run_root_3 suffix11896 = some suffix11896 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix11896 = some suffix12061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3217639835739278146, 0, 4246901562155895998, 4607884139346545130, 0, 3823563154934090442, 4607277304063371458, 0, 0, 2658472399886429558, 1848554259212979662, 3063919039364206590, 3679852293640908798, 0, 1, 1, 1451903833174552574, 2082178370700464126, 2820315838570540870, 3860924008516741994, 3037433393230744750, 0, 3508311385403604254, 3508311094591441394, 0, 1632074442772155510, 2370066664515590842, 1803413147910249098, 1658559633480486670, 2693468407594904822, 880368789884808990, 1839037238750723230, 9, 2793347678790212034, 1371454508696116286, 2127654514146572802, 3598514512195484258, 0, 3278628291419221110, 2882311678317760270, 17, 3215577557710421790, 3499304179800935486, 3625405479336864442, 3341678890973490422, 3733491694245956034, 3859592252701084298, 3724484177594780830, 3922642432719424002, 3616397228545354322, 0, 2018552536010330110, 3053448073161256470, 1208928763780395006, 2081655028311576574, 2198239351088418814, 2441863929565073406, 3350685065470480070, 1, 2541083008402345982, 1, 2351950857532763670, 3607390869263620978, 1371234279952912070, 2478468688424393682, 3188556546299415734, 2415018818732510382, 3080943972678168574, 3949663626312444882, 1893422280313360382, 3472878846379835390, 2954448264677462014, 3404728818343185582, 1, 2936503783630884862, 0, 17, 3553346703819365266, 17, 17, 3823561918243827022, 4084772069952296858, 3770231900287793042, 4382448634059289610, 3287934311343725226, 4228886743533111418, 4607311058719594778, 4607496065023014250, 3589375973393148858, 3332670630568808374, 3314656087045467262, 3406034521730103794, 2821190835078576722, 3653591308481378362, 4607505546502863458, 4373001767646050362, 0, 9, 3572373262165391258, 9, 2758166794215274618, 3842359931503205266, 4607488015000164242, 2479118680184921422, 3879016545485060378, 3895621194160646826, 3144416810916502458, 9, 4608297117859763210, 3816582165152396650, 4607601367492589810, 3342742011050331262, 3895620403602005118, 0, 17, 3751504504436381890, 4490200069487720018, 0, 1088043669966143102, 1677803046134632446, 0, 1812656596136402150, 0, 5, 5, 5, 5, 5, 2802204382391425986, 2451805613508362238, 3387885730381429754, 1732082662932684358, 2497307571744537434, 2586202797673455454, 3332696151265533646, 2568495201815363054, 2263263141535464170, 3100492455259068562, 3010604240066985166, 3726166124501399978, 2920795469824940682, 2802956242185620670, 3315728668213877798, 2812103371475565686, 0, 3306795798808753954, 5, 3662284620205914266, 3037378887399897354, 3395720253290519370, 5, 5, 3923990420488451818, 3388870764290545658, 3823782007826021082, 5, 3296640727802353418, 1614839539124002110, 2596210841686555242, 3217109834272864090, 836226978208701042, 2561318032123098746, 2534458789239714898, 2804319851352831386, 2777891844376137734] ++ tail) = some tail from by
      intro tail
      rfl) suffix12061
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix12061 = some suffix12085 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3207770627958664430, 3404728310506147558, 2803062173258681414, 2991390742522527062, 2936353598020738118, 2711173789662779642, 3216385947734110950, 2424899846264020102, 2838338062780464042, 5, 3306150137138508670, 5, 5, 2589268572114014214, 17, 2263966803207755594, 5, 1, 2228453266120929286, 9, 2489767269911646918, 2624097442020827142, 2983805287110033414, 3028990730789117958] ++ tail) = some tail from by
      intro tail
      rfl) suffix12085
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix12085 = some suffix12098 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3244169923943333894, 2856895194561211990, 2650098777026661590, 2405923744446377646, 2260814487188716814, 2756236868151409122, 3055615673422861714, 2819507122251757890, 3154809205844284706, 3398487242811559942, 17, 2814035747075080198, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix12098
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix12098 = some suffix12109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3136549733970427910, 3889742076908548102, 2326279886219517638, 1885059338239148030, 951925690366210046, 409836058443648950, 0, 0, 2326147269544266186, 9, 3002197146527167922] ++ tail) = some tail from by
      intro tail
      rfl) suffix12109
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix12109 = some suffix12116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 2957407692493946886, 0, 0, 535452224180581770, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12116
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix12116 = some suffix12131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 3030323281122918406, 2858662648233836550, 9, 9, 2886067227036917766, 2606461189385437190, 0, 0, 0, 0, 0, 215644883396375414, 1372466819602920906, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12131
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix12131 = some suffix12168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([9, 0, 3066273037858660358, 0, 4608104565691344986, 9, 3493282934056994378, 3093012426114401354, 2850381228546048006, 17, 4608227789489620178, 4609788836940186642, 4448248133270389946, 3574738749762487578, 2742100722822705158, 1265508030140700874, 2867642590011402482, 0, 1931251380595910354, 9, 0, 0, 1841672763826643630, 0, 2201555070059857914, 9, 2552651397919303178, 3263988155151351814, 3665251380183319874, 4610611946969289110, 0, 2903355706933888818, 3708902554447619234, 3583618852344178450, 4609938628638147698, 4591536892328830642, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12168
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12168 = some suffix12181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([4609384746370479514, 4545771387270374866, 3583689349937882218, 17, 17, 4448389661032767806, 4611006726657417782, 17, 17, 17, 3954157402169948178, 0, 3371457243267884778] ++ tail) = some tail from by
      intro tail
      rfl) suffix12181
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_4.v) T1_7 T2_4 L3 L4 L5 suffix0 = some suffix12181 := by
  have h12 : allH [] run_root suffix12181 = some suffix12181 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
