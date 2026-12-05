import MUB6Joint.FirstArithmetic.Parts.Slab08_03.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_2 : run_root_4 T4_2 suffix2644 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([2099139280653144062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2645 = some suffix2645 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2645
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2645 = some suffix2646 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([4250437504576845786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2646
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix2646 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 17, 0, 4610359191700978602, 9, 4429995743385754226, 4609884890115791370, 3809075446785853746, 4259425883285228314, 9, 4610544262445070858, 4610245589623322890, 3529904848878660122, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1115 = some suffix2660 := by
  have h12 : allH [] run_root_4 suffix2660 = some suffix2660 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_3.v).add T3_5.v).add v.v) T1_8 T2_3 T3_5 v L5

noncomputable def run_root_5_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_5.v).add T4_0.v).add v.v) T1_8 T2_3 T3_5 T4_0 v

theorem ok_root_5_0_0 : run_root_5_0 T5_0 suffix2660 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_5_0_1 : run_root_5_0 T5_1 suffix2660 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_5_0_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.l T4_0.l T5_2.l suffix2662 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.l T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_5_0_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.l T4_0.l T5_2.r suffix2662 = some suffix2663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.l T4_0.l T5_2.r ([4266864055836219698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2663
  | decide +kernel

theorem ok_root_5_0_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.l T4_0.r T5_2.l suffix2663 = some suffix2664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.l T4_0.r T5_2.l ([3627712836085488362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2664
  | decide +kernel

theorem ok_root_5_0_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.l T4_0.r T5_2.r suffix2664 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.l T4_0.r T5_2.r ([0, 4266221684278696170, 4255908943522412634, 4427589928263621386, 17, 5, 3760513684540463546, 3234717324762160002, 3116498495588133498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_5_0_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.r T4_0.l T5_2.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_5_0_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.r T4_0.l T5_2.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.r T4_0.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_5_0_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.r T4_0.r T5_2.l suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.l T3_5.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_5_0_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.r T4_0.r T5_2.r suffix2673 = some suffix2673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.l T3_5.r T4_0.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2673
  | decide +kernel

theorem ok_root_5_0_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.l T4_0.l T5_2.l suffix2673 = some suffix2674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.l T4_0.l T5_2.l ([3371988735909434534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2674
  | decide +kernel

theorem ok_root_5_0_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.l T4_0.l T5_2.r suffix2674 = some suffix2686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.l T4_0.l T5_2.r ([0, 4609322088426149306, 21, 21, 21, 3744956810264581970, 4608254732564452874, 4187224418499433498, 4186969005770151098, 4609067928527983422, 3808403141313958846, 4609270604745535622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2686
  | decide +kernel

theorem ok_root_5_0_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.l T4_0.r T5_2.l suffix2686 = some suffix2691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.l T4_0.r T5_2.l ([0, 5, 3119236580544355018, 3484762580939970538, 3399237108152408562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2691
  | decide +kernel

theorem ok_root_5_0_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.l T4_0.r T5_2.r suffix2691 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.l T4_0.r T5_2.r ([0, 4608829017968318234, 4607418086483838530, 4608225743032793386, 4048742639336105978, 4609426636831282346, 4608130114660336582, 4608985874876769946, 4607390633448056130, 4607831194444677686, 0, 5, 3951268984174679650, 5, 5, 4312075803526435838, 5, 4383957037936022722, 5, 4176958915826684870, 5, 3308081413286270562, 5, 3208878784363108178, 5, 0, 4607287335087248474, 21, 4282931009832162738, 17, 4607594820951831462, 17, 4607840917633528638, 21, 4607488773495759906, 17, 21, 21, 4608034174573023894, 21, 3679863106466723498, 3323665086968121082, 3526327165543364578, 17, 5, 17, 4292387840278500482, 3580370214130066898, 2055, 3314657509832083154, 4113039266412499782, 4174845588968399686, 4112700505422042078, 3832571647971648658, 0, 5, 3960029532349536106, 3959734391155988682, 3574398828448585522, 4455811729539995098, 4104416149876643722, 4221853831274697826, 2875058429968259442, 2712699827438754530, 5, 2714378996233017578, 3082645641394919570, 2570289754297866762, 2902325202266364482, 3289890664002623090, 3208711212514678618, 0, 17, 17, 17, 17, 17, 4499102911784265058, 17, 17, 17, 4607752424936624990, 17, 17, 17, 3161535080414583066, 17, 17, 17, 3742807339166602874, 17, 17, 17, 2055, 17, 2075, 17, 4094272510504211642, 17, 3967757991393990170, 17, 5, 4157683699132929250, 3388547832125331362, 3886614449397962306, 0, 3899041005051057234, 4609708670593528406, 3935130838110311674, 4609611364083020606, 21, 5, 4609638268009451966, 4376940886727070294, 4610060058880618862, 4322914690872283990, 4610015507428266558, 21, 4214477289368326742, 4609972107076907222, 5, 3664296354437403842, 3030031054892177162, 2055, 5, 5, 3610085930494334034, 3435759547069764826, 4268389388888576574, 3390881292328375714, 2067, 5, 4006842425002693070, 3408403818340160634, 4024865198966837822, 0, 21, 21, 4608130252518376206, 4237894673536173038, 21, 21, 4608469117229248926, 21, 21, 21, 4608697067816878622, 21, 21, 21, 21, 21, 2051, 4039737281557300234, 2055, 2071, 4599700481890062526, 4607305382188269838, 4608408360889413982, 4291938706976637566, 2051, 4607384056502714798, 2051, 2051, 4519136434330349574, 21, 4609023374227279942, 4607586066983796886, 0, 3971238113098864090, 4609505128402621530, 4321168666676459026, 4573512258902160038, 3800118901821101378, 4609988423649862462, 9, 3988324506129548642, 4609927615728914838, 9, 2931048092092340234, 2055, 2796053799964252490, 2059, 5, 3564996779973809410, 3492885928668567034, 3255834257909757626, 2059, 2913147269631645706, 2059, 3372480115110843674, 4024891012080997094, 3763584991423157354, 0, 4607857101461095430, 3976685577430279450, 4607531053657924930, 17, 4608270870338642518, 4472081717374386870, 4608041759854994222, 17, 4608529418302710526, 4589174671561966350, 4608352865375888394, 4291936709751178362, 4608758572331180398, 4607637851648164222, 4608608583709909558, 4607391234814943790, 2055, 2055, 2055, 2055, 4608051732994445886, 3931650333135807494, 4157585650272982098, 3625405210657957210, 2055, 2055, 2055, 2055, 4608820574813942014, 4607198768568131886, 4473518453815185998, 4201865533670441742, 3781161409644074026, 4608531699129905326, 3726818709403079938, 4535413983431610718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_5_0_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.r T4_0.l T5_2.l suffix2921 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_5_0_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.r T4_0.l T5_2.r suffix2921 = some suffix2922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.r T4_0.l T5_2.r ([4033240160769414298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2922
  | decide +kernel

theorem ok_root_5_0_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.r T4_0.r T5_2.l suffix2922 = some suffix2922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.l T2_3.r T3_5.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2922
  | decide +kernel

theorem ok_root_5_0_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.r T4_0.r T5_2.r suffix2922 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.l T2_3.r T3_5.r T4_0.r T5_2.r ([3852551119196656558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_5_0_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.l T4_0.l T5_2.l suffix2923 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.l T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_5_0_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.l T4_0.l T5_2.r suffix2923 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.l T4_0.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_5_0_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.l T4_0.r T5_2.l suffix2923 = some suffix2923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2923
  | decide +kernel

theorem ok_root_5_0_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.l T4_0.r T5_2.r suffix2923 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.l T4_0.r T5_2.r ([0, 2837602006485441370, 5, 2242801039789702150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_5_0_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.r T4_0.l T5_2.l suffix2927 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_5_0_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.r T4_0.l T5_2.r suffix2927 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.r T4_0.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_5_0_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.r T4_0.r T5_2.l suffix2927 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.l T3_5.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_5_0_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.r T4_0.r T5_2.r suffix2927 = some suffix2927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.l.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.l T3_5.r T4_0.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2927
  | decide +kernel

theorem ok_root_5_0_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.l T4_0.l T5_2.l suffix2927 = some suffix2928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.l T4_0.l T5_2.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2928
  | decide +kernel

theorem ok_root_5_0_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.l T4_0.l T5_2.r suffix2928 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.l T4_0.l T5_2.r ([0, 5, 3528055450576623658, 3174006981560112874, 4168534373294937242, 5, 3636959526869013326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_5_0_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.l T4_0.r T5_2.l suffix2935 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.l T4_0.r T5_2.l ([0, 2606772369427011866, 2183530100497062642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_5_0_2_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.l suffix2939 = some suffix2943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.l ([0, 5, 2191391238966483330, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2943
  | decide +kernel

theorem ok_root_5_0_2_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.r suffix2943 = some suffix2960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.r ([0, 5, 2306678636155525650, 2486101341128796474, 2703509974604486666, 2792680367115134914, 2784578787642186754, 2594187732085188770, 5, 13, 2964779957156320922, 3062764404116473466, 5, 1343783526659218274, 1811247491901565490, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2960
  | decide +kernel

theorem ok_root_5_0_2_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.l suffix2960 = some suffix2972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.l ([0, 5, 1596221171408313526, 5, 1894074232678128354, 1669768337548123034, 1524673149654801574, 5, 2272262063587858738, 809067941663349998, 250577397202558686, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2972
  | decide +kernel

theorem ok_root_5_0_2_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.r suffix2972 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.r ([0, 2018043639926184834, 17, 1666340562297101614, 17, 5, 17, 2459431339523316202, 17, 2315619044570439318, 2350887541560813954, 1495203553345191374, 17, 2766318039879129002, 2873305305122662234, 2486725307160074522, 17, 1149627365615000718, 870650479255534838, 1522762029161401122, 230818275008577318, 1189205385800625214, 1595905941885172258, 1991294720660531506, 1140760904804088762, 1711798865014204970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_5_0_2_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.l suffix2998 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_5_0_2_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.r suffix2998 = some suffix2999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.r ([3063911779412219618] ++ tail) = some tail from by
      intro tail
      rfl) suffix2999
  | decide +kernel

theorem ok_root_5_0_2_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.l suffix2999 = some suffix3000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3000
  | decide +kernel

theorem ok_root_5_0_2_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.r suffix3000 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.r ([2603731305799620634] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_5_0_2_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.l suffix3001 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.l ([0, 5, 2067, 5, 2067, 5, 5, 2616210465839126266, 2067, 2445231546026694618, 2063, 3119818411077538906, 5, 3002759704704193786, 5, 5, 1246466650677451506, 5, 5, 1841469377875024010, 1580690491932940754, 2063, 5, 5, 2093248521925826378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_5_0_2_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.r suffix3026 = some suffix3058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.r ([0, 2071, 3071956320411027082, 2067, 2071, 3388689939192353810, 3491019784954471450, 3235338742025688282, 3351047556843201746, 2051, 3607946248459486306, 2051, 2051, 3853000247856861566, 4013578079184355710, 2067, 2067, 1758686438130022778, 2144870105817565378, 2071, 1856389041098770874, 5, 2019851056711735258, 2306924926400227202, 2071, 2379242004105078690, 2063, 2071, 2587902572094297362, 2793749092551091498, 2067, 2071] ++ tail) = some tail from by
      intro tail
      rfl) suffix3058
  | decide +kernel

theorem ok_root_5_0_2_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.l suffix3058 = some suffix3090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.l ([0, 2003474316980656618, 2067, 1733389769901087546, 2059, 5, 2578972859321816906, 5, 2362782141693040730, 2229269282007554306, 2059, 1986083174412941890, 2059, 2570945445287171842, 2840686880675075538, 2408956136863569898, 2615585514740258546, 5, 737629961124322478, 729298815961537806, 44163167449784070, 5, 5, 1336252255640230514, 1292530080966392546, 2063, 1035824494335581178, 189148120855273022, 5, 1787091416355182666, 1562420680924862890, 1399895802754636186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3090
  | decide +kernel

theorem ok_root_5_0_2_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.r suffix3090 = some suffix3123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.r ([0, 2055, 2055, 2055, 2055, 2067, 2071, 2075, 2075, 2055, 2055, 2055, 2055, 2067, 2067, 2059, 2075, 2075, 1486794804600867570, 2075, 1013538611878235278, 2071, 2018421871499176058, 2075, 1626274452843674714, 2063, 2071, 2059, 2075, 2067, 2071, 2075, 2075] ++ tail) = some tail from by
      intro tail
      rfl) suffix3123
  | decide +kernel

theorem ok_root_5_0_2_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.l suffix3123 = some suffix3124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.l ([2903241317754607122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3124
  | decide +kernel

theorem ok_root_5_0_2_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.r suffix3124 = some suffix3125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.r ([3307642832658895774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3125
  | decide +kernel

theorem ok_root_5_0_2_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.l suffix3125 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.l ([2515764444076709642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_5_0_2_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.r suffix3126 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.r ([0, 3280532557321475154, 3769794362226586326, 3145248457938179354, 3517319881064985606, 5, 4130671422001385726, 3352721783710028810, 4085274760445956454, 3609682032029864494, 4211428343163875334, 3483457762522829534, 4183852488946651238, 3636844315709280734, 4095121513702150150, 3573714550156956230, 4130855573237690374, 2335128826767480490, 2550092918795490834, 2064789600970217362, 2279586670284936962, 3108816324357264326, 5, 2910398481996731498, 2479639590055449898, 2775479608467477522, 2173333041164850714, 2075, 5, 3325279308989075870, 2677771254978581666, 3117867418647532070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_5_0_2_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.l suffix3158 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_5_0_2_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.r suffix3158 = some suffix3159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.l T5_2.r.r ([1497046651519875866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3159
  | decide +kernel

theorem ok_root_5_0_2_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.l suffix3159 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.l ([718741025861934254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_5_0_2_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.r suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.l T4_0.r.r T5_2.r.r ([699320179796876366] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_5_0_2_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.l suffix3161 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_5_0_2_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.r suffix3161 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_5_0_2_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.l suffix3161 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_5_0_2_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.r suffix3161 = some suffix3162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.l.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.l T3_5.l.r T4_0.r.r T5_2.r.r ([1415603627418106250] ++ tail) = some tail from by
      intro tail
      rfl) suffix3162
  | decide +kernel

theorem ok_root_5_0_2_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.l suffix3162 = some suffix3163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.l ([1408983333722921498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3163
  | decide +kernel

theorem ok_root_5_0_2_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.r suffix3163 = some suffix3174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.l T5_2.r.r ([0, 412400420381424830, 1140892844213267258, 5, 881416896003201770, 13, 151842552521030870, 1132123139155733226, 1480404443538151442, 953474491177023842, 1569095449096636570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3174
  | decide +kernel

theorem ok_root_5_0_2_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.l suffix3174 = some suffix3175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.l ([44427711405366454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3175
  | decide +kernel

theorem ok_root_5_0_2_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.r suffix3175 = some suffix3201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.l.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.l T4_0.r.r T5_2.r.r ([0, 6953085462228446, 762414553746132030, 6820620349656574, 302840683685932414, 520460424106466194, 1217401262032996930, 6935571541155070, 834401779785976658, 7480421387627894, 609512068409977934, 7286345036311990, 5827331027873278, 187888943021185842, 1159091961254676914, 7506802174917686, 627473691321240346, 249452797439331422, 7533043260083502, 6575075950234990, 21, 6521835904847214, 7735766235741214, 466021403462265698, 7533009596157022, 6557433033608302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3201
  | decide +kernel

theorem ok_root_5_0_2_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.l suffix3201 = some suffix3202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3202
  | decide +kernel

theorem ok_root_5_0_2_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.r suffix3202 = some suffix3203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.l T5_2.r.r ([1984253371237799514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3203
  | decide +kernel

theorem ok_root_5_0_2_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.l suffix3203 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.l ([1399285685139019938] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_5_0_2_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.r suffix3204 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_3.r.r.v).add T3_5.l.r.v).add T4_0.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_3.r.r T3_5.l.r T4_0.r.r T5_2.r.r ([0, 5, 13, 1060865527976565186, 1361498858635303218, 1929172314570880778, 1462169508004239290, 1695213831678949178, 998289856029268194, 1271699545013549130, 5, 13, 5, 1911465779455538602, 5, 13, 7823753740434218, 502085385590999642, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_5_0_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.l.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.l T4_0.r T5_2.r suffix2938 = some suffix3224 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_3.r T3_5.l T4_0.r T5_2.r suffix2939 = some suffix3224
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3158)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3001)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2998)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2960)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2943)
            · exact ok_root_5_0_2_b27_b0
            · exact ok_root_5_0_2_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2972)
            · exact ok_root_5_0_2_b27_b2
            · exact ok_root_5_0_2_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2999)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2998)
            · exact ok_root_5_0_2_b27_b4
            · exact ok_root_5_0_2_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3000)
            · exact ok_root_5_0_2_b27_b6
            · exact ok_root_5_0_2_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3123)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3058)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3026)
            · exact ok_root_5_0_2_b27_b8
            · exact ok_root_5_0_2_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3090)
            · exact ok_root_5_0_2_b27_b10
            · exact ok_root_5_0_2_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3124)
            · exact ok_root_5_0_2_b27_b12
            · exact ok_root_5_0_2_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3126)
            · exact ok_root_5_0_2_b27_b14
            · exact ok_root_5_0_2_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3162)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3161)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3158)
            · exact ok_root_5_0_2_b27_b16
            · exact ok_root_5_0_2_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3160)
            · exact ok_root_5_0_2_b27_b18
            · exact ok_root_5_0_2_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3161)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3161)
            · exact ok_root_5_0_2_b27_b20
            · exact ok_root_5_0_2_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3161)
            · exact ok_root_5_0_2_b27_b22
            · exact ok_root_5_0_2_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3201)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3174)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3163)
            · exact ok_root_5_0_2_b27_b24
            · exact ok_root_5_0_2_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3175)
            · exact ok_root_5_0_2_b27_b26
            · exact ok_root_5_0_2_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3203)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3202)
            · exact ok_root_5_0_2_b27_b28
            · exact ok_root_5_0_2_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3204)
            · exact ok_root_5_0_2_b27_b30
            · exact ok_root_5_0_2_b27_b31

theorem ok_root_5_0_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.r T4_0.l T5_2.l suffix3224 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_5_0_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.r T4_0.l T5_2.r suffix3224 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.l.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.r T4_0.l T5_2.r ([3493019388817184306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_5_0_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.r T4_0.r T5_2.l suffix3225 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.l.v) T1_8.r T2_3.r T3_5.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_5_0_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.r T4_0.r T5_2.r suffix3225 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_3.r.v).add T3_5.r.v).add T4_0.r.v).add T5_2.r.v) T1_8.r T2_3.r T3_5.r T4_0.r T5_2.r ([0, 3307941530718704366, 3001274758793794310, 1947898896281769290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_5_0_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_5.v).add T4_0.v).add T5_2.v) T1_8 T2_3 T3_5 T4_0 T5_2 suffix2661 = some suffix3229 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_3 T3_5 T4_0 T5_2 suffix2662 = some suffix3229
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2923)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2663)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2662)
            · exact ok_root_5_0_2_b0
            · exact ok_root_5_0_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2664)
            · exact ok_root_5_0_2_b2
            · exact ok_root_5_0_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
            · exact ok_root_5_0_2_b4
            · exact ok_root_5_0_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2673)
            · exact ok_root_5_0_2_b6
            · exact ok_root_5_0_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2921)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2686)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2674)
            · exact ok_root_5_0_2_b8
            · exact ok_root_5_0_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2691)
            · exact ok_root_5_0_2_b10
            · exact ok_root_5_0_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2922)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2921)
            · exact ok_root_5_0_2_b12
            · exact ok_root_5_0_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2922)
            · exact ok_root_5_0_2_b14
            · exact ok_root_5_0_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2923)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2923)
            · exact ok_root_5_0_2_b16
            · exact ok_root_5_0_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2923)
            · exact ok_root_5_0_2_b18
            · exact ok_root_5_0_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
            · exact ok_root_5_0_2_b20
            · exact ok_root_5_0_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2927)
            · exact ok_root_5_0_2_b22
            · exact ok_root_5_0_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3224)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2935)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2928)
            · exact ok_root_5_0_2_b24
            · exact ok_root_5_0_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2938)
            · exact ok_root_5_0_2_b26
            · exact ok_root_5_0_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3224)
            · exact ok_root_5_0_2_b28
            · exact ok_root_5_0_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3225)
            · exact ok_root_5_0_2_b30
            · exact ok_root_5_0_2_b31


end MUB6Joint.Seed0Native.Slab08_03
