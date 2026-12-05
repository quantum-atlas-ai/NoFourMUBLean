import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_2_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_9.r suffix3502 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_4.r.v).add T3_1.r.v).add T4_2.r.v).add T5_9.r.v) T1_10.r T2_4.r T3_1.r T4_2.r T5_9.r ([0, 3805549885149907114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_1_2_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_4.v).add T3_1.v).add T4_2.v).add T5_9.v) T1_10 T2_4 T3_1 T4_2 T5_9 suffix2747 = some suffix3504 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_4 T3_1 T4_2 T5_9 suffix2748 = some suffix3504
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2749)
            · exact ok_root_1_2_9_b0
            · exact ok_root_1_2_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2750)
            · exact ok_root_1_2_9_b2
            · exact ok_root_1_2_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_1_2_9_b4
            · exact ok_root_1_2_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2752)
            · exact ok_root_1_2_9_b6
            · exact ok_root_1_2_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2753)
            · exact ok_root_1_2_9_b8
            · exact ok_root_1_2_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2754)
            · exact ok_root_1_2_9_b10
            · exact ok_root_1_2_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
            · exact ok_root_1_2_9_b12
            · exact ok_root_1_2_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_1_2_9_b14
            · exact ok_root_1_2_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2994)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2841)
            · exact ok_root_1_2_9_b16
            · exact ok_root_1_2_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2884)
            · exact ok_root_1_2_9_b18
            · exact ok_root_1_2_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_1_2_9_b20
            · exact ok_root_1_2_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2993)
            · exact ok_root_1_2_9_b22
            · exact ok_root_1_2_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_1_2_9_b24
            · exact ok_root_1_2_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
            · exact ok_root_1_2_9_b26
            · exact ok_root_1_2_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_1_2_9_b28
            · exact ok_root_1_2_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
            · exact ok_root_1_2_9_b30
            · exact ok_root_1_2_9_b31

theorem ok_root_1_2_10 : run_root_1_2 T5_10 suffix3504 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_1_2_11 : run_root_1_2 T5_11 suffix3505 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix900 = some suffix3505 := by
  have h12 : allH [] run_root_1_2 suffix3505 = some suffix3505 := rfl
  have h11 := prepend (f := run_root_1_2) ok_root_1_2_11 h12
  have h10 := prepend (f := run_root_1_2) ok_root_1_2_10 h11
  have h9 := prepend (f := run_root_1_2) ok_root_1_2_9 h10
  have h8 := prepend (f := run_root_1_2) ok_root_1_2_8 h9
  have h7 := prepend (f := run_root_1_2) ok_root_1_2_7 h8
  have h6 := prepend (f := run_root_1_2) ok_root_1_2_6 h7
  have h5 := prepend (f := run_root_1_2) ok_root_1_2_5 h6
  have h4 := prepend (f := run_root_1_2) ok_root_1_2_4 h5
  have h3 := prepend (f := run_root_1_2) ok_root_1_2_3 h4
  have h2 := prepend (f := run_root_1_2) ok_root_1_2_2 h3
  have h1 := prepend (f := run_root_1_2) ok_root_1_2_1 h2
  have h0 := prepend (f := run_root_1_2) ok_root_1_2_0 h1
  exact h0

theorem ok_root_1_3 : run_root_1 T4_3 suffix3505 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([2598299914338323590, 2219078354515323322, 1300841009939032202, 324256169465221774, 0, 0, 2362177584250707982, 1794451352620392862, 2515044515500154886, 2317184753396367366, 2686497063896080390, 0, 13, 2982926459382996998, 2621710706867250386, 3198162662453220142, 2937261748868440110, 3233592759455884730, 3243897219223076870, 3589377112469619786, 3125506007521175402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix3526 = some suffix3529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([2919761586256863238, 3171440131817866150, 3073341050696820434] ++ tail) = some tail from by
      intro tail
      rfl) suffix3529
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix3529 = some suffix3532 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([9, 3001917299753902086, 3029087571694896234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3532
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix3532 = some suffix3535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([2921387422752216394, 2651572711547789318, 2867789074166550886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3535
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix3535 = some suffix3536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([2615894628145067026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3536
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix3536 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([2210833891637360362] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix3537 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix3537 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix3537 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix49 = some suffix3537 := by
  have h12 : allH [] run_root_1 suffix3537 = some suffix3537 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix3537 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 3764257227276055762, 3682581860987533298, 0, 2210726462782224826, 1841968482019267818, 0, 2885968573026979846, 0, 3701049396666716166, 4060647070183003226, 3011362247675113478, 3961085231976280070, 3218658982334767110, 3979757925646626822, 3317246211193233414, 0, 3645621781914621970, 3987148381473002874, 4609734072350634894, 4320783615651262470, 2381379464361478306, 2220270782510445206, 2336257933872799750, 0, 0, 0, 2993340116508623914, 2984837704760595562, 2966519677833213370, 3003275131778887694, 2859088174799754490, 2625596581444030670, 2688161649083733914, 2211264376645719410, 2282959978114726298, 2031075058733017466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix3576 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 2931356926607797122, 3021752627132976278, 2670630795213245058, 0, 2777856368357224454, 0, 0, 2985188844105550514, 2894914927965980978, 3129434397928131498, 2985469352715381330, 0, 2931242062003972082, 3183707644187226830, 3493812551583766386, 3809742596943057726, 3174199153529631754, 2958861923471937654, 2841267016256385030, 2832724588095821386, 2841045692313016210, 2444640964974602474, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_4.v).add T3_4.v).add v.v) T1_10 T2_4 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix3602 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix3603 = some suffix3711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([0, 4007558540095920482, 3682713049121204618, 4609566554983085138, 0, 0, 4610600798253413978, 4610610096774189838, 3556750981689688070, 4610773717982146582, 1, 0, 0, 4035150504463465742, 3719969491553041330, 4610543074513549018, 4610517107326325470, 4610331762047530738, 4610297007248147318, 3462920673470557082, 3538910121416690610, 3462639198469032786, 4249920312001247154, 4357997907422716934, 4132562838807095234, 4267609255317202106, 0, 3364185829308549578, 4123680343718715398, 3292056565948721746, 0, 1219, 0, 1219, 1219, 1219, 903, 1219, 1219, 1219, 1219, 1219, 1219, 903, 1219, 1219, 2233782539400458258, 2936344366455115854, 0, 4609373903973593582, 4014732177065943046, 4609109870842659358, 4122589723700756486, 4320220419452395526, 1, 4600163694910956230, 4014494090344013894, 4608862893462946550, 0, 1219, 1219, 1219, 903, 4076920288940065126, 1, 4058839902553104782, 1, 4608775301790720734, 1219, 1, 1219, 1219, 1219, 903, 4031875384904221150, 1219, 4004779011759432198, 1219, 1219, 1219, 1219, 4248135861660123710, 1219, 4122220090694861118, 3635822947012206598, 4112948931340296574, 3725622166279086086, 4455872696644460798, 0, 1, 3280399190267781126, 0, 1219, 903, 1, 1219, 1219, 903, 1219, 1219, 1219, 1219, 1219, 1, 1, 1, 0, 2614904572177391622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3711
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix3711 = some suffix3917 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([0, 4610987249751808218, 4609321478575751798, 3547094886704425202, 4599714544034505734, 0, 0, 4610481844655052450, 4610526336037151662, 4610534942766064770, 4151384203577638918, 4610776782581908490, 4421661538384773422, 0, 4609154241688560054, 4185745971761414150, 4338771447357857798, 4200229647367049222, 4167872292592394246, 3708698945227710470, 0, 3908750647743237254, 3846070005990181874, 3854945152046574570, 4610129254239282978, 4610094507937539078, 4555962775793780610, 4609997570257560762, 13, 3462392907864722194, 3462216985962564330, 4033254948502841306, 0, 903, 903, 903, 903, 903, 903, 903, 903, 1219, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1219, 1219, 903, 3943042218349897754, 4096050256630957554, 4258346969356494170, 0, 3354914669920512490, 4429863253436391430, 1, 4610006976119054542, 3390792710072969802, 3093969031429670874, 3462612809524013658, 0, 903, 903, 903, 903, 903, 903, 1219, 903, 903, 903, 903, 903, 903, 903, 903, 1219, 903, 2607084019606310918, 4384104711304601990, 3546339673229029382, 4591411032204829014, 4483219087755035246, 3871266098467661402, 4610261091484373174, 0, 4608845841998291534, 4248452855580565510, 4608669774025360054, 4410371146955030534, 4355963240419524638, 3752687993314533382, 21, 3833545992580694022, 4608563697443136302, 0, 903, 903, 903, 903, 903, 903, 903, 903, 4608713677616800502, 4401381269738987966, 4608652053426103070, 903, 4266097586690720230, 1, 4248025987806839310, 903, 903, 903, 903, 903, 903, 903, 903, 903, 4608678321504781150, 1219, 4608616697322464126, 903, 4230059881909609062, 3986791001529115046, 4211988283025736334, 903, 4608334870125495182, 4256918378291577126, 4094683775460450758, 3788421795160612910, 4094463795825680918, 3815241014065987718, 4482665475731251518, 4536506206501577094, 4085953704675614782, 4085773316049338510, 0, 3582017391420547078, 3707977331812777990, 1, 1, 1, 0, 903, 903, 903, 903, 903, 903, 1219, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 903, 1219, 903, 903, 1219, 903, 903, 1, 3689544681368764422, 3207857939837345798, 3351775293347479558, 3441627314933850118, 1, 3987226176054870022, 1, 4113133309899702278, 1, 1, 1, 0, 4608450129390059574, 3941473959507574790, 4454900565157708134, 3869125785430859990, 0, 3879061203546849286, 1, 3887544537738715142, 3536018111912951814, 3806506467790954502, 4150612610836635654, 3483377557383503878, 3681368660509491206, 0, 3119307480890396678, 3790484227136753670, 1, 3298607299398787078, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3917
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix3917 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([0, 3960468717391925254, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3920 = some suffix3920 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3920
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix3602 = some suffix3920 := by
  have h12 : allH [] run_root_4 suffix3920 = some suffix3920 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix3920 = some suffix3946 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2884813243953729542, 3154281090369843206, 0, 0, 3460490656158556166, 1, 0, 0, 3609100973653680134, 3753004969488859142, 1, 3644627912900608006, 3244256378401513478, 3869372341652742150, 3451158001160609798, 3442476137033957382, 0, 0, 0, 3617791092745691142, 0, 0, 0, 2516037696295563270, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3946
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3946 = some suffix3961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 3779754317405020166, 3816301912046206982, 0, 0, 0, 0, 0, 0, 0, 1940021416052650526, 3135366156924203014, 3233591742263030166] ++ tail) = some tail from by
      intro tail
      rfl) suffix3961
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3961 = some suffix4001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 2630109425791596298, 0, 0, 0, 3971055964427616262, 21, 3835345452935487494, 4295517078412369926, 0, 1, 3989158598208512006, 4213472087956234246, 4124204618998161998, 3943159499805900806, 4077705083732066310, 4421556792789032966, 3817542579674227422, 3556174700384722950, 3555946336688553990, 0, 0, 0, 3592823869203293218, 3619959558478726330, 3317932759529768450, 3989421399171031046, 3998446645165551622, 2994890140560954386, 3057615882641352002, 1310543323210266042, 1044831692133602882, 8107303205824570, 3193057186007222038, 0, 0, 1209959215766868870, 2729188925883545810, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4001
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4001 = some suffix4142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 17, 0, 3599217559204797434, 3763382019388652114, 0, 3377707257243524058, 0, 0, 4088166967211327494, 0, 3538574378829029382, 3682047573308112902, 3546588148561780742, 4007036649348390918, 0, 3547362675630030854, 1965957572736496430, 2786723808426649226, 9, 3299576598602342406, 1812861574271967806, 2786917537221371282, 1696602718621927122, 3145670514088476678, 2343599531833389062, 3290955443659005958, 1975632879689805886, 1, 2244652204376993798, 3101654769218535430, 1777342486708596742, 3200101188580065286, 3646669626673995782, 0, 3137438061896269830, 1695864741465727278, 2832314465366541294, 1363543423749785002, 1, 1, 2966494012856811526, 1678227947916677126, 1, 1633209372491444230, 3344470471233462278, 0, 1, 1, 2308001103757856774, 1, 0, 1, 0, 2578666697731842854, 1498207734715134182, 2137207537218306054, 0, 0, 3629002354422538910, 3746253956580795286, 0, 9, 2534706663779362914, 9, 2958255946006717634, 2075128764923070010, 9, 2931471963013186446, 1787012944139220338, 2697108577061381890, 9, 3363350870453937674, 3065893693369616098, 4016997948912206022, 0, 2480821883824547874, 1642844893605275858, 2931841536409371062, 1426971509367526458, 2616228527491942058, 1733145275333887938, 2814748006755573918, 900499305896923662, 1418095697456916330, 2750817675673978562, 3610890461493600262, 0, 3282031069052858374, 3101742051879714822, 2047759842931240966, 3256099825001845030, 1985601846675780454, 3963164442278162758, 3264632215387034462, 3245945106614272006, 0, 2957556564080975878, 1894575866180464646, 3093970298931843166, 1571605078521770438, 1, 1795479030996414470, 2895680043142258694, 1184445104648056958, 1, 1, 2164843950693101574, 1, 3593869200515641366, 2643610335826219326, 0, 1393946805749650958, 1435741308599727498, 2012122110086662082, 2453440239113056262, 1336521092876652550, 1080774034225885974, 2768936733947311754, 2841267016256385030, 3084600711585822146, 0, 2499494529073714418, 0, 2192606510834063698, 2022111909883961954, 423334368140826274, 90068918856103714, 1822594461078498114, 8045842081634026, 0, 13, 1955069110869020670, 0, 3044438716707651270, 3350682923796598382, 0, 3127345329424055266, 5470394420140994, 2522023257082764218, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4142
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4142 = some suffix4204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 3252115593410649518, 2784625144704802214, 3616396517285535606, 17, 3279593874678357990, 3617109472998071566, 0, 3208156379940396062, 3351894134544669530, 2902412939438857294, 3226285745681472290, 3725831910853713286, 3434135461441501882, 3662321073656962078, 3681236260170504954, 3406700799500230078, 3272208184827902786, 3527824181204884450, 3582526340923923250, 0, 3062454714544680062, 3823809352465128582, 0, 3545636810589739810, 3483175307446327954, 0, 5, 0, 2606312132830035974, 0, 0, 2022115241053823006, 2201092822062186502, 1490688789406634022, 0, 8241025478071458, 494400611123130374, 8398200368911326, 2804337065581275322, 0, 0, 1823338338715646418, 0, 8291504959084522, 1228348008332426146, 1840520898523888298, 0, 2119445008685435658, 0, 2127036983192190974, 1813015516271766854, 2369058229576658942, 2703435535238844414, 2082774672752226302, 0, 2587458731713887510, 2803613920937815010, 2497650621098085558, 6608926218947726, 2206771630199357118, 2711173796788662110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4204
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4204 = some suffix4223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 1, 3491646219598437526, 0, 3190967710158691862, 3492208620060285858, 3582763680724425522, 3278627718684532126, 0, 0, 5, 5, 0, 0, 0, 7365201398631926, 7347712191053398, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4223
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4223 = some suffix4230 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([5, 5, 2651738220059957570, 1949528874115143962, 2769050720870079106, 1499695153022777442, 1165124222033337990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4230
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_4.v) T1_10 T2_4 L3 L4 L5 suffix0 = some suffix4230 := by
  have h12 : allH [] run_root suffix4230 = some suffix4230 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_04
