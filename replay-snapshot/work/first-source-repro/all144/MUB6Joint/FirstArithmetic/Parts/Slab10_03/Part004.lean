import MUB6Joint.FirstArithmetic.Parts.Slab10_03.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_5_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_5.l T5_5.r suffix4293 = some suffix4293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4293
  | decide +kernel

theorem ok_root_1_5_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_5.r T5_5.l suffix4293 = some suffix4464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_5.r T5_5.l ([0, 6159278166256798, 0, 21, 1067727579571552030, 4861021281795894, 2504658429763647850, 21, 5, 1031329987224820814, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 17, 21, 21, 17, 21, 21, 0, 21, 1559096993479914914, 21, 690260092376838206, 21, 1586065874421282554, 21, 21, 21, 5, 21, 1720849005874770294, 21, 21, 2575, 2575, 2587, 2575, 21, 2045318738097469442, 21, 1415000912648205434, 301747518071159570, 2468155271541683738, 5144129087674514, 2197940415120798222, 21, 2405131359191299874, 21, 2152957031743485010, 21, 5172005435340898, 17, 1792440484098463066, 1612296661767894706, 5921465684340638, 1972802819119382198, 0, 21, 6554982348287358, 21, 6845657152998462, 21, 21, 21, 21, 17, 5824718018448790, 17, 6194634927778846, 17, 17, 21, 6959465238277606, 6774781439168174, 7126857285061942, 7047924220906822, 6528593687547638, 21, 6819277140880790, 17, 6009281218645726, 6722134128414022, 6352895781776686, 17, 17, 6080259638341022, 0, 2587, 2575, 2587, 2575, 5425095693860582, 2657773179388295514, 6177883444186098, 2225763374094521866, 544941751551016118, 2603, 2587, 2587, 824165159810096302, 2855394555769911290, 4519751845460818, 2615, 2587, 2587, 2587, 2587, 636364372090630142, 3090817826675677706, 2587, 2587, 2603, 2603, 2587, 2587, 1103388198705979046, 3463345303111858442, 644022908325424862, 2603, 5878790528412926, 1315323766275349138, 17, 2819259742565997074, 653029130600385542, 0, 17, 3026425497299728010, 1306050810265049122, 3008411846240277470, 17, 5, 17, 2918339819014436130, 17, 17, 17, 5, 17, 3413734970353219394, 2607, 2603, 17, 17, 17, 3323663793631393218, 17, 17, 17, 17, 17, 17, 17, 17, 2422944353722988578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4464
  | decide +kernel

theorem ok_root_1_5_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_5.r T5_5.r suffix4464 = some suffix4539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_5.r T5_5.r ([0, 2982520295631353274, 0, 3414883735856738782, 3082198537244889094, 3762488139238764550, 3135907781295370246, 3243690111203414022, 4022803765680665214, 4536702280358515102, 3654085535266607110, 4221811457692692486, 3761515865212711986, 3698796255883587814, 4194631572868387078, 3842122859052790502, 3743387483794771974, 4176238664058540038, 3743114881813967102, 3627151966875406342, 2450960930595402606, 3323664845999370326, 3725666803942701042, 0, 4167257448483583090, 4410803654902330238, 4149595851472318774, 4465067366936428838, 3833938333859747274, 9, 3789166920456098694, 4149709719645184742, 4400507639604179814, 4608337395987321502, 4400772445879611398, 4608549112180469830, 4148297350068040898, 4373487033591525718, 4608382033313952046, 4104602706087142922, 9, 4113865743658443718, 4357139103690130182, 3843279647209907930, 3825459329682326826, 9, 4608042563494581434, 4608574813021418462, 4608272116686787046, 4608742488628302310, 4373785134210127298, 4482394944341103786, 4418971381324501854, 4554567385804362446, 3924345363920646854, 3135652702515844642, 4084771546050795218, 0, 5, 4409066848725749766, 4607999193636237318, 4174914783516029414, 5, 4607329908807357482, 4608068917866795894, 4607506595272348030, 4608210188014776710, 4463153268087846170, 4607286752707490430, 4608069484609491526, 4354988108265755142, 4607726300209631550, 17, 4607692072889724998, 3589377094288151770] ++ tail) = some tail from by
      intro tail
      rfl) suffix4539
  | decide +kernel

theorem ok_root_1_5_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_5.l T5_5.l suffix4539 = some suffix4539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_5.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4539
  | decide +kernel

theorem ok_root_1_5_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_5.l T5_5.r suffix4539 = some suffix4539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_5.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4539
  | decide +kernel

theorem ok_root_1_5_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_5.r T5_5.l suffix4539 = some suffix4540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_5.r T5_5.l ([959275196088720066] ++ tail) = some tail from by
      intro tail
      rfl) suffix4540
  | decide +kernel

theorem ok_root_1_5_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_5.r T5_5.r suffix4540 = some suffix4541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_5.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_5.r T5_5.r ([2882998485369984578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4541
  | decide +kernel

theorem ok_root_1_5_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_1.v).add T4_5.v).add T5_5.v) T1_10 T2_3 T3_1 T4_5 T5_5 suffix4022 = some suffix4541 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_3 T3_1 T4_5 T5_5 suffix4023 = some suffix4541
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4100)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4092)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4091)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4027)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4026)
            · exact ok_root_1_5_5_b0
            · exact ok_root_1_5_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4082)
            · exact ok_root_1_5_5_b2
            · exact ok_root_1_5_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4091)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4091)
            · exact ok_root_1_5_5_b4
            · exact ok_root_1_5_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4092)
            · exact ok_root_1_5_5_b6
            · exact ok_root_1_5_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4100)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4092)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4092)
            · exact ok_root_1_5_5_b8
            · exact ok_root_1_5_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4098)
            · exact ok_root_1_5_5_b10
            · exact ok_root_1_5_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4100)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4100)
            · exact ok_root_1_5_5_b12
            · exact ok_root_1_5_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4100)
            · exact ok_root_1_5_5_b14
            · exact ok_root_1_5_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4292)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4291)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4103)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4102)
            · exact ok_root_1_5_5_b16
            · exact ok_root_1_5_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4244)
            · exact ok_root_1_5_5_b18
            · exact ok_root_1_5_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4291)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4291)
            · exact ok_root_1_5_5_b20
            · exact ok_root_1_5_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4292)
            · exact ok_root_1_5_5_b22
            · exact ok_root_1_5_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4539)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4293)
            · exact ok_root_1_5_5_b24
            · exact ok_root_1_5_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4464)
            · exact ok_root_1_5_5_b26
            · exact ok_root_1_5_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4539)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4539)
            · exact ok_root_1_5_5_b28
            · exact ok_root_1_5_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4540)
            · exact ok_root_1_5_5_b30
            · exact ok_root_1_5_5_b31

theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix4541 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_6 ([0, 9, 3482949049470210542] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5_11 : run_root_1_5 T5_11 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix4008 = some suffix4544 := by
  have h12 : allH [] run_root_1_5 suffix4544 = some suffix4544 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_1.v).add T4_6.v).add v.v) T1_10 T2_3 T3_1 T4_6 v

theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix4544 = some suffix4544 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4544
  | decide +kernel

theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix4544 = some suffix4545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_3 ([274727634440637982] ++ tail) = some tail from by
      intro tail
      rfl) suffix4545
  | decide +kernel

theorem ok_root_1_6_4 : run_root_1_6 T5_4 suffix4545 = some suffix4553 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_4 ([0, 21, 21, 456644769469472114, 491142493980703506, 122599943877986658, 5602044956273586, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4553
  | decide +kernel

theorem ok_root_1_6_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.l T4_6.l T5_5.l suffix4554 = some suffix4561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.l T4_6.l T5_5.l ([0, 21, 8038759150986978, 21, 7445220835190034, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4561
  | decide +kernel

theorem ok_root_1_6_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.l T4_6.l T5_5.r suffix4561 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.l T4_6.l T5_5.r ([0, 1300748640371351966, 1597137264611065862, 1308687114509193678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_1_6_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.l T4_6.r T5_5.l suffix4565 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.l T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_1_6_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.l T4_6.r T5_5.r suffix4565 = some suffix4565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4565
  | decide +kernel

theorem ok_root_1_6_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.r T4_6.l T5_5.l suffix4565 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.r T4_6.l T5_5.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_1_6_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.r T4_6.l T5_5.r suffix4566 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.r T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_1_6_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.r T4_6.r T5_5.l suffix4566 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.l T3_1.r T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_1_6_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.r T4_6.r T5_5.r suffix4566 = some suffix4566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.l T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4566
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.l T4_6.l T5_5.l suffix4566 = some suffix4571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.l T4_6.l T5_5.l ([0, 21, 6548569573151254, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4571
  | decide +kernel

theorem ok_root_1_6_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.l T4_6.l T5_5.r suffix4571 = some suffix4572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.l T4_6.l T5_5.r ([1304164502374989830] ++ tail) = some tail from by
      intro tail
      rfl) suffix4572
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.l T4_6.r T5_5.l suffix4572 = some suffix4573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.l T4_6.r T5_5.l ([1078062353467556302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4573
  | decide +kernel

theorem ok_root_1_6_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.l T4_6.r T5_5.r suffix4573 = some suffix4573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.l T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4573
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.r T4_6.l T5_5.l suffix4573 = some suffix4574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.r T4_6.l T5_5.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4574
  | decide +kernel

theorem ok_root_1_6_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.r T4_6.l T5_5.r suffix4574 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.r T4_6.l T5_5.r ([1865989976793493726] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_1_6_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.r T4_6.r T5_5.l suffix4575 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.l T2_3.r T3_1.r T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_1_6_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.r T4_6.r T5_5.r suffix4575 = some suffix4575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.l T2_3.r T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4575
  | decide +kernel

theorem ok_root_1_6_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.l T4_6.l T5_5.l suffix4575 = some suffix4648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.l T4_6.l T5_5.l ([0, 13, 13, 21, 0, 13, 13, 13, 13, 13, 13, 21, 746282520108024390, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1192209251474981790, 13, 13, 13, 13, 13, 13, 13, 13, 13, 7111483748583346, 13, 891096995988339114, 7374263914154818, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1006743629141698818, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4648
  | decide +kernel

theorem ok_root_1_6_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.l T4_6.l T5_5.r suffix4648 = some suffix4660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.l T4_6.l T5_5.r ([0, 1940136641584718822, 2128439003604091334, 3173194805793251334, 13, 1984042340107248582, 2606321622782158394, 2803855801844810742, 3461310686404403862, 13, 2677455755902584250, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4660
  | decide +kernel

theorem ok_root_1_6_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.l T4_6.r T5_5.l suffix4660 = some suffix4661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.l T4_6.r T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4661
  | decide +kernel

theorem ok_root_1_6_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.l T4_6.r T5_5.r suffix4661 = some suffix4662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.l T4_6.r T5_5.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4662
  | decide +kernel

theorem ok_root_1_6_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.r T4_6.l T5_5.l suffix4662 = some suffix4663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.r T4_6.l T5_5.l ([7005552557599354] ++ tail) = some tail from by
      intro tail
      rfl) suffix4663
  | decide +kernel

theorem ok_root_1_6_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.r T4_6.l T5_5.r suffix4663 = some suffix4664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.r T4_6.l T5_5.r ([2416229204940703298] ++ tail) = some tail from by
      intro tail
      rfl) suffix4664
  | decide +kernel

theorem ok_root_1_6_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.r T4_6.r T5_5.l suffix4664 = some suffix4664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.l T3_1.r T4_6.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4664
  | decide +kernel

theorem ok_root_1_6_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.r T4_6.r T5_5.r suffix4664 = some suffix4664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.l T3_1.r T4_6.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4664
  | decide +kernel

theorem ok_root_1_6_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_6.l T5_5.l suffix4664 = some suffix4851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_6.l T5_5.l ([0, 6635358185965882, 0, 21, 1015574908428288006, 13, 13, 21, 21, 13, 13, 21, 1676715107334393862, 21, 1, 21, 21, 21, 13, 6917129657747378, 1497460068078444910, 13, 13, 21, 1416061022798381798, 13, 13, 5870532585645570, 2036774645074595846, 13, 2046573527043547142, 21, 1910141966364651638, 13, 13, 13, 13, 21, 519334523841877410, 13, 13, 5241749231011794, 1675646923147784678, 1910652140329230550, 21, 1459342199219467214, 21, 1712282650224222790, 0, 21, 7109883549125426, 13, 13, 21, 13, 13, 13, 21, 6520511259273930, 13, 13, 21, 21, 13, 13, 7285427477408918, 7303414678686734, 13, 13, 13, 13, 13, 13, 6907126951169158, 6670044764851130, 13, 13, 21, 6414957874564158, 13, 13, 0, 2587, 2587, 13, 13, 13, 1006339009177851638, 13, 13, 2587, 2587, 13, 13, 5391359706654794, 2513659500200047062, 13, 13, 2587, 2587, 13, 13, 2587, 1452265740561336642, 13, 13, 2587, 2587, 13, 13, 2615, 2587, 13, 13, 13, 13, 6116779128621898, 0, 13, 13, 13, 13, 13, 21, 2558370040499663686, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 166729940991056674, 3198065904859862130, 13, 13, 13, 13, 13, 13, 13, 13, 355792710791367042, 0, 950267449439278354, 3044538375382470662, 986956821034451406, 2820387631369224198, 1112396812124485282, 2954369453635834358, 869370649237259022, 2873982440633888774, 17, 3206570616659857798, 17, 3162080368978341894, 17, 17, 17, 3260711088701222918, 2607, 2607, 1441943528298078974, 3234648642780913670, 1486195623772362634, 3431751082369831590, 1414411756774196282, 3378271464010465334, 17, 3499304592161960478, 2332872826570990182, 3508708143925248006, 17, 17, 17, 3616398787837472886, 932913625102607954, 2549864219959091790, 635015766771116562, 2368901982945519002, 869511386217310082, 2450547533293339550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4851
  | decide +kernel

theorem ok_root_1_6_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_6.l T5_5.r suffix4851 = some suffix4934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_6.l T5_5.r ([0, 2523779387899215878, 3199573945932980230, 2488084688206774278, 2343415517243707910, 3280410478231408646, 13, 2946312593061564422, 2837865896787538062, 2766419528428503046, 0, 3645703279530647558, 4141107622091218950, 13, 13, 3762524387931889814, 4203999755533836470, 13, 13, 3716995201742258182, 4095552399126388742, 3352669919671353350, 1, 3914801973030047750, 4302507038508961798, 13, 13, 4159280873874759878, 4438441979904647374, 13, 13, 3834748669633364742, 4159051479671898766, 13, 13, 4275468140817367046, 4536914095679209478, 13, 4059840501973901318, 4518293307498033238, 4608795827608977590, 13, 13, 3852394036248502278, 13, 3442821420137472006, 3018770742841795534, 3645078833623654958, 13, 13, 0, 3806473174954201094, 4086096419104018438, 3473756687384125446, 3995237494042456070, 4284021817564532742, 3599602510227005446, 1, 3914066804715458566, 1, 4102822276263333894, 3725258891205996550, 4274777295902846982, 4464354901479141382, 3806970411815100422, 4041386092994895878, 4562559276961796102, 4608263458317922406, 4004838678608084998, 4230343874644385798, 4310251716126068742, 4436897755741523974, 3896562811403116550, 4427046290496073870, 4607788315095552062, 4076399044634767366, 4229952277029367814, 3878733602584748038, 3360793558505766918, 3499578382179578446, 4013507708651319406, 3306530529010770230, 3662697417577160710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4934
  | decide +kernel

theorem ok_root_1_6_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_6.r T5_5.l suffix4934 = some suffix4935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.l T4_6.r T5_5.l ([2054877279332221886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4935
  | decide +kernel

theorem ok_root_1_6_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_6.r T5_5.r suffix4935 = some suffix4936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.l T4_6.r T5_5.r ([3000861898794418310] ++ tail) = some tail from by
      intro tail
      rfl) suffix4936
  | decide +kernel

theorem ok_root_1_6_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_6.l T5_5.l suffix4936 = some suffix4944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_6.l T5_5.l ([0, 21, 1595233038804903978, 13, 17, 2350887506749306546, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4944
  | decide +kernel

theorem ok_root_1_6_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_6.l T5_5.r suffix4944 = some suffix4945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_6.l T5_5.r ([1285214619480093866] ++ tail) = some tail from by
      intro tail
      rfl) suffix4945
  | decide +kernel

theorem ok_root_1_6_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_6.r T5_5.l suffix4945 = some suffix4946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_10.r T2_3.r T3_1.r T4_6.r T5_5.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4946
  | decide +kernel

theorem ok_root_1_6_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_6.r T5_5.r suffix4946 = some suffix4947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_3.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_10.r T2_3.r T3_1.r T4_6.r T5_5.r ([3054685191645241718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4947
  | decide +kernel

theorem ok_root_1_6_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_3.v).add T3_1.v).add T4_6.v).add T5_5.v) T1_10 T2_3 T3_1 T4_6 T5_5 suffix4553 = some suffix4947 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_3 T3_1 T4_6 T5_5 suffix4554 = some suffix4947
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4575)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4566)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4565)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4565)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4561)
            · exact ok_root_1_6_5_b0
            · exact ok_root_1_6_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4565)
            · exact ok_root_1_6_5_b2
            · exact ok_root_1_6_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4566)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4566)
            · exact ok_root_1_6_5_b4
            · exact ok_root_1_6_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4566)
            · exact ok_root_1_6_5_b6
            · exact ok_root_1_6_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4573)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4572)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4571)
            · exact ok_root_1_6_5_b8
            · exact ok_root_1_6_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4573)
            · exact ok_root_1_6_5_b10
            · exact ok_root_1_6_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4575)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4574)
            · exact ok_root_1_6_5_b12
            · exact ok_root_1_6_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4575)
            · exact ok_root_1_6_5_b14
            · exact ok_root_1_6_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4664)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4662)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4660)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4648)
            · exact ok_root_1_6_5_b16
            · exact ok_root_1_6_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4661)
            · exact ok_root_1_6_5_b18
            · exact ok_root_1_6_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4664)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4663)
            · exact ok_root_1_6_5_b20
            · exact ok_root_1_6_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4664)
            · exact ok_root_1_6_5_b22
            · exact ok_root_1_6_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4936)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4934)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4851)
            · exact ok_root_1_6_5_b24
            · exact ok_root_1_6_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4935)
            · exact ok_root_1_6_5_b26
            · exact ok_root_1_6_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4945)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4944)
            · exact ok_root_1_6_5_b28
            · exact ok_root_1_6_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4946)
            · exact ok_root_1_6_5_b30
            · exact ok_root_1_6_5_b31

theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix4947 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_6 ([0, 3254013351128900070, 3316272201433260054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix4950 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix4950 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix4950 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix4950 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix4950 = some suffix4950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4950
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix4544 = some suffix4950 := by
  have h12 : allH [] run_root_1_6 suffix4950 = some suffix4950 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

theorem ok_root_1_7 : run_root_1 T4_7 suffix4950 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([1649931546020910258, 0, 2992812597807546374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix4953 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix4953 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix4953 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix4953 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix4008 = some suffix4953 := by
  have h12 : allH [] run_root_1 suffix4953 = some suffix4953 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix4953 = some suffix4962 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([97226647861353274, 0, 0, 0, 3073684003835933678, 0, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4962
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix4962 = some suffix5003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([6722708258458646, 0, 4319580971603751230, 0, 17, 17, 0, 17, 4607331847499858422, 17, 4400025406952808606, 4607252502836224038, 17, 4256041902935023622, 17, 0, 0, 4355489426603483142, 3958671879201555134, 4167513125431607302, 0, 21, 4535177599417761926, 21, 21, 3869136263569948678, 3796542344156078630, 3671985294063960070, 4022532063803523078, 3842616373794570246, 4156831112421032246, 0, 4590606178983580286, 4392201504876191830, 4167179398427312134, 0, 4455920402242138382, 3978380331988942854, 3986877537817895302, 3943679486632924514, 3835681494115202046] ++ tail) = some tail from by
      intro tail
      rfl) suffix5003
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix5003 = some suffix5021 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([6344382431963946, 2585071867679820434, 3035431225011177978, 3044440034127570962, 0, 0, 4183931583568560134, 0, 3751506330719445422, 3734433405826531334, 4048744575679307878, 0, 3914907501763403782, 0, 1, 3878681127323582470, 3592355172935213270, 3290420484311884190] ++ tail) = some tail from by
      intro tail
      rfl) suffix5021
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix5021 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([6195313084369218, 2542989411006865414, 2605820238899167238] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix5024 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([193997831317260306] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix5025 = some suffix5027 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1297872321407252066, 1694976337779717578] ++ tail) = some tail from by
      intro tail
      rfl) suffix5027
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix5027 = some suffix5032 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1450580751308798362, 1031456255514614442, 2017823576081725522, 2712895028979570082, 2839339244533600526] ++ tail) = some tail from by
      intro tail
      rfl) suffix5032
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix5032 = some suffix5052 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1603289455577303746, 0, 730733636814716578, 0, 17, 17, 17, 17, 1522224807952927594, 2035634847477967562, 0, 0, 17, 3152527421748902898, 2179750198712027834, 0, 2576066794046548450, 4274750235579782786, 3545026774645610898, 2783232080104000558] ++ tail) = some tail from by
      intro tail
      rfl) suffix5052
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix5052 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 17, 2936354312908090290, 1612296568396245874, 2188757006936509162, 17, 0, 1379505635335433646, 0, 17, 3697462048738986682, 17, 4084770972414479042, 17, 17, 17, 2900325799566089294, 3197563099943885786, 3760512933256535042, 3395721122561633202, 4030728275076348922, 1648325485615418290, 2305850683122158322, 2567059478689278690, 2504008783099488994, 0, 17, 17, 17, 17, 17, 3143519578538916730, 17, 3197562095295278182, 17, 2368900726183537266, 17, 17, 0, 17, 3760512323279956610, 17, 4048742149600651946, 21, 17, 17, 17, 3395721311615478674, 3886613593881844602, 3571361378995702666, 0, 21, 21, 21, 21, 21, 17, 21, 17, 21, 17, 17, 17, 21, 21, 21, 3922642278854622066, 21, 4463074105675275042, 21, 4012713721369898038, 21, 4589174104683076670, 21, 21, 2675145637675706994, 0, 17, 17, 3625405399941322946, 17, 2972383647355799442, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3544340065227491794, 3859592176238733410, 17, 17, 3589375502946183866, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4607326357715329786, 4607770151967482954, 0, 4607777227647617522, 4607909602775194330, 0, 3679446929517468782, 2684152013089303298, 0, 4607618932400155074, 21, 4608661080540862370, 3769519359318026570, 4427555361968364130, 4607716217535945378, 21, 4608670267311806658, 3688455476821686530, 0, 17, 21, 4048743198112667882, 21, 4075764048326658610, 21, 4607426118881401082, 21, 3233591949043967954, 3634412444406285842, 3242598555375544602, 17, 3688454858732775394, 4066757458966193650, 4608122061571661966, 4607892234141767618, 4608711270426501490, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_3.v).add T3_11.v).add v.v) T1_10 T2_3 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix5199 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix5199 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix5199 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix5199 = some suffix5222 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([0, 13, 4607469209412537350, 1653160373209690110, 0, 4607231465944369962, 4499101274702072562, 4607232045420596202, 4607249860576103290, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3661433062264113714, 4607716455448680042] ++ tail) = some tail from by
      intro tail
      rfl) suffix5222
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix5222 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([0, 4410554562614274506, 4186113453185116346, 3137399262310918466, 4608625251500419666, 4609214564088609042, 13, 3691034153187985706, 0, 4012711957551615534, 4346479424188325182, 13, 17, 4608528752410052858, 4032859124140910866, 0, 4608295149114116618, 4608093027919743402, 4321019131959052394, 4546067172003678034, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3546822208164628666, 4327964828415977906, 4607952788815284234, 3942584821596768474, 4104512098118199386, 4608260540015594106, 21, 4609047507107805450, 21, 3942699170495621594, 4275560922566535762, 0, 13, 21, 13, 21, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 13, 21, 13, 13, 13, 21, 13, 21, 13, 13, 13, 13, 0, 21, 21, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 0, 17, 17, 4499101266753603994, 4607249638118877178, 17, 13, 13, 4354986215751642002, 4589173872621636034, 4607653773346785890, 21, 13, 4607600798193699530, 13, 4608110825811470762, 17, 17, 3823561996999821666, 4156828738352277386, 17, 17, 13, 4481086927849990418, 0, 21, 21, 21, 21, 21, 21, 21, 17, 21, 0, 4607768693623703130, 13, 4608049287989848034, 4608405813375788562, 4608252045245069506, 21, 4428463408267307530, 4608511116972853338, 4608880252931692722, 4608854431081285330, 4607364554552935842, 4607389203806562762, 4607592329306490762, 4608032387498771898, 0, 21, 21, 21, 21, 21, 4545165571987073634, 4607688656371657314, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4410967978835462242, 13, 13, 13, 13, 13, 13, 13, 4608277737333942170, 13, 13, 13, 0, 21, 21, 13, 21, 21, 21, 21, 4608084566289680274, 21, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_03
