import MUB6Joint.FirstArithmetic.Parts.Slab06_09.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_3_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_3.r T5_8.l suffix4588 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_6.r T2_9.r T3_9.r T4_3.r T5_8.l ([0, 962601450157297662, 1246481737825914878, 9, 1489425136936660990] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_9_3_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_3.r T5_8.r suffix4593 = some suffix4608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_6.r T2_9.r T3_9.r T4_3.r T5_8.r ([0, 575019414490058750, 21, 872414989160026110, 1, 629335228722106366, 21, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4608
  | decide +kernel

theorem ok_root_9_3_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_9.v).add T4_3.v).add T5_8.v) T1_6 T2_9 T3_9 T4_3 T5_8 suffix2738 = some suffix4608 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_9 T3_9 T4_3 T5_8 suffix2739 = some suffix4608
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4072)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3404)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3395)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3270)
            · exact ok_root_9_3_8_b0
            · exact ok_root_9_3_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3391)
            · exact ok_root_9_3_8_b2
            · exact ok_root_9_3_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3400)
            · exact ok_root_9_3_8_b4
            · exact ok_root_9_3_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3404)
            · exact ok_root_9_3_8_b6
            · exact ok_root_9_3_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4046)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4018)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3747)
            · exact ok_root_9_3_8_b8
            · exact ok_root_9_3_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4029)
            · exact ok_root_9_3_8_b10
            · exact ok_root_9_3_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4069)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4057)
            · exact ok_root_9_3_8_b12
            · exact ok_root_9_3_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4071)
            · exact ok_root_9_3_8_b14
            · exact ok_root_9_3_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4136)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4129)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4095)
            · exact ok_root_9_3_8_b16
            · exact ok_root_9_3_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4122)
            · exact ok_root_9_3_8_b18
            · exact ok_root_9_3_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4134)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4130)
            · exact ok_root_9_3_8_b20
            · exact ok_root_9_3_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4135)
            · exact ok_root_9_3_8_b22
            · exact ok_root_9_3_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4508)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4480)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4272)
            · exact ok_root_9_3_8_b24
            · exact ok_root_9_3_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4489)
            · exact ok_root_9_3_8_b26
            · exact ok_root_9_3_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4588)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4527)
            · exact ok_root_9_3_8_b28
            · exact ok_root_9_3_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4593)
            · exact ok_root_9_3_8_b30
            · exact ok_root_9_3_8_b31

theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix4608 = some suffix4616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_9 ([0, 880728204175441918, 736788766169849854, 601936249947668478, 1173039572109946878, 1164340107161235454, 736823984097095678, 790875949898428414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4616
  | decide +kernel

theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix4616 = some suffix4616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4616
  | decide +kernel

theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix4616 = some suffix4616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4616
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2715 = some suffix4616 := by
  have h12 : allH [] run_root_9_3 suffix4616 = some suffix4616 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

theorem ok_root_9_4 : run_root_9 T4_4 suffix4616 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 7856278868703562, 7886624064793982, 233066413932150222, 7354970293763286, 557144547656863742, 376992869243924478, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4625 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix2318 = some suffix4625 := by
  have h12 : allH [] run_root_9 suffix4625 = some suffix4625 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix4625 = some suffix4810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 4609173888721524826, 21, 4608601571943741922, 4609769948000496194, 0, 0, 5, 0, 3502756748475766734, 0, 21, 4611235983428474282, 3407407508917065338, 5, 5, 0, 5, 5, 5, 4528222916373912114, 5, 0, 5, 5, 4096528331170650954, 3173844716710009202, 5, 5, 5, 5, 4222382649836051462, 5, 3191691817791789594, 5, 5, 5, 4347963681263327818, 5, 3887744354818726650, 4608838525188684746, 5, 0, 4321373323020737426, 5, 5, 4375223330362367230, 5, 1679, 5, 5, 5, 4483317822419639422, 3434656537983851146, 3653750764989324518, 4555085496966979142, 5, 1679, 5, 5, 4249324670194556574, 5, 5, 0, 4394929912687892178, 4610166218820630882, 0, 4205392162454321666, 3467769540212553714, 4610759482753546730, 3828056780903511962, 4394446229003451074, 21, 3512805107081902250, 3157019830576457482, 3988959895596342234, 3638536829630045002, 17, 3629897593764439690, 3683669771905227594, 4610164927289448938, 4440527257294870778, 4610085993395292978, 21, 0, 4610583127319722626, 21, 3882099379620386914, 3355177561861621474, 4610526153924402114, 4287088234336479666, 1679, 3120990578425382810, 4610706714365672598, 5, 4096993226627316862, 21, 3701622022238305318, 3476775326197565978, 4610472652372486962, 13, 3873091459046242634, 13, 4610358491487644822, 3881342021602175466, 1679, 3030847787817633842, 4610618345573121302, 4233380072435833982, 13, 4205026471758978374, 4025475316705954738, 3773749461034474822, 3436242483009047202, 3021779015928481922, 3328157264376102062, 0, 2480417832572032986, 5, 5, 0, 5, 5, 2332286489964058330, 459365953848063522, 5, 5, 5, 1679, 5, 153120853050496730, 5, 5, 522415944719677554, 5, 0, 2864287063019918202, 17, 2751695908843894602, 0, 2409422830699619866, 1679, 17, 17, 17, 2517509770333305282, 17, 17, 2301335971692799682, 17, 17, 1679, 2049134014050461330, 954760383449253362, 17, 5, 2418430183541119594, 2454458237573769386, 17, 17, 2094170018813298506, 1044832495987042106, 2265307976615754450, 17, 17, 5, 3202021865770007830, 2409423276213468262, 0, 9, 0, 9, 1507798331505319934, 1642620137965571966, 0, 0, 0, 0, 9, 1106603186520281086, 1061373650573004798, 0, 313916807635021822, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4810
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_9.v).add T3_11.v).add v.v) T1_6 T2_9 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix4810 = some suffix4810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4810
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix4810 = some suffix4815 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([0, 4429012456514042114, 4608254592991447882, 3546692467290286658, 4384492784031000710] ++ tail) = some tail from by
      intro tail
      rfl) suffix4815
  | decide +kernel

noncomputable def run_root_11_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_11.v).add T4_2.v).add v.v) T1_6 T2_9 T3_11 T4_2 v

theorem ok_root_11_2_0 : run_root_11_2 T5_0 suffix4815 = some suffix4815 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4815
  | decide +kernel

theorem ok_root_11_2_1 : run_root_11_2 T5_1 suffix4815 = some suffix4819 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_1 ([0, 3654349436177357026, 3243800702614510250, 1142009631405513570] ++ tail) = some tail from by
      intro tail
      rfl) suffix4819
  | decide +kernel

theorem ok_root_11_2_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.l T4_2.l T5_2.l suffix4820 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.l T4_2.l T5_2.l ([0, 4240274619816696258, 3190857095301831002, 3601450049273338034, 2777115232144804194] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_11_2_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.l T4_2.l T5_2.r suffix4825 = some suffix4829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.l T4_2.l T5_2.r ([0, 9, 3493903565419865930, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4829
  | decide +kernel

theorem ok_root_11_2_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.l T4_2.r T5_2.l suffix4829 = some suffix4830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.l T4_2.r T5_2.l ([1733336097859392854] ++ tail) = some tail from by
      intro tail
      rfl) suffix4830
  | decide +kernel

theorem ok_root_11_2_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.l T4_2.r T5_2.r suffix4830 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.l T4_2.r T5_2.r ([3147629081379668430] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_11_2_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.r T4_2.l T5_2.l suffix4831 = some suffix4832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.r T4_2.l T5_2.l ([2137436564154853770] ++ tail) = some tail from by
      intro tail
      rfl) suffix4832
  | decide +kernel

theorem ok_root_11_2_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.r T4_2.l T5_2.r suffix4832 = some suffix4832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4832
  | decide +kernel

theorem ok_root_11_2_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.r T4_2.r T5_2.l suffix4832 = some suffix4833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.l T3_11.r T4_2.r T5_2.l ([530360355766208762] ++ tail) = some tail from by
      intro tail
      rfl) suffix4833
  | decide +kernel

theorem ok_root_11_2_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.r T4_2.r T5_2.r suffix4833 = some suffix4834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.l T3_11.r T4_2.r T5_2.r ([1255421710881654634] ++ tail) = some tail from by
      intro tail
      rfl) suffix4834
  | decide +kernel

theorem ok_root_11_2_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.l T4_2.l T5_2.l suffix4834 = some suffix4835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.l T4_2.l T5_2.l ([3610570936236907250] ++ tail) = some tail from by
      intro tail
      rfl) suffix4835
  | decide +kernel

theorem ok_root_11_2_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.l T4_2.l T5_2.r suffix4835 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.l T4_2.l T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.l T4_2.r T5_2.l suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.l T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.l T4_2.r T5_2.r suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.l T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.r T4_2.l T5_2.l suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.r T4_2.l T5_2.r suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.r T4_2.r T5_2.l suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.l T2_9.r T3_11.r T4_2.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.r T4_2.r T5_2.r suffix4836 = some suffix4836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.l T2_9.r T3_11.r T4_2.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4836
  | decide +kernel

theorem ok_root_11_2_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.l T4_2.l T5_2.l suffix4836 = some suffix4954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.l T4_2.l T5_2.l ([0, 4004970645682133842, 4365961804032498530, 2956335637625576058, 0, 3510260627056630798, 3943274221094018054, 5, 3002734735198788234, 3519065885086063894, 3582783966535162886, 13, 2795446358721641354, 3691213194766179478, 5, 9, 13, 2939464308738088038, 3545981543757388966, 4105104658912181510, 2677270738804677450, 2984491518137473898, 3554698883806272982, 3681564052519861478, 2514939288378940510, 2750137700744060102, 5, 3781117975646805302, 5, 3182693675637415118, 3546236758481968726, 9, 2758502751519382838, 2939314740796955942, 9, 2415798566636837730, 0, 13, 9, 13, 2587928854832847794, 13, 9, 3473401208478359150, 9, 13, 2515572245171788982, 9, 13, 2443215541021838494, 9, 13, 2731920476699639038, 9, 3119946831744760918, 2489139332805364682, 4049157750658178278, 4608416912731872774, 2676637394790259714, 0, 3590665662084685142, 4293886252735962710, 2631953241943841786, 1679, 3599281915766513342, 3789280930360442366, 2433496306203761982, 1679, 5, 3871005129981664766, 5, 3182535212869361062, 3590982475163115270, 3555586133377949110, 2722227663988071894, 2921124351707553302, 3626346962002910782, 4473625351280582654, 2559605325472734406, 1679, 3634809352772132846, 3878939369096920926, 2315998095797689918, 1691, 3608996453294284406, 3960883445273845478, 5, 3173387087189647038, 3600410920339947134, 2667929373264322214, 2875894729718226758, 3388117472947956950, 2009850077917199638, 0, 3463936612562706206, 3482860341213392310, 2289205196074990918, 1691, 9, 13, 2343740610933108166, 9, 2604914566068510454, 2686682144516644302, 9, 3440943616972201982, 3536490064535310046, 2162721776638402062, 1691, 3360687084491230838, 2135533052947750374, 2190125719702810446, 3370560342425972270, 2523533113544531902, 2623411804458286798, 2515088004789481062, 2804800097412513302, 2173878386702904566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4954
  | decide +kernel

theorem ok_root_11_2_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.l T4_2.l T5_2.r suffix4954 = some suffix5069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.l T4_2.l T5_2.r ([0, 3844352341060495850, 9, 0, 3763744944604523090, 3656154708170426626, 3138822332543342826, 3012905230407804754, 9, 9, 2814070767142390154, 2832576784789276682, 9, 3192320264793561818, 9, 3871699145158068994, 3728194366425082234, 1679, 2967868860556019658, 3538160334367410986, 9, 1679, 2787575629290473618, 3655482597327350738, 9, 3210308060275661682, 3174691837815982594, 9, 2921770001257147266, 9, 3048731519450802114, 9, 0, 9, 9, 9, 2579386607263763098, 2633996214489983258, 9, 9, 9, 9, 9, 2940048265377311498, 9, 3853244452371925930, 3520799505327589994, 0, 3988642866880998362, 3800233925895539226, 1679, 2913825218451859554, 3610041774616792034, 3493642173711493730, 1679, 2733584767938783546, 3718444816432024678, 3619826697959705386, 3219288604963445806, 3174744253597010570, 3461537533691087950, 9, 2903698239164550182, 2904168005508229826, 4105595255847996646, 3872308545184090850, 1679, 2832759909897595154, 3663899942954306766, 3529617794740595474, 1691, 1837464388219094854, 3781406983997115662, 3664862354931141554, 3219279448093273366, 3156808577543277370, 3492948184304995558, 3425912446418758578, 2867607620386442486, 2868156474257967962, 2553536981756610978, 9, 9, 0, 3380112160714501098, 9, 1691, 2561920710438652346, 9, 2434734909053488018, 9, 9, 2714265768817093670, 9, 9, 3406913649994902710, 3317614828870798122, 1691, 1691, 9, 9, 1691, 2417313035643071162, 9, 9, 2669132852311502038, 2696677010157308778, 9, 9, 2111613386821175842, 9, 2625033270577122374, 2580295525423205186, 2183232258538621898, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5069
  | decide +kernel

theorem ok_root_11_2_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.l T4_2.r T5_2.l suffix5069 = some suffix5188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.l T4_2.r T5_2.l ([0, 1768124345730734530, 0, 5, 1652459982391613490, 13, 1247110065253701946, 5, 1976446561500011442, 5, 1418184737960237290, 5, 162128949135578722, 1380656748565822090, 918215351228103210, 13, 8654829434894170, 5, 5, 5, 1814220175017254006, 396316609502861922, 8944997349750674, 13, 0, 13, 13, 13, 13, 13, 890683579825896138, 13, 13, 13, 13, 13, 13, 1597845314356976934, 13, 13, 13, 8285092394526826, 2102625983713516418, 1373060736268139574, 9006749034904378, 1114970372828044138, 0, 1515685263773276786, 1679, 5, 8795155134674714, 1191241681626962738, 1679, 16505867004787010, 8337843853379578, 5, 2048257212836486138, 5, 1758958884833205406, 1615956178234252678, 5, 9006972988939074, 1299301332712168250, 1679, 7551169920727362, 8495705871124442, 943271023464430598, 1743, 7260864135289266, 8073647689730194, 5, 1877076270550883574, 5, 333239062699711226, 1596635784335596902, 1345652136649694950, 331775432535849998, 8637107879271322, 8539574071806242, 277178082778823702, 0, 1141482183165877114, 1691, 13, 8003712317851810, 13, 709796324846062622, 13, 13, 1551617611782135094, 1336495841430797918, 13, 8514434503433114, 13, 1372097976399109630, 13, 13, 916011930920647718, 1743, 21, 7761545049811226, 996848025568570430, 313145306278964558, 13, 7489063508273570, 1380243331564731878, 998580759612973046, 286475553245469734, 8188609988328410, 1362009030579092942, 1070145755262361422, 13, 7858928064089134, 13, 8064661997971810, 1436488766729493854, 405322679533968250, 612216067285016046, 8619029926660970] ++ tail) = some tail from by
      intro tail
      rfl) suffix5188
  | decide +kernel

theorem ok_root_11_2_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.l T4_2.r T5_2.r suffix5188 = some suffix5357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.l T4_2.r T5_2.r ([0, 0, 1887006475500644002, 1607783573083301738, 17, 2112125312560937530, 1679, 17, 17, 1679, 1769911931527071434, 531423091438175786, 17, 2274315991222344186, 17, 17, 1968062720654662378, 2157221722139257106, 1035826412198848658, 1977077445624727122, 630502274599994954, 0, 1373596726964324418, 1760905204248930050, 495394732069660258, 13, 1985611183932279434, 1089869795871672570, 1598775377229490026, 207164210023433930, 846674455066813962, 1098463849035508170, 1490689243392632858, 8909373986375554, 684545091526280842, 1841487088094341922, 2012992425078819250, 738589111330720082, 17, 9, 9, 486387853884434978, 1053840423537264810, 1418631572221609834, 8882723848718170, 2094172151904852650, 17, 1580357388645018338, 1778638238947387890, 504401836075837930, 0, 1679, 1877997799029991074, 684544972365268482, 17, 1679, 1679, 279221289118295714, 909724420705625594, 2148214901109045930, 2274314806089345242, 1202459117794592866, 17, 1796934481849961394, 2049135056288500106, 837667822553688338, 17, 1679, 1679, 486386288272811666, 1062846335908595194, 1679, 1679, 9005036757731130, 756601775786198642, 2004099343791991658, 2184242482947058002, 1044832847503149290, 17, 1598775763322277030, 1932041139660196362, 621494791457786282, 1152918722804156498, 0, 17, 1877997502426138242, 17, 17, 2193249673352341578, 1959061832214693506, 17, 1778918018667026170, 1959061737532765818, 1184443272117806594, 17, 17, 2103177406027827378, 17, 17, 243192139828176938, 819652204777973578, 0, 1691, 1691, 8882466544797530, 666530255332836986, 702085410391755474, 1256501796540369074, 8574852137191442, 459364904108558074, 1661334152287792106, 1868938551956253242, 477380169835276770, 1053839994476775538, 1651896107683965938, 9, 153121378455456466, 864689058891507986, 1691, 1691, 8600716883290106, 477378821992785650, 1691, 990789083593857394, 8293119680702618, 207163093165213562, 1427146765506251998, 1706861424126831330, 189149579052812938, 891710176064022754, 1444660035821817030, 1688381210619194138, 8786034902846282, 657523261376547218, 0, 1751896884369164034, 1125896867518776818, 1679839457474377594, 999796240917980762, 2067149068142520538, 17, 9, 1274515989453260810, 1625795802845845362, 1859982682934769370, 1008803053952849506, 1337565496005006858, 1517709591817025530, 1796932416728078138, 846673638931429058, 1238486432859010642, 1959062406603499842, 2103177234128844874, 1292529984592373738, 17, 9, 9, 1152918584858306666, 1463666559807383466, 8600699368007890, 243191864380680210, 1607782791214549906, 1796933219701017162, 819652994648181290, 17, 1008716500181044270, 1319552079553276682, 162127800791149266, 630501534922582498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5357
  | decide +kernel

theorem ok_root_11_2_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.r T4_2.l T5_2.l suffix5357 = some suffix5360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.r T4_2.l T5_2.l ([0, 9, 1569446561101139038] ++ tail) = some tail from by
      intro tail
      rfl) suffix5360
  | decide +kernel

theorem ok_root_11_2_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.r T4_2.l T5_2.r suffix5360 = some suffix5364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.r T4_2.l T5_2.r ([0, 9, 1768351611885390594, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5364
  | decide +kernel

theorem ok_root_11_2_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.r T4_2.r T5_2.l suffix5364 = some suffix5374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.l T3_11.r T4_2.r T5_2.l ([0, 13, 13, 13, 7629997152226170, 21, 13, 13, 602593124339748046, 8214491030301474] ++ tail) = some tail from by
      intro tail
      rfl) suffix5374
  | decide +kernel

theorem ok_root_11_2_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.r T4_2.r T5_2.r suffix5374 = some suffix5419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.l T3_11.r T4_2.r T5_2.r ([0, 800953577566177602, 1229041055382292554, 8451929741502474, 9, 8953465042807442, 0, 1061700621199215386, 9, 8320044302133442, 279221202083260290, 9, 13, 9, 9, 44841825103326122, 9, 9, 647184677398416454, 1116397712614513170, 8011936493414706, 8943437184325658, 9, 9, 7735207115917794, 8715081960585410, 9, 9, 8469680186477546, 450357978712361562, 89209352667393166, 9, 603330514391398874, 8231555267422490, 8767644181194914, 494220563908139666, 9, 7985599355865402, 8486589759084762, 945094642819697586, 9, 8662666212371178, 171134793359764098, 8390296247823090, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5419
  | decide +kernel

theorem ok_root_11_2_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.l T4_2.l T5_2.l suffix5419 = some suffix5420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.l T4_2.l T5_2.l ([2894942527423822942] ++ tail) = some tail from by
      intro tail
      rfl) suffix5420
  | decide +kernel

theorem ok_root_11_2_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.l T4_2.l T5_2.r suffix5420 = some suffix5421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.l T4_2.l T5_2.r ([2579716185873861554] ++ tail) = some tail from by
      intro tail
      rfl) suffix5421
  | decide +kernel

theorem ok_root_11_2_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.l T4_2.r T5_2.l suffix5421 = some suffix5422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.l T4_2.r T5_2.l ([1661703932184894854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5422
  | decide +kernel

theorem ok_root_11_2_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.l T4_2.r T5_2.r suffix5422 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.l.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.l T4_2.r T5_2.r ([1508703762235247830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_11_2_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.r T4_2.l T5_2.l suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.r T4_2.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_11_2_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.r T4_2.l T5_2.r suffix5423 = some suffix5423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.l.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.r T4_2.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5423
  | decide +kernel

theorem ok_root_11_2_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.r T4_2.r T5_2.l suffix5423 = some suffix5424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.l.v) T1_6.r T2_9.r T3_11.r T4_2.r T5_2.l ([656935064908467318] ++ tail) = some tail from by
      intro tail
      rfl) suffix5424
  | decide +kernel

theorem ok_root_11_2_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.r T4_2.r T5_2.r suffix5424 = some suffix5425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_11.r.v).add T4_2.r.v).add T5_2.r.v) T1_6.r T2_9.r T3_11.r T4_2.r T5_2.r ([882061737143380998] ++ tail) = some tail from by
      intro tail
      rfl) suffix5425
  | decide +kernel

theorem ok_root_11_2_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_9.v).add T3_11.v).add T4_2.v).add T5_2.v) T1_6 T2_9 T3_11 T4_2 T5_2 suffix4819 = some suffix5425 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_9 T3_11 T4_2 T5_2 suffix4820 = some suffix5425
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4834)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4831)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4829)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4825)
            · exact ok_root_11_2_2_b0
            · exact ok_root_11_2_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4830)
            · exact ok_root_11_2_2_b2
            · exact ok_root_11_2_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4832)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4832)
            · exact ok_root_11_2_2_b4
            · exact ok_root_11_2_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4833)
            · exact ok_root_11_2_2_b6
            · exact ok_root_11_2_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4835)
            · exact ok_root_11_2_2_b8
            · exact ok_root_11_2_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
            · exact ok_root_11_2_2_b10
            · exact ok_root_11_2_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
            · exact ok_root_11_2_2_b12
            · exact ok_root_11_2_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4836)
            · exact ok_root_11_2_2_b14
            · exact ok_root_11_2_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5419)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5357)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5069)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4954)
            · exact ok_root_11_2_2_b16
            · exact ok_root_11_2_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5188)
            · exact ok_root_11_2_2_b18
            · exact ok_root_11_2_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5364)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5360)
            · exact ok_root_11_2_2_b20
            · exact ok_root_11_2_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5374)
            · exact ok_root_11_2_2_b22
            · exact ok_root_11_2_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5423)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5421)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5420)
            · exact ok_root_11_2_2_b24
            · exact ok_root_11_2_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5422)
            · exact ok_root_11_2_2_b26
            · exact ok_root_11_2_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5423)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5423)
            · exact ok_root_11_2_2_b28
            · exact ok_root_11_2_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5424)
            · exact ok_root_11_2_2_b30
            · exact ok_root_11_2_2_b31

theorem ok_root_11_2_3 : run_root_11_2 T5_3 suffix5425 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_3 ([0, 2598115967505553850, 0, 576080329877797418, 1634803606934948886, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_4 : run_root_11_2 T5_4 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_5 : run_root_11_2 T5_5 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_6 : run_root_11_2 T5_6 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_7 : run_root_11_2 T5_7 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_8 : run_root_11_2 T5_8 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_9 : run_root_11_2 T5_9 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_10 : run_root_11_2 T5_10 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2_11 : run_root_11_2 T5_11 suffix5431 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix4815 = some suffix5431 := by
  have h12 : allH [] run_root_11_2 suffix5431 = some suffix5431 := rfl
  have h11 := prepend (f := run_root_11_2) ok_root_11_2_11 h12
  have h10 := prepend (f := run_root_11_2) ok_root_11_2_10 h11
  have h9 := prepend (f := run_root_11_2) ok_root_11_2_9 h10
  have h8 := prepend (f := run_root_11_2) ok_root_11_2_8 h9
  have h7 := prepend (f := run_root_11_2) ok_root_11_2_7 h8
  have h6 := prepend (f := run_root_11_2) ok_root_11_2_6 h7
  have h5 := prepend (f := run_root_11_2) ok_root_11_2_5 h6
  have h4 := prepend (f := run_root_11_2) ok_root_11_2_4 h5
  have h3 := prepend (f := run_root_11_2) ok_root_11_2_3 h4
  have h2 := prepend (f := run_root_11_2) ok_root_11_2_2 h3
  have h1 := prepend (f := run_root_11_2) ok_root_11_2_1 h2
  have h0 := prepend (f := run_root_11_2) ok_root_11_2_0 h1
  exact h0

theorem ok_root_11_3 : run_root_11 T4_3 suffix5431 = some suffix5443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([0, 0, 8134790416869754, 0, 21, 8618394716793186, 7761093508794674, 531424280813130158, 369293014613887994, 8143766001232634, 8301794814298930, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5443
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix5443 = some suffix5443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5443
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix5443 = some suffix5443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5443
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix5443 = some suffix5444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([1839583547787058270] ++ tail) = some tail from by
      intro tail
      rfl) suffix5444
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix5444 = some suffix5444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5444
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix5444 = some suffix5444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5444
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix5444 = some suffix5444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5444
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix5444 = some suffix5444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5444
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix5444 = some suffix5445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5445
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4810 = some suffix5445 := by
  have h12 : allH [] run_root_11 suffix5445 = some suffix5445 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_9.v) T1_6 T2_9 L3 L4 L5 suffix0 = some suffix5445 := by
  have h12 : allH [] run_root suffix5445 = some suffix5445 := rfl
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


end MUB6Joint.Seed0Native.Slab06_09
