import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_2_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.r T4_2.l T5_5.l suffix4613 = some suffix4613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.r T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4613
  | decide +kernel

theorem ok_root_6_2_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.r T4_2.l T5_5.r suffix4613 = some suffix4614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.r T4_2.l T5_5.r ([1895364529983705270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4614
  | decide +kernel

theorem ok_root_6_2_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.r T4_2.r T5_5.l suffix4614 = some suffix4614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_11.r T3_6.r T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4614
  | decide +kernel

theorem ok_root_6_2_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.r T4_2.r T5_5.r suffix4614 = some suffix4615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_6.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_11.r T3_6.r T4_2.r T5_5.r ([899945866748101286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4615
  | decide +kernel

theorem ok_root_6_2_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_6.v).add T4_2.v).add T5_5.v) T1_0 T2_11 T3_6 T4_2 T5_5 suffix3795 = some suffix4615 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_11 T3_6 T4_2 T5_5 suffix3796 = some suffix4615
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix4079)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3798)
            · exact ok_root_6_2_5_b0
            · exact ok_root_6_2_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
            · exact ok_root_6_2_5_b2
            · exact ok_root_6_2_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
            · exact ok_root_6_2_5_b4
            · exact ok_root_6_2_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3805)
            · exact ok_root_6_2_5_b6
            · exact ok_root_6_2_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4077)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3810)
            · exact ok_root_6_2_5_b8
            · exact ok_root_6_2_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4011)
            · exact ok_root_6_2_5_b10
            · exact ok_root_6_2_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4078)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4077)
            · exact ok_root_6_2_5_b12
            · exact ok_root_6_2_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4078)
            · exact ok_root_6_2_5_b14
            · exact ok_root_6_2_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4123)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4081)
            · exact ok_root_6_2_5_b16
            · exact ok_root_6_2_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4123)
            · exact ok_root_6_2_5_b18
            · exact ok_root_6_2_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
            · exact ok_root_6_2_5_b20
            · exact ok_root_6_2_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4124)
            · exact ok_root_6_2_5_b22
            · exact ok_root_6_2_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4613)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4467)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4131)
            · exact ok_root_6_2_5_b24
            · exact ok_root_6_2_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4468)
            · exact ok_root_6_2_5_b26
            · exact ok_root_6_2_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4614)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4613)
            · exact ok_root_6_2_5_b28
            · exact ok_root_6_2_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4614)
            · exact ok_root_6_2_5_b30
            · exact ok_root_6_2_5_b31

theorem ok_root_6_2_6 : run_root_6_2 T5_6 suffix4615 = some suffix4824 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_6 ([0, 1, 0, 1, 1, 3526327104418021998, 3089953126811193734, 1, 1, 2353010952421269510, 1, 1, 2531849821760012566, 0, 3107492073204105990, 3089556822310793222, 1, 1, 13, 2648125228964193418, 2215779588224442926, 13, 13, 13, 1667123509675458662, 1, 1352746016753713158, 1, 1, 1, 1, 1, 13, 13, 1158498226574459646, 897060750456692862, 13, 13, 13, 1, 1811937514259972102, 13, 2128051727891603462, 1, 1, 0, 2586214073166549286, 1, 1948267235872108550, 0, 2739423052297940998, 1, 2387039741807899214, 1864745065108590598, 1982454303368884230, 2676184911239233822, 1, 2451818035664908294, 1164376967277080582, 1, 1034431657852416006, 1, 1, 1, 411459240598421678, 618509976409653254, 79071798761746438, 475027557141557254, 934545239822417926, 1, 800096262009061382, 1, 1362061250656034822, 358761699835351046, 1705109143987552262, 1, 1345199354065543174, 1, 1, 1, 1, 1, 0, 1776884619885559814, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1069512551749599422, 1361929447290454022, 0, 312863654152388614, 1, 142377100440453126, 1, 1, 1, 1, 1, 510608801386906478, 366256119236092286, 6733202695586422, 15485203936264406, 13, 13, 151297197514367270, 1, 7418748312895934, 1, 7752522947232254, 1, 1, 1, 1, 1, 7058451970188182, 6856090509533782, 7374681663128494, 7172337382277774, 7410501824119430, 1, 7665141694456494, 1, 781483987505160198, 1578990866252988422, 1034459862817087494, 1, 620431518864203782, 26439925568094214, 1, 1, 1, 7823789305135598, 7924445756449598, 7673877616460094, 323449863294484486, 8338343214915790, 1, 1, 0, 728614103662878726, 1, 0, 25845854357929990, 1, 8266321136410678, 1, 1, 1, 1, 1, 7225173801648798, 6961248430727462, 7620529677058742, 7339046479765854, 7665279049933054, 1, 8029784158535974, 1, 8020399931867678, 1, 8257533574119990, 1, 1, 1, 1, 1, 7620615668229054, 7427093250163382, 7831412571022278, 21, 7889072582140614, 1, 8082264405623510, 1, 277511751873413126, 7897919472993014, 7603439801139350, 575431281603543046, 1, 170415100986146822, 8486669936460166, 1, 7976925743989766, 7779129841885790, 8003116307932298, 8294010319536622, 1, 8258576692765358, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4824
  | decide +kernel

theorem ok_root_6_2_7 : run_root_6_2 T5_7 suffix4824 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_6_2_8 : run_root_6_2 T5_8 suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_6_2_9 : run_root_6_2 T5_9 suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_6_2_10 : run_root_6_2 T5_10 suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_6_2_11 : run_root_6_2 T5_11 suffix4825 = some suffix4825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4825
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix3794 = some suffix4825 := by
  have h12 : allH [] run_root_6_2 suffix4825 = some suffix4825 := rfl
  have h11 := prepend (f := run_root_6_2) ok_root_6_2_11 h12
  have h10 := prepend (f := run_root_6_2) ok_root_6_2_10 h11
  have h9 := prepend (f := run_root_6_2) ok_root_6_2_9 h10
  have h8 := prepend (f := run_root_6_2) ok_root_6_2_8 h9
  have h7 := prepend (f := run_root_6_2) ok_root_6_2_7 h8
  have h6 := prepend (f := run_root_6_2) ok_root_6_2_6 h7
  have h5 := prepend (f := run_root_6_2) ok_root_6_2_5 h6
  have h4 := prepend (f := run_root_6_2) ok_root_6_2_4 h5
  have h3 := prepend (f := run_root_6_2) ok_root_6_2_3 h4
  have h2 := prepend (f := run_root_6_2) ok_root_6_2_2 h3
  have h1 := prepend (f := run_root_6_2) ok_root_6_2_1 h2
  have h0 := prepend (f := run_root_6_2) ok_root_6_2_0 h1
  exact h0

theorem ok_root_6_3 : run_root_6 T4_3 suffix4825 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([0, 1435314869886543770, 0, 8355001955378642, 0, 940902103520375318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_10 : run_root_6 T4_10 suffix4831 = some suffix4831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4831
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix4831 = some suffix4833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([3144044864252932094, 3779519547928383486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4833
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix3742 = some suffix4833 := by
  have h12 : allH [] run_root_6 suffix4833 = some suffix4833 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

theorem ok_root_7 : run_root T3_7 suffix4833 = some suffix4843 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3753849874825560070, 0, 0, 2648793877333602790, 337804879202351234, 0, 3055581230094721030, 0, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4843
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add v.v) T1_0 T2_11 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix4843 = some suffix4844 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([1946082802166458434] ++ tail) = some tail from by
      intro tail
      rfl) suffix4844
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix4844 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 13, 0, 13, 2162009293047829906, 13, 2279604260111947450, 13, 2332873219850466746, 13, 2360352394273867506, 13, 13, 13, 13, 13, 0, 1567261068575160298, 5940062532664018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

noncomputable def run_root_8_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_2.v).add v.v) T1_0 T2_11 T3_8 T4_2 v

theorem ok_root_8_2_0 : run_root_8_2 T5_0 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_1 : run_root_8_2 T5_1 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_2 : run_root_8_2 T5_2 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_3 : run_root_8_2 T5_3 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_4 : run_root_8_2 T5_4 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_5 : run_root_8_2 T5_5 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_6 : run_root_8_2 T5_6 suffix4863 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_8_2_7 : run_root_8_2 T5_7 suffix4863 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_7 ([0, 3127314256776331270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_8_2_8 : run_root_8_2 T5_8 suffix4865 = some suffix5022 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_8 ([0, 2766410834710045262, 2297389960727393402, 2531876208488256190, 2802809066910114922, 1555421770598909942, 3046161776395485934, 0, 9, 2279744997768737558, 9, 2316420195116447130, 2865388871576760694, 2450195688860308498, 1, 2756757122912227798, 2820735504640386046, 0, 13, 17, 3332910011158533306, 2990398601772111434, 9, 3179708458453825458, 3508312704956761306, 17, 3670776739839821450, 3323664965321983938, 13, 13, 2721009800668136358, 2396222862100935922, 13, 13, 13, 2414765025583195842, 13, 13, 13, 2693161216052782338, 13, 13, 2729559603009914546, 3109124210458182190, 0, 3733844726860264118, 3323664948109382850, 9, 3351363681156085466, 9, 3967679935366443662, 3395722173354349882, 3958671920387076838, 3950316283835147570, 3760514051431716498, 4202992302235505614, 4256287692418577650, 3009424894601695558, 2630533187834024630, 3000338040972357638, 3045968262231622606, 2676158521471636762, 3100063650018972390, 3333305836086874310, 2999406042119803550, 1, 3378174139892977670, 3387854806196101974, 3283999335631598642, 4014162819744477190, 4031214217666228302, 1, 1766602921970053870, 2460860951359431342, 0, 13, 13, 13, 13, 13, 13, 0, 1317245712969307194, 2559684928298876934, 1892611352651993702, 2307175589165985798, 2460878543700599374, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2830261665552490502, 0, 1, 1784643708901380502, 2280901684192961174, 1704141864899036126, 1920912626405642246, 1, 2198565856578982198, 1, 2613868989769974310, 0, 13, 13, 1, 1712256261962469446, 13, 13, 13, 1983013198360142798, 13, 13, 1, 2180129246032093638, 13, 13, 13, 2387761021048923306, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1, 0, 1, 1, 2227147763659386886, 1, 1, 1, 2721532713414987782, 1, 1034362306469851142, 1380453777859715078, 808585246800429798, 1272095368873837214, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5022
  | decide +kernel

theorem ok_root_8_2_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_2.l T5_9.l suffix5023 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_2.l T5_9.l ([1558254083943053130] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_8_2_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_2.l T5_9.r suffix5024 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_8_2_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_2.r T5_9.l suffix5024 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_8_2_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_2.r T5_9.r suffix5024 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_8_2_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_2.l T5_9.l suffix5024 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_2.l T5_9.l ([1603457385647314962] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_8_2_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_2.l T5_9.r suffix5025 = some suffix5026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_2.l T5_9.r ([617133230713207442] ++ tail) = some tail from by
      intro tail
      rfl) suffix5026
  | decide +kernel

theorem ok_root_8_2_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_2.r T5_9.l suffix5026 = some suffix5031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.r T4_2.r T5_9.l ([0, 9, 5, 1631411368542181130, 897209833940318466] ++ tail) = some tail from by
      intro tail
      rfl) suffix5031
  | decide +kernel

theorem ok_root_8_2_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_2.r T5_9.r suffix5031 = some suffix5032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.r T4_2.r T5_9.r ([599769206006741786] ++ tail) = some tail from by
      intro tail
      rfl) suffix5032
  | decide +kernel

theorem ok_root_8_2_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_2.l T5_9.l suffix5032 = some suffix5033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_2.l T5_9.l ([1972584811859425106] ++ tail) = some tail from by
      intro tail
      rfl) suffix5033
  | decide +kernel

theorem ok_root_8_2_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_2.l T5_9.r suffix5033 = some suffix5033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5033
  | decide +kernel

theorem ok_root_8_2_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_2.r T5_9.l suffix5033 = some suffix5034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.l T4_2.r T5_9.l ([2116700085809649130] ++ tail) = some tail from by
      intro tail
      rfl) suffix5034
  | decide +kernel

theorem ok_root_8_2_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_2.r T5_9.r suffix5034 = some suffix5034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5034
  | decide +kernel

theorem ok_root_8_2_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_2.l T5_9.l suffix5034 = some suffix5048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_2.l T5_9.l ([0, 2648124643926546322, 2792240140489267386, 17, 17, 2008614012521322114, 1594282494909552634, 13, 1990898895272613882, 1468182074123139418, 2350887189391304402, 17, 2368901939584608266, 2017620739530533162] ++ tail) = some tail from by
      intro tail
      rfl) suffix5048
  | decide +kernel

theorem ok_root_8_2_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_2.l T5_9.r suffix5048 = some suffix5049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_2.l T5_9.r ([1423145202154469914] ++ tail) = some tail from by
      intro tail
      rfl) suffix5049
  | decide +kernel

theorem ok_root_8_2_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_2.r T5_9.l suffix5049 = some suffix5175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_8.r T4_2.r T5_9.l ([0, 2855290097735603898, 3125506366366210090, 2621102710496852354, 3414448354073917266, 5, 3008412223517423338, 17, 3395721456355218826, 3233592345961363474, 2846282404794120482, 3814556237920204538, 3269620176827103418, 2107693178394817738, 1549246343950407434, 2117061256979093194, 1378109926567557362, 0, 5, 5, 2794274988461388842, 5, 1739579635626145770, 2522023906453534042, 2116699545138394930, 2891318801012265646, 5, 0, 3116498910775543794, 17, 3422743363146987146, 3107491226315863874, 3422743916681021882, 3143520551128500730, 3904628724153194674, 3481290149205117234, 17, 17, 3386714557864847114, 17, 3395722164721387914, 17, 3742499052314028210, 3440757710099458330, 2458973829488936642, 2224786434335434602, 2639117565409326162, 2287836528488387986, 2693196554514557138, 2395923528792066386, 3062456358725121754, 2585074403644684266, 2657132024290551602, 17, 2837275794629117314, 2576066810284516962, 2864297872908724442, 2630110460608973114, 3161535216177743730, 2819261378561976362, 0, 17, 5, 17, 3143520005701769642, 2828267868862331426, 17, 17, 17, 17, 1981591900031584250, 1954569950164588154, 5, 2116700146013555138, 1801448026312067642, 2170742972049684658, 1738397193409362290, 17, 2341879479521961746, 17, 17, 17, 2531030805110245562, 2251807469534415170, 0, 5, 4355515545923876554, 4129886835222509474, 5, 3796541668572239146, 3449764351529350690, 5, 4391016861382547242, 3904627921715992562, 4608015385327686954, 4346498580811347466, 2793100952008127006, 5, 3378692210756154366, 2829015347506443634, 3280882671906976502, 5, 3179548923953721942, 2783231925101982718, 3207708507746857246, 5, 3796542239287129210, 3206570383708255762, 3797890992384766606, 3351792582517584886, 0, 5, 5, 5, 3535332598000892050, 3224584052207253794, 5, 5, 2315490409318446762, 5, 2440958156096550178, 5, 2765217380102002474, 2350885982799640586, 2928313308635198762, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5175
  | decide +kernel

theorem ok_root_8_2_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_2.r T5_9.r suffix5175 = some suffix5180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_8.r T4_2.r T5_9.r ([0, 617176876355418866, 5, 1612296124804422170, 1684484689617746426] ++ tail) = some tail from by
      intro tail
      rfl) suffix5180
  | decide +kernel

theorem ok_root_8_2_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_2.l T5_9.l suffix5180 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_2.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_2_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_2.l T5_9.r suffix5181 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_2_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_2.r T5_9.l suffix5181 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.l T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_2_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_2.r T5_9.r suffix5181 = some suffix5181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5181
  | decide +kernel

theorem ok_root_8_2_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_2.l T5_9.l suffix5181 = some suffix5182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_2.l T5_9.l ([366001029868017466] ++ tail) = some tail from by
      intro tail
      rfl) suffix5182
  | decide +kernel

theorem ok_root_8_2_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_2.l T5_9.r suffix5182 = some suffix5182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5182
  | decide +kernel

theorem ok_root_8_2_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_2.r T5_9.l suffix5182 = some suffix5183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_8.r T4_2.r T5_9.l ([6363832922068522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5183
  | decide +kernel

theorem ok_root_8_2_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_2.r T5_9.r suffix5183 = some suffix5184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_8.r T4_2.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5184
  | decide +kernel

theorem ok_root_8_2_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_2.l T5_9.l suffix5184 = some suffix5185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_2.l T5_9.l ([986780897342092666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5185
  | decide +kernel

theorem ok_root_8_2_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_2.l T5_9.r suffix5185 = some suffix5185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5185
  | decide +kernel

theorem ok_root_8_2_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_2.r T5_9.l suffix5185 = some suffix5186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.l T4_2.r T5_9.l ([1234725167544406830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5186
  | decide +kernel

theorem ok_root_8_2_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_2.r T5_9.r suffix5186 = some suffix5186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.l T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5186
  | decide +kernel

theorem ok_root_8_2_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_2.l T5_9.l suffix5186 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_2.l T5_9.l ([0, 1131010434744317314, 21, 13, 1077468616064739122, 21, 1531355812808598890, 1085375995393947458, 1468815591034316594, 833324258803075274, 13, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_8_2_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_2.l T5_9.r suffix5199 = some suffix5200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_2.l T5_9.r ([5250621304527330] ++ tail) = some tail from by
      intro tail
      rfl) suffix5200
  | decide +kernel

theorem ok_root_8_2_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_2.r T5_9.l suffix5200 = some suffix5362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_8.r T4_2.r T5_9.l ([0, 1059137558660338502, 21, 0, 21, 21, 5, 5, 13, 21, 34326749713920734, 21, 1014163135339111578, 21, 645294327467077742, 239807358723682878, 13, 834212663854147530, 843971928517891022, 87006551742264538, 21, 21, 21, 13, 21, 21, 21, 13, 21, 7163969390068542, 21, 5668813286135746, 844367245688697470, 6635348406785610, 1594485372479771390, 995303925663421850, 1883216602073993222, 1094822312449930038, 0, 1486583699501393202, 1148532252723701226, 1252431703494480190, 698066711495946814, 13, 1342600452459767834, 1532217829371036858, 995876057736410546, 13, 1702369221820270226, 1864498971673703126, 1621304256947614810, 13, 1774541396559087698, 3, 3, 13, 21, 60028901798490118, 21, 13, 13, 249655108762747670, 6249330829403258, 13, 13, 789018339437330790, 347331324739121726, 13, 13, 933560137399198726, 509900715345806546, 0, 21, 301749609544127462, 21, 941551387473791170, 21, 292927488226907842, 21, 1495203450116941626, 1351088038955013490, 1022325077392365130, 1522225330996308194, 1243001991091988834, 1387117118971692906, 1031332516749699138, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 5233648863946162, 21, 0, 1595869378765533190, 1181300572809064758, 5, 3, 3, 2092662678802657374, 1678085085384929774, 2000318576547549190, 1558508382275498158, 1, 1893062115107795030, 3, 3, 2524164230643331078, 2091528215326617958, 763442354416160774, 114748086650908678, 331624894690603014, 7092815271449046, 1079806097255567366, 431296367021625350, 1087050964737978374, 519263220745695238, 1078579300778225670, 781105720814833670, 6082033897386094, 1416938679140954118, 853847868404568070, 0, 5, 5, 1639318083686347958, 123059887084139962, 5, 5, 1162103409575195222, 743303562565514174, 5, 1103389793061942298, 544951870695667130, 1659006531997266686, 1226607968192033874, 21, 21, 21, 7821491072553326, 5, 5650441760911606, 21, 510993669348577286, 6011132585481014, 21, 151145383400042606, 6924436091204294, 21, 21, 7533138749346422, 21, 708300991185867310, 447655162424116298, 21, 250138713440579590, 6811408812475626] ++ tail) = some tail from by
      intro tail
      rfl) suffix5362
  | decide +kernel

theorem ok_root_8_2_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_2.r T5_9.r suffix5362 = some suffix5368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_8.r T4_2.r T5_9.r ([0, 21, 21, 4872243787405778, 5636348710787274, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5368
  | decide +kernel

theorem ok_root_8_2_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_2.v).add T5_9.v) T1_0 T2_11 T3_8 T4_2 T5_9 suffix5022 = some suffix5368 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_11 T3_8 T4_2 T5_9 suffix5023 = some suffix5368
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5180)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5032)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5024)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5024)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5024)
            · exact ok_root_8_2_9_b0
            · exact ok_root_8_2_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5024)
            · exact ok_root_8_2_9_b2
            · exact ok_root_8_2_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5026)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5025)
            · exact ok_root_8_2_9_b4
            · exact ok_root_8_2_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5031)
            · exact ok_root_8_2_9_b6
            · exact ok_root_8_2_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5034)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5033)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5033)
            · exact ok_root_8_2_9_b8
            · exact ok_root_8_2_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5034)
            · exact ok_root_8_2_9_b10
            · exact ok_root_8_2_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5049)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5048)
            · exact ok_root_8_2_9_b12
            · exact ok_root_8_2_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5175)
            · exact ok_root_8_2_9_b14
            · exact ok_root_8_2_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5184)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5181)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5181)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5181)
            · exact ok_root_8_2_9_b16
            · exact ok_root_8_2_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5181)
            · exact ok_root_8_2_9_b18
            · exact ok_root_8_2_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5182)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5182)
            · exact ok_root_8_2_9_b20
            · exact ok_root_8_2_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5183)
            · exact ok_root_8_2_9_b22
            · exact ok_root_8_2_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5186)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5185)
            · exact ok_root_8_2_9_b24
            · exact ok_root_8_2_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5186)
            · exact ok_root_8_2_9_b26
            · exact ok_root_8_2_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5200)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5199)
            · exact ok_root_8_2_9_b28
            · exact ok_root_8_2_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5362)
            · exact ok_root_8_2_9_b30
            · exact ok_root_8_2_9_b31

theorem ok_root_8_2_10 : run_root_8_2 T5_10 suffix5368 = some suffix5369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5369
  | decide +kernel

theorem ok_root_8_2_11 : run_root_8_2 T5_11 suffix5369 = some suffix5369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5369
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix4863 = some suffix5369 := by
  have h12 : allH [] run_root_8_2 suffix5369 = some suffix5369 := rfl
  have h11 := prepend (f := run_root_8_2) ok_root_8_2_11 h12
  have h10 := prepend (f := run_root_8_2) ok_root_8_2_10 h11
  have h9 := prepend (f := run_root_8_2) ok_root_8_2_9 h10
  have h8 := prepend (f := run_root_8_2) ok_root_8_2_8 h9
  have h7 := prepend (f := run_root_8_2) ok_root_8_2_7 h8
  have h6 := prepend (f := run_root_8_2) ok_root_8_2_6 h7
  have h5 := prepend (f := run_root_8_2) ok_root_8_2_5 h6
  have h4 := prepend (f := run_root_8_2) ok_root_8_2_4 h5
  have h3 := prepend (f := run_root_8_2) ok_root_8_2_3 h4
  have h2 := prepend (f := run_root_8_2) ok_root_8_2_2 h3
  have h1 := prepend (f := run_root_8_2) ok_root_8_2_1 h2
  have h0 := prepend (f := run_root_8_2) ok_root_8_2_0 h1
  exact h0

theorem ok_root_8_3 : run_root_8 T4_3 suffix5369 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 0, 4086570664574373894, 0, 1, 0, 0, 5, 3545865309325882102, 5, 0, 5, 0, 2380330586129362950, 1497589016353043342, 7931648334737830, 0, 592496561338971970, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4843 = some suffix5388 := by
  have h12 : allH [] run_root_8 suffix5388 = some suffix5388 := rfl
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
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add v.v) T1_0 T2_11 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix5388 = some suffix5388 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5388
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix5388 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([2371562472774625290, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_2.v).add v.v) T1_0 T2_11 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_11
