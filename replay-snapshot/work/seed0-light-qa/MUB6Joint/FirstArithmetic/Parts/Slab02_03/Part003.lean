import MUB6Joint.FirstArithmetic.Parts.Slab02_03.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_6_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.r T4_6.r T5_8.l suffix3568 = some suffix3634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_4.r T4_6.r T5_8.l ([0, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3227640462122687974, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 603, 5, 5, 5, 2001140783331155406, 5, 5, 5, 2704247269695168142, 5, 5, 1, 2072578686141341678, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5, 1, 5, 5, 5, 3136733778123168186, 3681695024522730998, 3271041210684284158, 3433619569476901746, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3634
  | decide +kernel

theorem ok_root_4_6_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.r T4_6.r T5_8.r suffix3634 = some suffix3730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_4.r T4_6.r T5_8.r ([0, 0, 4295524574767880138, 21, 3934502728222382066, 4609646548362728406, 5, 21, 4276512502524680498, 21, 5, 5, 5, 5, 5, 5, 21, 5, 4609022652705813682, 3970127918163564306, 0, 603, 4500716282676663214, 603, 4609137148128621246, 4021783648947674162, 3815391355099190474, 3397098149779609586, 4364962657191842534, 3807057012647270858, 4608319085825356970, 4077704213059082386, 21, 3287802566699653874, 4129860760203982202, 3617137213818542466, 4607506426590720998, 5, 3726844599608546866, 5, 5, 5, 3483078894850938514, 5, 3645410920181536186, 5, 3861697578932377282, 5, 5, 5, 3590804792038922050, 5, 5, 4274934627744879794, 0, 5, 4609418828802535982, 5, 21, 3699217693820327594, 4608531025239454118, 5, 4608926926240108838, 5, 5, 4608122221201142574, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 5, 5, 4266345543254414150, 4302690147629013770, 3824478070006356594, 4535466183951914786, 3888025667056441562, 5, 5, 5, 3537192767790782250, 5, 3555339356686259754, 5, 3298440508736543298, 3662968101714008218, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3730
  | decide +kernel

theorem ok_root_4_6_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_4.v).add T4_6.v).add T5_8.v) T1_2 T2_3 T3_4 T4_6 T5_8 suffix805 = some suffix3730 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_3 T3_4 T4_6 T5_8 suffix806 = some suffix3730
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2861)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2619)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1162)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1130)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1030)
            · exact ok_root_4_6_8_b0
            · exact ok_root_4_6_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1155)
            · exact ok_root_4_6_8_b2
            · exact ok_root_4_6_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2090)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1686)
            · exact ok_root_4_6_8_b4
            · exact ok_root_4_6_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2334)
            · exact ok_root_4_6_8_b6
            · exact ok_root_4_6_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2634)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2632)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2627)
            · exact ok_root_4_6_8_b8
            · exact ok_root_4_6_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2633)
            · exact ok_root_4_6_8_b10
            · exact ok_root_4_6_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2775)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2724)
            · exact ok_root_4_6_8_b12
            · exact ok_root_4_6_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2819)
            · exact ok_root_4_6_8_b14
            · exact ok_root_4_6_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3415)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2874)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2870)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2869)
            · exact ok_root_4_6_8_b16
            · exact ok_root_4_6_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2873)
            · exact ok_root_4_6_8_b18
            · exact ok_root_4_6_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3081)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2996)
            · exact ok_root_4_6_8_b20
            · exact ok_root_4_6_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3227)
            · exact ok_root_4_6_8_b22
            · exact ok_root_4_6_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3419)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3417)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3416)
            · exact ok_root_4_6_8_b24
            · exact ok_root_4_6_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3418)
            · exact ok_root_4_6_8_b26
            · exact ok_root_4_6_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3568)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3499)
            · exact ok_root_4_6_8_b28
            · exact ok_root_4_6_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3634)
            · exact ok_root_4_6_8_b30
            · exact ok_root_4_6_8_b31

theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix3730 = some suffix3738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_9 ([0, 3932848943237275654, 3492227397504155654, 4607585788510806286, 4131710125878215254, 3744604959376486406, 4607750878899255538, 4608951612996130110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3738
  | decide +kernel

theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix3738 = some suffix3738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3738
  | decide +kernel

theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix3738 = some suffix3738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3738
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix792 = some suffix3738 := by
  have h12 : allH [] run_root_4_6 suffix3738 = some suffix3738 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

theorem ok_root_4_7 : run_root_4 T4_7 suffix3738 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0, 0, 0, 1, 4105096256014938118, 1, 4608716724832285574, 0, 5, 0, 3475181170818576390, 1, 3681898169798497062, 1, 5, 3591676197609673550, 3421547815128537222, 0, 3771635884630218154, 4311698422005502454, 5, 5, 0, 1, 1, 3897235392327324454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix726 = some suffix3765 := by
  have h12 : allH [] run_root_4 suffix3765 = some suffix3765 := rfl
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
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_3.v).add T3_5.v).add v.v) T1_2 T2_3 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix3765 = some suffix3765 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3765
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix3765 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([0, 0, 5258064885562654, 1206971180036414378, 2080670125893020918, 2179810658966298622] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

noncomputable def run_root_5_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_5.v).add T4_6.v).add v.v) T1_2 T2_3 T3_5 T4_6 v

theorem ok_root_5_6_0 : run_root_5_6 T5_0 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_1 : run_root_5_6 T5_1 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_2 : run_root_5_6 T5_2 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_3 : run_root_5_6 T5_3 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_4 : run_root_5_6 T5_4 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_5 : run_root_5_6 T5_5 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_6 : run_root_5_6 T5_6 suffix3771 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_5_6_7 : run_root_5_6 T5_7 suffix3771 = some suffix3772 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3772
  | decide +kernel

theorem ok_root_5_6_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.l T4_6.l T5_8.l suffix3773 = some suffix3786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.l T4_6.l T5_8.l ([0, 4608047539608498, 4608618610891298, 17, 1378109464198597306, 5293859758615574, 21, 5382383463385770, 21, 815159172325641542, 5409019830841190, 1058354114868997198, 797145259197770626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3786
  | decide +kernel

theorem ok_root_5_6_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.l T4_6.l T5_8.r suffix3786 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.l T4_6.l T5_8.r ([0, 1333072863127722042, 1666339660838716794, 2819260860972482942, 17, 950266792627382490, 0, 995303222206719770, 2062655960608809878, 1161936631715902826, 2341879300756578678, 1396123584437102554, 2251807178982352074, 1567260554868573850, 2495001704889312054, 1288037437937608658, 9, 1104031492442547778, 9, 436857160956684218, 1112449430774040762, 9, 1333178790936741682, 2522453959593968550, 986296263570131066, 1954569810086282546, 2792766771568902622, 842181153047013266, 1918540720497453514, 0, 17, 17, 1846483688534689658, 17, 17, 17, 1486195465809430866, 2395922221498344938, 1693361250506696762, 2684152735147680866, 17, 1360094989373294866, 2143721002706880058, 17, 17, 1954570011278125306, 2729188782516405682, 17, 3134512740624467018, 1756411662167861434] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_5_6_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.l T4_6.r T5_8.l suffix3836 = some suffix3873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.l T4_6.r T5_8.l ([0, 455452898553452338, 1675347683405482298, 6697398057200546, 0, 21, 4899250415761570, 13, 13, 418843551006140850, 21, 5729923543083434, 21, 5915122377689066, 21, 6099358329867662, 5048784679291730, 13, 473827937554712946, 4776011126500178, 0, 13, 5180571640776978, 222026579613708014, 0, 1004311321898601042, 1387117143961209546, 5686328286596902, 482017100267301998, 1022968024536738474, 418843371145055234, 275546252863123454, 1031332997398867166, 1396511706541747106, 923246383087987750, 0, 986296890290653802] ++ tail) = some tail from by
      intro tail
      rfl) suffix3873
  | decide +kernel

theorem ok_root_5_6_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.l T4_6.r T5_8.r suffix3873 = some suffix3968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.l T4_6.r T5_8.r ([0, 2179750714219167950, 1, 2739406186547314694, 2747203837220988170, 17, 0, 1396124121493099294, 1, 1756482855396347910, 1, 1058354114795296194, 1801447993068348658, 2810253867767120166, 2116700318978806446, 1, 1432152797719963330, 2233793205347656670, 1, 1369867260572845066, 2649073658519257350, 1721297908686512382, 1, 571965424697697770, 1981855342399087206, 761116978464858990, 1, 1630460664635827474, 2846810035816751542, 2053834686427087358, 3171315619666575366, 1139418874222257962, 2197764348936807302, 1351088357314454890, 2504009346986656086, 3117571508413464582, 0, 13, 1, 1, 1, 2603872000482779142, 1, 1, 1, 1, 1207078697155191970, 2468314767251480942, 1774981108645716318, 0, 2053649494564324938, 2855289846508462854, 2341880162555806906, 3206570827812954374, 1702368697842886538, 17, 2576066896989012918, 2224786220006336338, 17, 2467980848740853298, 3161534788249740030, 17, 1972584727992583858, 3044449699040739950, 2368901916007220362, 3481378255340929030, 1522224764878456858, 2359893917973030130, 1729390596761700066, 2630110084593820510, 2197764640138332146, 3026426529704723522, 2531031355989083786, 3422743524512981606, 1783433474248607954, 17, 1972584873229060082, 2693160436083320034, 3661539867006189838, 0, 1, 3535333797688738070, 2873613220652343854, 3563120239801384966, 1, 2972383896792146246, 3008466122268288154, 3913688935248461830, 3932371681701306374, 2981391018334733150, 3743343540266377222, 2071663971267086074, 2828268451202262034, 2513017215995069530, 3305650398569062662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3968
  | decide +kernel

theorem ok_root_5_6_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.r T4_6.l T5_8.l suffix3968 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.r T4_6.l T5_8.l ([5039155221056234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_5_6_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.r T4_6.l T5_8.r suffix3969 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.r T4_6.l T5_8.r ([1094382577066100930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_5_6_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.r T4_6.r T5_8.l suffix3970 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.l T3_5.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_5_6_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.r T4_6.r T5_8.r suffix3970 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.l T3_5.r T4_6.r T5_8.r ([1810464307378947274] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_5_6_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.l T4_6.l T5_8.l suffix3971 = some suffix3974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.l T4_6.l T5_8.l ([0, 17, 2053649297011182694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3974
  | decide +kernel

theorem ok_root_5_6_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.l T4_6.l T5_8.r suffix3974 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.l T4_6.l T5_8.r ([0, 2711174529443916114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_5_6_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.l T4_6.r T5_8.l suffix3976 = some suffix3978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.l T4_6.r T5_8.l ([0, 2467981029446319042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3978
  | decide +kernel

theorem ok_root_5_6_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.l T4_6.r T5_8.r suffix3978 = some suffix3985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.l T4_6.r T5_8.r ([0, 3152527683780437962, 3598383776718464194, 3805550222433154410, 4174844962989380078, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3985
  | decide +kernel

theorem ok_root_5_6_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.r T4_6.l T5_8.l suffix3985 = some suffix3985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3985
  | decide +kernel

theorem ok_root_5_6_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.r T4_6.l T5_8.r suffix3985 = some suffix3985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.r T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3985
  | decide +kernel

theorem ok_root_5_6_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.r T4_6.r T5_8.l suffix3985 = some suffix3985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_3.r T3_5.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3985
  | decide +kernel

theorem ok_root_5_6_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.r T4_6.r T5_8.r suffix3985 = some suffix3986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_3.r T3_5.r T4_6.r T5_8.r ([2801246801352706106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3986
  | decide +kernel

theorem ok_root_5_6_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.l T4_6.l T5_8.l suffix3986 = some suffix3993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.l T4_6.l T5_8.l ([0, 42171772774751154, 545312519892680638, 231305625836093438, 1307028049010629846, 346838383177940294, 1947572019314826058] ++ tail) = some tail from by
      intro tail
      rfl) suffix3993
  | decide +kernel

theorem ok_root_5_6_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.l T4_6.l T5_8.r suffix3993 = some suffix4023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.l T4_6.l T5_8.r ([0, 0, 9, 1613593103997859922, 9, 9, 905970145033734146, 1927908336956447498, 0, 1550028232262113842, 1784329890943506738, 2649082196913210834, 1130560856888953410, 9, 1675627885044275994, 2522480133123827594, 1918901601557936706, 2774787351272064634, 1288037198235831130, 1432152549545454274, 2260814507571341186, 1965383730499582426, 9, 1865838440256568154, 2091176837156706970, 2739598151639365514, 1523042110927125370, 3126244095606764898, 1657411764805884266, 2505736761087367514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4023
  | decide +kernel

theorem ok_root_5_6_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.l T4_6.r T5_8.l suffix4023 = some suffix4071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.l T4_6.r T5_8.l ([0, 21, 646103174515529954, 1470719345574286898, 21, 970388597070896534, 0, 69492723874734078, 609221087393226142, 141832093218021374, 1105012964617886690, 4916766418214398, 239315302163832062, 519588855075594238, 969091440355319438, 5, 1424381672895290614, 355793105800871654, 743472169434619302, 5, 5, 5, 5, 573526151176134046, 5, 5, 5, 5, 5, 5, 5, 0, 1569253256209635890, 1848115930328996730, 5, 5, 5, 5, 5, 5, 869625650737167210, 1559362342532159762, 1596819177379731762, 1948223230879733690, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4071
  | decide +kernel

theorem ok_root_5_6_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.l T4_6.r T5_8.r suffix4071 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.l T4_6.r T5_8.r ([0, 0, 1641116018934965770, 9, 1929557673117778978, 1, 897314561866729266, 1122639859158672770, 1, 1865953167423674098, 2775635925140751310, 2181398852954404130, 3064007159039812142, 1140122132694788122, 9, 1378927476902954634, 2477910750687421246, 9, 2074288037948700162, 9, 2037854663600216090, 9, 2290241080945317594, 2974541684593480738, 9, 1623075524203501514, 9, 3046028219780219278, 0, 2299108144008032686, 1, 1397544373424997206, 1, 2604974987316499134, 1, 3118702274625703942, 1, 1676314869358478458, 1, 1, 2353722458517009514, 1, 2569649104468579730, 3226884112883626686, 2840041124037399618, 1, 1884460370480141930, 2721962388857099142, 1, 1, 1415220122352788938, 2424008507395515102, 1865910101786637198, 1, 0, 2063685198214150130, 2919421431526794362, 2424127366319371842, 3243808276895191782, 1333293397843208482, 2369340643233670538, 1594572819852597170, 2648660714592748554, 2234232985123903778, 3063123400798983474, 2648705206090471330, 3423517087313474462, 1621303948643199490, 2513016232799954522, 1864498629160311026, 2810306752284910826, 2199738131320674530, 2857087497417520634, 2452133318762698706, 3100413913180001490, 1595596589731535306, 9, 1820926242120186050, 2622487415818483098, 2334591187836475802, 2964901355619456666, 5, 3226250974574335362, 1739338167192009410, 2513974482969450346, 2000753756710377922, 2748284911974094434, 3414773830978712422, 0, 2901737947302728702, 3626772746694635750, 3361492274415407630, 1, 1936925934326838730, 2982041603731079750, 1, 3063476279077508594, 3869505615156580758, 3460202167271429194, 4203066785295552518, 2206772613123487618, 3179672513811620646, 3643631511238742246, 5, 3379786743917286270, 5, 3699709572076876262, 2100343079016863618, 2874821048015590482, 5, 3163201086597567190, 5, 3519143408859878458, 5, 5, 5, 3018619765720970538, 5, 3343019830998635454, 3671747539683889518, 2099125339900409714, 2837776890663433362, 2513799725044725098, 3126315258919736022, 2326129509784360522, 2596477626222646474, 3154703923299045894, 1974550255861265690, 9, 2722112033544738794, 3262297629991638354, 2875384091778225866, 3361552932515353642, 2244159225624270914, 2514656703828465386, 3036845502391006306] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_5_6_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.r T4_6.l T5_8.l suffix4207 = some suffix4207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4207
  | decide +kernel

theorem ok_root_5_6_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.r T4_6.l T5_8.r suffix4207 = some suffix4208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.r T4_6.l T5_8.r ([851426130548713514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4208
  | decide +kernel

theorem ok_root_5_6_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.r T4_6.r T5_8.l suffix4208 = some suffix4209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.l T3_5.r T4_6.r T5_8.l ([645171149474969714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4209
  | decide +kernel

theorem ok_root_5_6_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.r T4_6.r T5_8.r suffix4209 = some suffix4210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.l T3_5.r T4_6.r T5_8.r ([2045706864545051818] ++ tail) = some tail from by
      intro tail
      rfl) suffix4210
  | decide +kernel

theorem ok_root_5_6_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.l T4_6.l T5_8.l suffix4210 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.l T4_6.l T5_8.l ([0, 1657332165606006670, 1, 2144248918349716878, 1576267943477107990, 2612095483577048726, 5, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_5_6_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.l T4_6.l T5_8.r suffix4218 = some suffix4229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.l T4_6.l T5_8.r ([0, 2476986945734720514, 2936354554662402738, 3490296999767996242, 2296843574728039018, 3071462353792473994, 2793650529136286306, 3288734124210133122, 2405633417212336882, 3009387938845825954, 3459369584128170522] ++ tail) = some tail from by
      intro tail
      rfl) suffix4229
  | decide +kernel

theorem ok_root_5_6_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.l T4_6.r T5_8.l suffix4229 = some suffix4243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.l T4_6.r T5_8.l ([0, 5, 2523171428405091162, 2802843240103942602, 1918638624467852374, 2918929703534337262, 3126662642647702362, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4243
  | decide +kernel

theorem ok_root_5_6_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.l T4_6.r T5_8.r suffix4243 = some suffix4306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.l T4_6.r T5_8.r ([0, 0, 2377908582944799314, 3215683095874139634, 2819261767257962810, 3634579648618886234, 1864498259348900482, 17, 2089678489749842386, 2837275573038122578, 2458973315470867154, 17, 2801247221977823802, 3517319000714360306, 17, 2215779175822002786, 17, 2424364284852050530, 3072644870847059786, 5, 3361007308652959290, 1855983392915463114, 2612666844247013426, 5, 2864974088164988730, 5, 3189268076340377618, 5, 3459677688170551066, 1954570252457114830, 2702220099234298122, 5, 2981522595587045418, 3787869127356634458, 3360858560211719962, 3986423536901165990, 2648124672306403642, 3152527573008414354, 2999713469697103778, 3490456115421172938, 3481360636561070738, 3787534832369031098, 3599078783530834170, 4139009405163148834, 17, 3242599839845996922, 17, 2938020949770901786, 3352088190159689522, 5, 3406342637832115754, 2649241221834217842, 3117298924126214010, 5, 3225710804833670754, 3108823509661391426, 3473320376405072042, 5, 3500619171207583658, 2901073364858706594, 3288039902733670682, 5, 3351494926218041346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4306
  | decide +kernel

theorem ok_root_5_6_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.r T4_6.l T5_8.l suffix4306 = some suffix4307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.r T4_6.l T5_8.l ([1846483912520997958] ++ tail) = some tail from by
      intro tail
      rfl) suffix4307
  | decide +kernel

theorem ok_root_5_6_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.r T4_6.l T5_8.r suffix4307 = some suffix4308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.r T4_6.l T5_8.r ([2576066854519552562] ++ tail) = some tail from by
      intro tail
      rfl) suffix4308
  | decide +kernel

theorem ok_root_5_6_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.r T4_6.r T5_8.l suffix4308 = some suffix4309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_3.r T3_5.r T4_6.r T5_8.l ([2477515617444305474] ++ tail) = some tail from by
      intro tail
      rfl) suffix4309
  | decide +kernel

theorem ok_root_5_6_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.r T4_6.r T5_8.r suffix4309 = some suffix4310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_5.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_3.r T3_5.r T4_6.r T5_8.r ([3062772540263897090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4310
  | decide +kernel

theorem ok_root_5_6_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_5.v).add T4_6.v).add T5_8.v) T1_2 T2_3 T3_5 T4_6 T5_8 suffix3772 = some suffix4310 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_3 T3_5 T4_6 T5_8 suffix3773 = some suffix4310
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3986)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3971)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3968)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3836)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3786)
            · exact ok_root_5_6_8_b0
            · exact ok_root_5_6_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3873)
            · exact ok_root_5_6_8_b2
            · exact ok_root_5_6_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3969)
            · exact ok_root_5_6_8_b4
            · exact ok_root_5_6_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3970)
            · exact ok_root_5_6_8_b6
            · exact ok_root_5_6_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3985)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3976)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3974)
            · exact ok_root_5_6_8_b8
            · exact ok_root_5_6_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3978)
            · exact ok_root_5_6_8_b10
            · exact ok_root_5_6_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3985)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3985)
            · exact ok_root_5_6_8_b12
            · exact ok_root_5_6_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3985)
            · exact ok_root_5_6_8_b14
            · exact ok_root_5_6_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix4210)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4207)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4023)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3993)
            · exact ok_root_5_6_8_b16
            · exact ok_root_5_6_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4071)
            · exact ok_root_5_6_8_b18
            · exact ok_root_5_6_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4208)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4207)
            · exact ok_root_5_6_8_b20
            · exact ok_root_5_6_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4209)
            · exact ok_root_5_6_8_b22
            · exact ok_root_5_6_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix4306)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4229)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4218)
            · exact ok_root_5_6_8_b24
            · exact ok_root_5_6_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4243)
            · exact ok_root_5_6_8_b26
            · exact ok_root_5_6_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix4308)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4307)
            · exact ok_root_5_6_8_b28
            · exact ok_root_5_6_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix4309)
            · exact ok_root_5_6_8_b30
            · exact ok_root_5_6_8_b31

theorem ok_root_5_6_9 : run_root_5_6 T5_9 suffix4310 = some suffix4319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_9 ([0, 3481289903443157270, 3423987969778294790, 3886614389126628334, 3482886768054317062, 2955499856892530926, 3850585038299477954, 3806305999946519794, 3598384486015849746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4319
  | decide +kernel

theorem ok_root_5_6_10 : run_root_5_6 T5_10 suffix4319 = some suffix4319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4319
  | decide +kernel

theorem ok_root_5_6_11 : run_root_5_6 T5_11 suffix4319 = some suffix4319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4319
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix3771 = some suffix4319 := by
  have h12 : allH [] run_root_5_6 suffix4319 = some suffix4319 := rfl
  have h11 := prepend (f := run_root_5_6) ok_root_5_6_11 h12
  have h10 := prepend (f := run_root_5_6) ok_root_5_6_10 h11
  have h9 := prepend (f := run_root_5_6) ok_root_5_6_9 h10
  have h8 := prepend (f := run_root_5_6) ok_root_5_6_8 h9
  have h7 := prepend (f := run_root_5_6) ok_root_5_6_7 h8
  have h6 := prepend (f := run_root_5_6) ok_root_5_6_6 h7
  have h5 := prepend (f := run_root_5_6) ok_root_5_6_5 h6
  have h4 := prepend (f := run_root_5_6) ok_root_5_6_4 h5
  have h3 := prepend (f := run_root_5_6) ok_root_5_6_3 h4
  have h2 := prepend (f := run_root_5_6) ok_root_5_6_2 h3
  have h1 := prepend (f := run_root_5_6) ok_root_5_6_1 h2
  have h0 := prepend (f := run_root_5_6) ok_root_5_6_0 h1
  exact h0

theorem ok_root_5_7 : run_root_5 T4_7 suffix4319 = some suffix4359 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([0, 0, 1, 0, 0, 0, 3001767056787206150, 1, 3361580011847947054, 1, 2910472888597353302, 1, 2803757704219202430, 1, 5, 3442749813165134630, 2713026219317663186, 3208167109263667998, 3316957561130872838, 2505500430889775894, 0, 0, 3518862839081080266, 4076895837370716766, 3760988864081146654, 5, 3460544266038678866, 5, 3316015928122021234, 5, 5, 5, 5, 3171421666500679298, 0, 1, 3325551017588355078, 3072980320678219790, 3716634272623235974, 3562988810142749606] ++ tail) = some tail from by
      intro tail
      rfl) suffix4359
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix4359 = some suffix4360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([3199854508064243718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4360
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix4360 = some suffix4360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4360
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix4360 = some suffix4360 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4360
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix4360 = some suffix4361 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([3098484590924200378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4361
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix3765 = some suffix4361 := by
  have h12 : allH [] run_root_5 suffix4361 = some suffix4361 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix4361 = some suffix4374 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2612096475681257954, 2486189175401879522, 5747038422645058, 1747404815200577818, 1549589660266158338, 0, 0, 2035634473690712546, 0, 0, 0, 2981390725508516530, 2675146372395522314] ++ tail) = some tail from by
      intro tail
      rfl) suffix4374
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix4374 = some suffix4387 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2368901614515915490, 1495203597155248210, 1022465635379914850, 986569792721914250, 58827660245035322, 6530728429356266, 698673668751173162, 383922445072369522, 5783259176633674, 329492848013763866, 1180206435403556370, 0, 2504009259823884802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4387
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4387 = some suffix4397 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([6134818394408498, 4802503394854850, 5800352333039882, 5584363008109002, 637765121407590414, 502401840782704646, 6864577440269222, 1245425453470162950, 1236347155076153350, 484025969395401326] ++ tail) = some tail from by
      intro tail
      rfl) suffix4397
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix4397 = some suffix4401 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2201159094262013958, 1768756536417910790, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4401
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4401 = some suffix4419 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([6494775432826046, 3436085165331472390, 3318649240729210886, 3799094585372266502, 0, 1, 0, 3995261404679501090, 3942049783388041654, 0, 3700105135577591814, 1, 3898246759166799878, 0, 3425209928132530182, 3941016877353924066, 0, 3073876697544340406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4419
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4419 = some suffix4450 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2255784018627541130, 0, 4025423817242517510, 0, 3890228443075100678, 1, 0, 0, 4609972112231026742, 4196117172393336838, 3799176251544822598, 9, 3772488606063927302, 4141238958005583878, 0, 4097099905555070982, 3790362763904770838, 4142153467716207390, 9, 1, 4024479713826717702, 4376477168807149574, 4358401300876558342, 4150642251533615654, 4267859081636651438, 0, 4607971233205819390, 0, 0, 3645737647246566706, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4450
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_3.v) T1_2 T2_3 L3 L4 L5 suffix0 = some suffix4450 := by
  have h12 : allH [] run_root suffix4450 = some suffix4450 := rfl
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


end MUB6Joint.Seed0Native.Slab02_03
