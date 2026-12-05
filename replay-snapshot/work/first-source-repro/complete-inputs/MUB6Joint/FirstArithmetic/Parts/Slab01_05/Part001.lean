import MUB6Joint.FirstArithmetic.Parts.Slab01_05.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_1_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_11.r suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_4_1_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_11.l suffix933 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_11.l ([4609216818896064814] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_4_1_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_11.r suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_11.r ([4385302341075604746] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_4_1_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_1.v).add T5_11.v) T1_1 T2_5 T3_4 T4_1 T5_11 suffix478 = some suffix935 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_5 T3_4 T4_1 T5_11 suffix479 = some suffix935
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix930)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix692)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix481)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix481)
            · exact ok_root_4_1_11_b0
            · exact ok_root_4_1_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
            · exact ok_root_4_1_11_b2
            · exact ok_root_4_1_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix562)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix562)
            · exact ok_root_4_1_11_b4
            · exact ok_root_4_1_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix691)
            · exact ok_root_4_1_11_b6
            · exact ok_root_4_1_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix764)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix693)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix693)
            · exact ok_root_4_1_11_b8
            · exact ok_root_4_1_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix763)
            · exact ok_root_4_1_11_b10
            · exact ok_root_4_1_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix765)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix765)
            · exact ok_root_4_1_11_b12
            · exact ok_root_4_1_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix924)
            · exact ok_root_4_1_11_b14
            · exact ok_root_4_1_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix932)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix931)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix930)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix930)
            · exact ok_root_4_1_11_b16
            · exact ok_root_4_1_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix931)
            · exact ok_root_4_1_11_b18
            · exact ok_root_4_1_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix931)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix931)
            · exact ok_root_4_1_11_b20
            · exact ok_root_4_1_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix932)
            · exact ok_root_4_1_11_b22
            · exact ok_root_4_1_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix932)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix932)
            · exact ok_root_4_1_11_b24
            · exact ok_root_4_1_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
            · exact ok_root_4_1_11_b26
            · exact ok_root_4_1_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix933)
            · exact ok_root_4_1_11_b28
            · exact ok_root_4_1_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix934)
            · exact ok_root_4_1_11_b30
            · exact ok_root_4_1_11_b31

theorem ok_root_4_1 : run_root_4 T4_1 suffix66 = some suffix935 := by
  have h12 : allH [] run_root_4_1 suffix935 = some suffix935 := rfl
  have h11 := prepend (f := run_root_4_1) ok_root_4_1_11 h12
  have h10 := prepend (f := run_root_4_1) ok_root_4_1_10 h11
  have h9 := prepend (f := run_root_4_1) ok_root_4_1_9 h10
  have h8 := prepend (f := run_root_4_1) ok_root_4_1_8 h9
  have h7 := prepend (f := run_root_4_1) ok_root_4_1_7 h8
  have h6 := prepend (f := run_root_4_1) ok_root_4_1_6 h7
  have h5 := prepend (f := run_root_4_1) ok_root_4_1_5 h6
  have h4 := prepend (f := run_root_4_1) ok_root_4_1_4 h5
  have h3 := prepend (f := run_root_4_1) ok_root_4_1_3 h4
  have h2 := prepend (f := run_root_4_1) ok_root_4_1_2 h3
  have h1 := prepend (f := run_root_4_1) ok_root_4_1_1 h2
  have h0 := prepend (f := run_root_4_1) ok_root_4_1_0 h1
  exact h0

noncomputable def run_root_4_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_2.v).add v.v) T1_1 T2_5 T3_4 T4_2 v

theorem ok_root_4_2_0 : run_root_4_2 T5_0 suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_1 : run_root_4_2 T5_1 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_2 : run_root_4_2 T5_2 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_3 : run_root_4_2 T5_3 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_4 : run_root_4_2 T5_4 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_5 : run_root_4_2 T5_5 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_6 : run_root_4_2 T5_6 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_7 : run_root_4_2 T5_7 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_8 : run_root_4_2 T5_8 suffix936 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_4_2_9 : run_root_4_2 T5_9 suffix936 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_2 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_4_2_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_10.l suffix938 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_10.l ([2621102407411132410] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_4_2_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_10.r suffix939 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_10.r ([0, 17, 17, 0, 17, 17, 17, 3098482792394079302, 17, 17, 17, 17, 17, 17, 3404727626749094586, 17, 17, 17, 17, 17, 17, 17, 17, 4111792869913192610, 17, 3089476751435974170, 0, 17, 4282929278282205554, 17, 17, 3215577317990786770, 127, 17, 3895619787973388514, 17, 4607320563993159554, 17, 4607267521264584666, 3562354797949404218, 127, 3679447958831432986, 4345979887546042034, 17, 17, 3742497864758831250, 17, 17, 17, 17, 17, 4057749984293062354, 17, 17, 17, 3760511816198555498, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_4_2_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_10.l suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_4_2_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_10.r suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_10.r ([2936353058888493298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_4_2_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_2.l T5_10.l suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_2.l T5_10.l ([2377908131673969326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_4_2_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_2.l T5_10.r suffix1001 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_2.l T5_10.r ([0, 1828469187428058922, 0, 1927548066434583002, 2162086438018694098, 9, 2657130175251139514, 9, 9, 9, 9, 2161735418479568858, 2495001104061893210, 17, 2918339021989497362, 1103803571412444818, 1342951014060288226, 1666339678898144986, 1882889975818955026, 17, 2990397045599226266, 17, 17, 9, 9, 9, 9, 17, 2495000639736998058, 654406097961510722, 9, 2495002146746762022, 0, 2431951674833921338, 127, 2801246307252340218, 127, 1216262170189447934, 147, 1855491197886694382, 147, 2801247316075417974, 127, 3098484225745138446, 127, 1694162699244421182, 147, 2125848350517547014, 147, 17, 3260613134558742474, 17, 3404728004656285698, 2206771951733376202, 2476987495885342322, 2522023465853134202, 2792238971266672370, 3134513078950298642, 3607390502994920810, 17, 3697462134698141194, 2467981090537996726, 2873304576149119742, 2729189327591940854, 3107491185323861042, 2792239030680372258, 0, 17, 3526324730550577178, 17, 17, 2422944119290078442, 2747202579739133618, 17, 3188554896276580122, 3350685306644886554, 3931648842514982306, 4102785267569452602, 2657131673177731478, 3152526837732627190, 3535332230378304578, 17, 9, 3080468969218246466, 9, 17, 17, 17, 17, 3341677919102919938, 17, 1495942297113411590, 0, 510221773411787462, 294356588651095090, 734711261813858878, 897288710458754210, 6838592585942050, 9, 1, 708987087032270918, 1208081734330859526, 1113659885157523462, 1, 1, 9, 9, 9, 9, 1, 1666965180814008518, 1, 2107860092201296238, 1, 9, 0, 9, 1567779211838563570, 9, 9, 9, 1684952846668197894, 1765964485873344518, 2585073594550898894, 744690059653554182, 1388128258656944134, 9, 9, 2603088306726298270, 9, 9, 9, 2972382973180553226, 17, 3562354524148450538, 3571361225162196322, 2945643448115142990, 3197562877852836398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_4_2_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_2.r T5_10.l suffix1139 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_4_2_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_2.r T5_10.r suffix1139 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_2.r T5_10.r ([0, 17, 9, 3499302763726148946, 2801561859569832494, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_4_2_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_2.l T5_10.l suffix1145 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_4_2_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_2.l T5_10.r suffix1145 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_2.l T5_10.r ([0, 17, 4607531978968729146, 3850585379974648406, 0, 4490096174085739286, 4607804631889835386, 17, 4607698804097013250, 4093780064183586886, 4607673154342933238, 4111793900295459318, 4607549579812312074, 4553683430432305366, 4608271116228105102, 4608130104105096250, 3797562723382652934, 4608346346691154070, 4608148039796634062, 17, 4607285766218483186, 17, 3868599624133378878, 4490095779870639202, 17, 4436052266606953754, 21, 17, 4273976783096270854, 4607620627144356366, 4607514756368315102, 4607267744788034570, 4608469209221132646, 17, 17, 4481088529386488858, 17, 4607875473768014334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_4_2_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_2.r T5_10.l suffix1183 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_4_2_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_2.r T5_10.r suffix1183 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_2.r T5_10.r ([4327964957299995542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_4_2_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_2.l T5_10.l suffix1184 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_4_2_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_2.l T5_10.r suffix1184 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_2.l T5_10.r ([0, 3162212112788484102, 0, 2982235604969271302, 147, 3360062735637991430, 4391210393662312454, 1, 2478716248069894150, 1, 2856543327224197126, 1, 3591096116419620870, 5, 3914994374982594566, 1, 1, 3463276237809492206, 4111793995639456254, 3544340597327241774, 4111793549004858174, 1, 3198082838166183942, 1, 3571362337253171222, 1, 4121505010380206086, 1, 4445359297084780550, 1, 1, 0, 5, 4589174653561196966, 5, 2792969762726465542, 3378428321073876998, 4030851626045460486, 5, 1, 17, 4156829175944979490, 17, 1, 3724484170465903038, 3877606119667909350, 4607286187117834462, 1, 1713403108868968454, 2874873557159927814, 3843437978524311558, 4005250476650180614, 1, 1, 4472081777395572790, 4300944399001223574, 3324890996296441862, 3518153976407760902, 1, 4310840045980262406, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_4_2_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_2.r T5_10.l suffix1245 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_4_2_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_2.r T5_10.r suffix1245 = some suffix1250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_2.r T5_10.r ([0, 4481087396392906870, 3243772395901800454, 17, 3770047280177831942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1250
  | decide +kernel

theorem ok_root_4_2_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_2.l T5_10.l suffix1250 = some suffix1250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1250
  | decide +kernel

theorem ok_root_4_2_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_2.l T5_10.r suffix1250 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_2.l T5_10.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_4_2_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_2.r T5_10.l suffix1251 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_4_2_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_2.r T5_10.r suffix1251 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_2.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_4_2_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_2.l T5_10.l suffix1251 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_4_2_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_2.l T5_10.r suffix1251 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_2.l T5_10.r ([3616397771157775562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_4_2_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_2.r T5_10.l suffix1252 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_4_2_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_2.r T5_10.r suffix1252 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_2.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_4_2_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_2.l T5_10.l suffix1252 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_4_2_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_2.l T5_10.r suffix1252 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_2.l T5_10.r ([4436052404607640494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_4_2_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_2.r T5_10.l suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_4_2_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_2.r T5_10.r suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_2.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_4_2_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_2.l T5_10.l suffix1253 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_2.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_4_2_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_2.l T5_10.r suffix1253 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_2.l T5_10.r ([4058673686249938950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_4_2_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_10.l suffix1254 = some suffix1254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1254
  | decide +kernel

theorem ok_root_4_2_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_10.r suffix1254 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_2.r T5_10.r ([4013584449851293702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_4_2_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_2.v).add T5_10.v) T1_1 T2_5 T3_4 T4_2 T5_10 suffix937 = some suffix1255 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_5 T3_4 T4_2 T5_10 suffix938 = some suffix1255
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1250)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1145)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1000)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix999)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix939)
            · exact ok_root_4_2_10_b0
            · exact ok_root_4_2_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix999)
            · exact ok_root_4_2_10_b2
            · exact ok_root_4_2_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1139)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1001)
            · exact ok_root_4_2_10_b4
            · exact ok_root_4_2_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1139)
            · exact ok_root_4_2_10_b6
            · exact ok_root_4_2_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1184)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1183)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1145)
            · exact ok_root_4_2_10_b8
            · exact ok_root_4_2_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1183)
            · exact ok_root_4_2_10_b10
            · exact ok_root_4_2_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1245)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1184)
            · exact ok_root_4_2_10_b12
            · exact ok_root_4_2_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1245)
            · exact ok_root_4_2_10_b14
            · exact ok_root_4_2_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1250)
            · exact ok_root_4_2_10_b16
            · exact ok_root_4_2_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
            · exact ok_root_4_2_10_b18
            · exact ok_root_4_2_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1251)
            · exact ok_root_4_2_10_b20
            · exact ok_root_4_2_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
            · exact ok_root_4_2_10_b22
            · exact ok_root_4_2_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1253)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1253)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1252)
            · exact ok_root_4_2_10_b24
            · exact ok_root_4_2_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1253)
            · exact ok_root_4_2_10_b26
            · exact ok_root_4_2_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1254)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1253)
            · exact ok_root_4_2_10_b28
            · exact ok_root_4_2_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1254)
            · exact ok_root_4_2_10_b30
            · exact ok_root_4_2_10_b31

theorem ok_root_4_2_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_11.l suffix1256 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_11.l ([0, 4607205197622324278, 4138813184936193326, 4120798296751025090, 4607829985852680594, 4607662405095860626, 0, 4607609920821152530, 4608207574042954754, 4607548184995031786, 4608101892111469506, 127, 4608198555013852406, 4607266641734855482, 4608040105063984254, 4607979609510906162, 4608476086271961706, 4607882667921647954, 21, 127, 4608572731793640066, 4607768336101943514, 4608396646825339514, 17, 21, 17, 4318957912796252762, 4607636189544963050, 4318957706554239554, 4607565657542036402, 21, 21, 17, 21, 4607329128970799242, 4607970646634834442, 4607267315818473650, 4607873709248358930, 4609064823737076266, 4607609337016797418, 13, 21, 4607320384626984962, 4608353165204883738, 4598180754493704186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_4_2_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_11.r suffix1301 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_2.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_4_2_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_11.l suffix1301 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_11.l ([3779518451382143202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_4_2_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_11.r suffix1302 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_2.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_2.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_4_2_11_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.l suffix1303 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.l ([0, 2468805462968212910, 2748621761720360606, 2945729214315830718, 9, 1830407021472521582, 9, 9, 2963840610366537014, 3333904531451813622, 3490295088457547054, 3851312163579092798, 1667715120765557578, 2073592381961149774, 2180636857036766058, 2550472062783479222, 3440756321476377570, 3761021308163333558, 3589374842598554482, 4183901812543495694, 2432671834387716786, 2703348936856312942, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_4_2_11_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.r suffix1327 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.r ([3065060349066616046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_4_2_11_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.l suffix1328 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.l ([3035932431000226578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_4_2_11_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.r suffix1329 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.r ([3199596436896631610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_4_2_11_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.l suffix1330 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.l ([1006741412215650698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_4_2_11_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.r suffix1331 = some suffix1332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.r ([1678691562239826690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1332
  | decide +kernel

theorem ok_root_4_2_11_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.r T5_11.l.l suffix1332 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.r T5_11.l.l ([1641018162400446730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_4_2_11_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.r T5_11.l.r suffix1333 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.l T3_4.r.r T4_2.l.r T5_11.l.r ([2092432518133070538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_4_2_11_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.l T5_11.l.l suffix1334 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.l T5_11.l.l ([0, 127, 151, 127, 4256856031613742358, 147, 139, 147, 415, 127, 151, 127, 151, 147, 139, 147, 147, 3832569531554839026, 4607363460014218486, 3913634041178761698, 4607292884877360238, 2846704044612458730, 3279585208441043850, 3242606974542580010, 3643962928094739378, 127, 407, 4345979656489297874, 4607768139388160498, 147, 407, 147, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_4_2_11_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.l T5_11.l.r suffix1367 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.l T5_11.l.r ([0, 3897654378588831174, 3915413690317294846, 2974997332656922070, 3200484841955049014, 3307832361492127142, 13, 4285192644223724522, 4015266937625988142, 4203846376021830522, 13, 139, 3547420342270729334, 151, 13, 4608251237983346214, 4554067218891644270, 3415427047772658878, 3968867720623037902, 4608581391302384522, 21, 4608405297643604842, 13, 4437743553141021698, 4195164633029541086, 4518473828527594458, 4095821558345030726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_4_2_11_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.r T5_11.l.l suffix1394 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.r T5_11.l.l ([0, 4219877935187651226, 4274764876827094070, 4373000124790647378, 13, 155, 3698400882381106318, 3769518118940977538, 13, 4607451479679789066, 4608286352467913298, 4607468900050462794, 13, 143, 151, 4400021963157603970, 4257023157000653178, 4012712992303671754, 4607283942537825258, 17, 13, 3490295805440903458, 4084901802758994898, 9, 4345978364647205762, 4382008178555086866, 4607697590205319650, 4445058341351499842, 13, 3904627030903211722, 4607433639479159162, 4066756290895103786, 4607451076803504482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_4_2_11_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.r T5_11.l.r suffix1427 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.l T4_2.l.r T5_11.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4121783227743034670, 13, 13, 13, 4419236306841914194, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_4_2_11_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.l T5_11.l.l suffix1444 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.l T5_11.l.l ([0, 147, 139, 147, 415, 7304278835226138, 16904540301564050, 9, 511776719461013698, 147, 139, 147, 147, 7691701688336958, 8539695961896146, 7278217066815830, 1706751374048763910, 1757673502838331290, 2064401289521035754, 9, 2415285866903099930, 9, 9, 9, 9, 147, 407, 147, 407, 934289724864086718, 1254598571798779290, 1325662692657521470, 1623435932089521666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_4_2_11_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.l T5_11.l.r suffix1477 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.l T5_11.l.r ([0, 1768578879531785262, 5, 2110526313256197430, 2534154510767496694, 746724297912883898, 5, 890588342431800154, 1543737251467369606, 139, 2724136908119612582, 139, 2930699872665959470, 702558985798138002, 1553597757158071034, 828553501255751978, 1760683496902237130, 5, 2740054401669405750, 5, 5, 9, 5, 2956807927391853106, 5, 3474254949024561914, 3573914175589588126, 1750459744218257562, 5, 2011307444973770994, 2425998541408181010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_4_2_11_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.r T5_11.l.l suffix1508 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.r T5_11.l.l ([0, 155, 155, 2594615955696732146, 2955522912277531346, 9, 9, 9, 9, 147, 155, 3188800766721450822, 2249024654887925262, 655136341186748806, 415, 1523670722342756870, 1659586126361035898, 9, 9, 9, 9, 3008622516376495282, 415, 3463274456894506330, 4013055426623481890, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_4_2_11_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.r T5_11.l.r suffix1537 = some suffix1566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.r.r.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.l T2_5.l.r T3_4.r.r T4_2.l.r T5_11.l.r ([0, 2668453156438302030, 13, 13, 1435030873753140074, 1858781856099474782, 9, 9, 415, 13, 13, 13, 1579871172567882090, 2237466588037503914, 2389784133377321346, 13, 3153989296575552614, 13, 9, 9, 9, 3915123420568238882, 3645619925680798714, 4013982709609302682, 13, 2452202364942727466, 2840056315647106002, 9, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1566
  | decide +kernel

theorem ok_root_4_2_11_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.l suffix1566 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.l ([3670457752415001114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_4_2_11_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.r suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.l.v).add T5_11.l.r.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_4_2_11_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.l suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_4_2_11_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.r suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.l.v).add T4_2.l.r.v).add T5_11.l.r.v) T1_1.l.r T2_5.l.l T3_4.r.l T4_2.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_4_2_11_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.l suffix1567 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.r.r.v).add T4_2.l.l.v).add T5_11.l.l.v) T1_1.l.r T2_5.l.l T3_4.r.r T4_2.l.l T5_11.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_05
