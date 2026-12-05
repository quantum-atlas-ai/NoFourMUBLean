import MUB6Joint.FirstArithmetic.Parts.Slab09_04.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_10_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_10.r T5_2.l suffix904 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_2_10_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_10.r T5_2.r suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_10.r T5_2.r ([4057749931080469290] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_2_10_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_10.l T5_2.l suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_10.l T5_2.l ([4608319409056287546] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_2_10_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_10.l T5_2.r suffix906 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_10.l T5_2.r ([0, 4391017317221796498, 3598383748689029410, 4391017067212712922, 3607390861587565026, 21, 3724484289290012826, 4463074232299334274, 3733491393711778138, 21, 4102786794585286906, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_2_10_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_10.r T5_2.l suffix918 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_10.r T5_2.l ([4410345545099750130] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_2_10_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_10.r T5_2.r suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_10.r T5_2.r ([4589482849990306506] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_2_10_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_2.v).add T4_10.v).add T5_2.v) T1_9 T2_4 T3_2 T4_10 T5_2 suffix477 = some suffix920 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_4 T3_2 T4_10 T5_2 suffix478 = some suffix920
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix654)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix635)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix634)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix485)
            · exact ok_root_2_10_2_b0
            · exact ok_root_2_10_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix634)
            · exact ok_root_2_10_2_b2
            · exact ok_root_2_10_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix653)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix638)
            · exact ok_root_2_10_2_b4
            · exact ok_root_2_10_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix653)
            · exact ok_root_2_10_2_b6
            · exact ok_root_2_10_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix831)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix821)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix666)
            · exact ok_root_2_10_2_b8
            · exact ok_root_2_10_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix822)
            · exact ok_root_2_10_2_b10
            · exact ok_root_2_10_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix873)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix840)
            · exact ok_root_2_10_2_b12
            · exact ok_root_2_10_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix874)
            · exact ok_root_2_10_2_b14
            · exact ok_root_2_10_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
            · exact ok_root_2_10_2_b16
            · exact ok_root_2_10_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
            · exact ok_root_2_10_2_b18
            · exact ok_root_2_10_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
            · exact ok_root_2_10_2_b20
            · exact ok_root_2_10_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
            · exact ok_root_2_10_2_b22
            · exact ok_root_2_10_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix890)
            · exact ok_root_2_10_2_b24
            · exact ok_root_2_10_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
            · exact ok_root_2_10_2_b26
            · exact ok_root_2_10_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix918)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_2_10_2_b28
            · exact ok_root_2_10_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix919)
            · exact ok_root_2_10_2_b30
            · exact ok_root_2_10_2_b31

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix920 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([0, 0, 2134714295071545810, 2585074377669220682, 2720181838834198754, 17, 2702167354140318114, 2990397940745275514, 2882311609893505034, 2990397888857717066, 2882311583914047650, 17, 2927347511736412402, 17, 2918340277820115338, 2386915822908037090, 3188556079054187050, 0, 3287635661840902170, 9, 3188556401491085474, 9, 9, 0, 17, 17, 17, 3206570486828746762, 17, 3197563227192928458, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2900325849849784250, 0, 3224584755889723794, 17, 17, 0, 3431750605376202666, 3206570654198343570, 3440757761341683834, 3206570645415520298, 3724484756909246234, 9, 3517318835280398162, 3508311575627794466, 3778527733277046698, 3350685769234401330, 17, 3350685743171135706, 17, 9, 17, 17, 17, 17, 3670441316907255674, 3679448490069370938, 3179548983528646634, 3931649854151584242, 3359692908250548434, 2846282525388179866, 3242599000530635074, 17, 3490296859491756474, 3652426643469420834, 3188556019608135810, 3958671340355725770, 3431750356293142778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix1006 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([618426908983276814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_5 : run_root_2_10 T5_5 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix1007 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix476 = some suffix1007 := by
  have h12 : allH [] run_root_2_10 suffix1007 = some suffix1007 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix1007 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix103 = some suffix1009 := by
  have h12 : allH [] run_root_2 suffix1009 = some suffix1009 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix1009 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1697274387082578090, 2882413755628071738, 3404727223559694266, 17, 4499525468325085190, 3751505460109940690, 4186125388513013766, 3753110935384888986, 4240863285949240246, 0, 0, 3544330566457379438, 0, 4545990610990573946, 4572251655946529026, 9, 9, 4608034136691804466, 9, 0, 4409031732111296682, 9, 4345981131329087738, 9, 2386904495680343774, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1036 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1562745932528946146, 0, 1914027720360708362, 9, 711566277056965058, 0, 8899431078308902, 8328362945235974, 17, 9, 819652367168613018, 648445761401252522, 17, 9, 17, 1364588411061339954, 0, 9, 9, 8704702689078010, 0, 0, 21, 21, 8599985653357442, 576457245012592962, 243191666653239234, 0, 213281556217618430, 234185050730084138, 6505615462534998, 2688515215084267682, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_4.v).add T3_5.v).add v.v) T1_9 T2_4 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix1070 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([1522214232576964626, 0, 2076158088755619410, 900717934640392314, 0, 792632084095015314, 369294718747011434, 8829595605617306, 8135369465752074, 738361637786359370, 45034946607560858, 8188799696906146, 17, 1319553290960136026, 17, 351279173951957090, 17, 1382604197829338226, 17, 387308620470707514, 8777518741751770, 216172694822711766, 2031121791818310714, 17, 0, 17, 17, 17, 1292530860367111866, 17, 17, 17, 1283524185873826790, 17, 17, 17, 17, 17, 0, 17, 423336871128090242, 0, 0, 7208299999758810, 457436416991790866, 620633876769855442, 377563493570159574, 1254371239912281226, 0, 13, 998831544956772662, 0, 1463228433574229530, 1175438631476478342, 1914028218838286638, 531423858799519114, 0, 1580208522658938886] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

noncomputable def run_root_5_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_5.v).add T4_1.v).add v.v) T1_9 T2_4 T3_5 T4_1 v

theorem ok_root_5_1_0 : run_root_5_1 T5_0 suffix1128 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_5_1_1 : run_root_5_1 T5_1 suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_1 ([2183924769018477950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_5_1_2 : run_root_5_1 T5_2 suffix1129 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_2 ([0, 8389276263672090, 0, 21, 7567571132066370, 21, 21, 7568048409766042, 21, 8978115709749794, 8380668160100698, 21, 21, 63048301382477810, 0, 21, 8047215681268250, 21, 21, 216171195795052634, 8443465722529746, 21, 21, 17, 8812071871301842, 21, 8459773186066898, 17, 351279510581364170, 17, 8873559587276610, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 17, 17, 21, 21, 21, 21, 21, 21, 21, 21, 0, 7744658151986730, 21, 387308093598135634, 8628278736028526, 7967983349409218, 630187124607954950, 8338205918241302, 21, 21, 0, 21, 468371451408746306, 0, 17, 576458073412913090, 306241096016103882, 8775375856507138, 17, 540429912744879306, 17, 8723269849728594, 17, 1400616427180746346, 882701890674210690, 17, 17, 819652127745852610, 9005104248924450, 21, 17, 17, 21, 17, 17, 17, 8132566665165106, 0, 17, 729581733445255566, 8882313067021046, 1328173778359164934, 17, 900717600129499566, 17, 21, 17, 17, 0, 21, 8389833695971082, 21, 8240592625157522, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_5_1_3 : run_root_5_1 T5_3 suffix1235 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_3 ([0, 0, 6776596684589570, 21, 6724276030031874, 528157005067347890, 21, 5541467907860562, 7655771604203730, 159600516744083586, 7233121853462882, 6283972308515098, 0, 7128860842256890, 609564844834724210, 21, 5976941734951586, 196517909757740874, 979071121186318130, 7260674285652098, 465572802836727842, 7761972974979186, 681939097718618130, 7559006229768594, 6328638966143346, 152277959693075578, 1132527759800403258, 7889328548365970, 465942238484026930, 21, 21, 21, 21, 21, 21, 7708930296261226, 6891691771624058, 21, 21, 7959963060119666, 349323636830201890, 21, 21, 393796683616802146, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6557106609280930, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6275580579600034, 21, 21, 21, 5897614959965794, 0, 21, 21, 21, 21, 21, 6064243156698810, 0, 304050147994264986, 13, 6583547894687426, 330007418419766874, 997789209002533750, 403076563812631650, 780675244756010090, 52798546707038766, 781282174294442718, 7286874375062714, 51443948348949438, 872462466969632774, 1200380823042302102, 70610635886199038, 601164578308833678, 21, 7823529892423226, 21, 21, 21, 21, 6108687729935350, 0, 21, 21, 348171350971712810, 21, 6328272009733482, 21, 21, 6504709731492478, 21, 21, 21, 6126013711754522, 0, 117091717722601122, 8160430559746090, 8979768434643478, 548132716244103558, 8090698141414690, 7242798138848206, 1364588136167437634, 621493605516662346, 1283523953569296790, 504400754664723054, 836788316249518518, 8724161227847882, 21, 8575023567382154, 21, 21, 675538287027266802, 8899723254797770, 8566089671431402, 7933471355802182, 0, 21, 7654931170514642, 6951965057193434, 8661301903291506, 21, 21, 21, 7180869835240602, 0, 756041003699781638, 1133433345786470406, 8223314500493670, 142474439873196038, 1, 1, 791629936692764678, 1052183637827076102, 1, 891341557430505478, 1201338320764006406, 8628234604635110, 8180226121949918, 21, 7638682855933146, 8936708474978334, 8232411248886542, 7815017561383446, 684545925085512230, 8917822833844998, 8566541393424846, 189097469612113926, 503742727614922758, 295842739960238086, 0, 7725841474561066, 7058012572586726, 21, 7959578371760270, 286475073302224902, 8750045054111870, 413208274674593798, 1, 21, 21, 21, 21, 21, 21, 8011937056248850, 21, 8161896275362110, 7154804148384302, 7321706249496282, 21, 21, 8381234953471650, 21, 8100001115538698, 21, 7444752684090762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_5_1_4 : run_root_5_1 T5_4 suffix1432 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_5 : run_root_5_1 T5_5 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_6 : run_root_5_1 T5_6 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_7 : run_root_5_1 T5_7 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_8 : run_root_5_1 T5_8 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_9 : run_root_5_1 T5_9 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_10 : run_root_5_1 T5_10 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1_11 : run_root_5_1 T5_11 suffix1433 = some suffix1433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1433
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix1128 = some suffix1433 := by
  have h12 : allH [] run_root_5_1 suffix1433 = some suffix1433 := rfl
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

theorem ok_root_5_2 : run_root_5 T4_2 suffix1433 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([0, 0, 21, 6178712910095762, 21, 7312553934869714, 6969923044742078, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix1442 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix1442 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix1442 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix1442 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix1442 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix1442 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([1894716261295177734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix1443 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix1443 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix1443 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix1070 = some suffix1444 := by
  have h12 : allH [] run_root_5 suffix1444 = some suffix1444 := rfl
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

theorem ok_root_6 : run_root T3_6 suffix1444 = some suffix1472 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 440178484406382894, 944901780219699206, 0, 160251620001538318, 141463165331915078, 6785909855216462, 6205505297638166, 899509542120308742, 971224079940698118, 34660393421807622, 205383797316825094, 21, 6618380121892314, 8038768320234182, 21, 7348206441341970, 0, 0, 6205487937438670, 7005519935009134, 21, 21, 959697727836775106, 6372673708868158, 7813845765358270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1472
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1472 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2218404896724488486, 2506696424503619590, 2596856678025113606, 1668763130930028550, 1867203710347894790, 654882318961549550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1478 = some suffix1483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([420703316634829822, 1280661683187450838, 492268939348943598, 220729132527265698, 1131771298446098926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1483
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1483 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([653830129962698442, 4996017516783354, 1121404338718140202, 1702368298787654266, 770124005266122810, 2757736468200822650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1489 = some suffix1497 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([17, 1783432937008859954, 3019700826170057062, 2497626866477056006, 0, 2533734905943233398, 2956932781529109922, 2209678016353670954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1497
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1497 = some suffix1526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 1630310145507355774, 17, 17, 2795039959556055046, 2300027158729859078, 0, 2029656868112831126, 2146768196639199830, 2173947806250746078, 2300057417679778046, 2669273594060320774, 0, 0, 0, 1597619416248611866, 5, 1687871617034162750, 1958096382179127966, 675107582628664302, 1453869471637706122, 2246353335588540574, 2498414142797386198, 1589109668284732190, 5, 0, 8240846739900202, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1526
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_4.v) T1_9 T2_4 L3 L4 L5 suffix0 = some suffix1526 := by
  have h12 : allH [] run_root suffix1526 = some suffix1526 := rfl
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


end MUB6Joint.Seed0Native.Slab09_04
