import MUB6Joint.FirstArithmetic.Parts.Slab00_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.r T4_8.l T5_8.l suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.r T4_8.l T5_8.r suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.r T4_8.l T5_8.r ([3771764695982105866] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.r T4_8.r T5_8.l suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.r T4_8.r T5_8.l ([2983222629543461986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.r T4_8.r T5_8.r suffix1003 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.r T4_8.r T5_8.r ([0, 3072393306024813294, 9, 17, 2694798073626232082, 3441651723191060298, 9, 3179828197787125922, 3379170596417003526, 4607452198570614910, 3198582803844842190, 3922641885341451370, 3082565321884787262, 4176226645614830682, 2838879069466461386, 3680185329355458266, 9, 3581220233360139634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_0 T2_8 T3_0 T4_8 T5_8 suffix33 = some suffix1021 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_8 T3_0 T4_8 T5_8 suffix34 = some suffix1021
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix58)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix56)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix51)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix55)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix56)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix56)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix57)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix180)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix65)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix144)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix180)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix180)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix206)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix194)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix185)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix204)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix205)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1001)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix217)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1002)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1001)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1003)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31

theorem ok_root_0_8_9 : run_root_0_8 T5_9 suffix1021 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_9 ([0, 3733488787447774222, 3048942533358317386, 4111793727745693322, 3431749996739954754, 0, 4607434739764329402, 4113238240347233854, 4446444710863079898, 3781124783172749786, 3951874725602937818, 4609196875062438402, 0, 17, 3905198190141599742, 3499382476811489278, 4372999788580031950, 17, 4607682018629217282, 4500513736323715062, 3825106137341021686, 3896543951838396414, 4608287098634562566, 4598181166196768318, 0, 4373000648843225674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_0_8_10 : run_root_0_8 T5_10 suffix1047 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_0_8_11 : run_root_0_8 T5_11 suffix1047 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix31 = some suffix1047 := by
  have h12 : allH [] run_root_0_8 suffix1047 = some suffix1047 := rfl
  have h11 := prepend (f := run_root_0_8) ok_root_0_8_11 h12
  have h10 := prepend (f := run_root_0_8) ok_root_0_8_10 h11
  have h9 := prepend (f := run_root_0_8) ok_root_0_8_9 h10
  have h8 := prepend (f := run_root_0_8) ok_root_0_8_8 h9
  have h7 := prepend (f := run_root_0_8) ok_root_0_8_7 h8
  have h6 := prepend (f := run_root_0_8) ok_root_0_8_6 h7
  have h5 := prepend (f := run_root_0_8) ok_root_0_8_5 h6
  have h4 := prepend (f := run_root_0_8) ok_root_0_8_4 h5
  have h3 := prepend (f := run_root_0_8) ok_root_0_8_3 h4
  have h2 := prepend (f := run_root_0_8) ok_root_0_8_2 h3
  have h1 := prepend (f := run_root_0_8) ok_root_0_8_1 h2
  have h0 := prepend (f := run_root_0_8) ok_root_0_8_0 h1
  exact h0

theorem ok_root_0_9 : run_root_0 T4_9 suffix1047 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([0, 0, 9, 2630284456498489970, 9, 2963462455677282658, 17, 2631766855827593506, 0, 17, 9, 17, 2955213120580466338, 5, 5, 2523434457676036218, 3153239029911132906, 9, 3333452525059504338, 0, 3706697577844972798, 3580367643662658034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix1069 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([0, 196199298694432330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1071 := by
  have h12 : allH [] run_root_0 suffix1071 = some suffix1071 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix1071 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 9, 1172431350068735998, 5832973607972430, 0, 0, 3308588823317048322, 13, 2848984167291890774, 13, 0, 3198300564364035650, 0, 3414385024770156506, 3053446753230399642, 17, 2458971722583927814, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix1089 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3243963929494284498, 3125503139905538594, 3517317907676723578, 13, 13, 3281822699822493702, 3889623931479855110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1096 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4095065093618316842, 4607336855350236890, 4210871725853480962, 3950093989717211306, 3933296146846341010, 4607776247658985514, 0, 4607733004871563386, 3273057006528172534, 3110721270362664966, 3979511721050451974, 1, 3080469190456449410, 3089476638018681266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix1110 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4609197099571958014, 4608837245795217742, 4545874154728976798, 3951539766855464002, 4609170779785262086, 0, 0, 4609047316990915658, 3371366798166323230, 4608943209790272150, 4086385079612338414, 3582456352846352390, 4072130654429508806, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix1124 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4087229298542915590, 1, 0, 5, 3591903621861601742, 4609427046428652374, 4555542353174237190, 4447877440109891590, 3217763496438187778, 3190346143207671650, 3099886428029448830, 3154004329787028442, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix1137 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3055413423874503534, 0, 1288026943097455718, 2524419882292868102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1142 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1145 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 4571791345515448834, 13, 4120799184807381522, 4607943322070567450, 4608057722634930722, 0, 0, 13, 4258215027336930674, 13, 13, 4033659568756917666, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 13, 21, 21, 13, 13, 13, 13, 0, 4141992250351101314, 13, 3584236389599274554, 13, 13, 13, 13, 0, 13, 13, 13, 13, 2692233392298845618, 4230955934834206922, 4222863529421096618, 13, 13, 0, 3638693001550480118, 3390731139128059730, 0, 0, 0, 4608440695532374426, 4609505313834281802, 4609048676970900774, 4607329007520877590, 0, 17, 4608269060292332178, 4608243628511415566, 4609294182167170078, 17, 4608172174629505954, 17, 4609188603544972526, 13, 4069873081586150542, 13, 21, 21, 17, 21, 4609400027265502146, 13, 4608942987061406806, 4608564261497383850, 9, 0, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 13, 3782157277169781458, 3701426735667530242, 21, 21, 0, 21, 21, 21, 21, 3674317177543600122, 3765005059911493218, 21, 21, 4542480445888636954, 4340814738264422762, 0, 4483351027535137186, 4322101050377324698, 4610243731014101818, 4611101135578077770, 4375343801440922258, 4232143407097534914, 4610252518709705750, 4611145141946743634, 13, 13, 3800074918810987354, 3701382755336391330, 13, 13, 3827061332328696802, 3719405950039280434, 21, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 13, 13, 4106522003321981906, 3926791434896698114, 0, 4386009064346933114, 21, 4296060217126533386, 4025853670846372338, 3575237985833462010, 3602875447631509506, 3710908924196428306, 3418228317873617178, 13, 3494789090992757066, 3719942511822174938, 3400213928037661170, 21, 21, 21, 21, 21, 21, 21, 21, 13, 3665925953907529890, 3792026631351769682, 3494789562969364850, 0, 4610793924314225750, 4566329511288773466, 4610723607394467038, 4214688418715671394, 4133886648327990446, 3981054532503043002, 4214925053517397310, 4062136918111403086, 21, 21, 21, 21, 21, 4548481696450461006, 4152314592326401002, 4610481277936876074, 3407984674987690538, 0, 13, 3391012613341693970, 3327856665089935842, 3265105655330294042, 13, 13, 13, 3157018997767662074, 3592830171425245890, 3363542415034567010, 3718477962578487914, 3493926901978163650, 4087913869150202666, 3701110076964334066, 4609795044840540866, 4421870735371860290, 4609910072100486130, 4610960621729528490, 3826678702517431082, 3584166020016081458, 4250390900742876270, 3692472313247287962, 0, 3557839924206663098, 3990070984571885538, 4079571480206121122, 0, 17, 17, 17, 17, 17, 17, 2814746985898112378, 3184041008527632410, 3265105638720329994, 2886804305149859834, 3494789082344192306, 17, 3355177759865182442, 17, 3291917672907805802, 4608970190352354694, 0, 4609444570760387570, 4609699331719682786, 4583441769773611818, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1381 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1359375670802641810, 0, 0, 3753301695550695426, 7260947650590882, 0, 0, 0, 4607741148767246306, 0, 4391014093397645618, 13, 4057748751336073738, 4509013629397805626, 4239017554072685226, 4580437904789182802, 13, 4445058078494976634, 4608224839661390394, 4454513036898859322, 13, 4409029195484564130, 4518341885703867026, 13, 13, 0, 13, 4068984677914716530, 3988861066666961114, 13, 13, 4276079891903777122, 4258936306728650850, 4159250184281950722, 13, 13, 0, 3228671921219369338, 0, 4192856662420527434, 0, 17, 0, 4608163249880042702, 4609179799096475078, 17, 4608713408892357482, 4609435168893070430, 4608880457450622030, 13, 4609145237192817694, 4608687123725692014, 4607548840900537358, 4608722539699145618, 4609312422741724254, 4608968761508580358, 4609355162243157094, 0, 0, 4285421342558391162, 4196286133925624514, 4610358097746296030, 4223642463841033082, 13, 13, 13, 21, 21, 4610428749623049162, 21, 21, 4610591503213984862, 13, 13, 4178570801392405582, 4016881019713715090, 13, 13, 13, 4502970713136822850, 4609901242083752754, 4601584295998397010, 4610463376253230074, 13, 3584086855413590602, 4412199430490614634, 3989428413945248362, 4609883143175920394, 4610960501579594338, 4610024473008552866, 4484578795273067178, 4610358149235891122, 4106593128897583786, 4610534697850682322, 5, 4069749937092979530, 3818230055361940154, 4610516169081769078, 4124694732146973482, 4114988243413699490, 13, 4610775782607510654, 4386290538442300370, 0, 3301134487303674410, 3683940335396026874, 3881510153954007322, 3701954716474104426, 3801033959849278034, 3665820641233214258, 3737746525795654298, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1495 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 3656681010254808634, 2687270482024551602, 0, 2399765422769804514, 2490487776453121386, 3409080766217318430, 3566846898276152054, 0, 0, 0, 3601846922965872646, 3584025789210480646, 3764371577554424374, 3709769847962112006, 13, 1, 3474914147214272026, 0, 0, 4095110356983084130, 3924983838756434806, 3451710054014760786, 0, 0, 1667848454463812818, 853145369490485558, 1847983308760151122, 0, 798732661198680398, 59558009608598046, 21, 1245037847971065862, 13, 448375444991898086, 6864618307236890, 694302006520576490, 5, 21, 501969836759316570, 2253897196598456910, 979695369207861254, 1983602234457068554, 1515878114078644282, 0, 2946562210349422770, 2892215678460795218, 2604798605905721962, 9, 9, 9, 4282964967008762114, 4256592353529165554, 0, 0, 0, 0, 6178557813855506, 1004715812356880322, 6565283761593098, 295298034356531982, 1749432697558534186, 1115312902658894826, 0, 9, 3886613290657708650, 0, 0, 0, 3020998041571170818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_8.v).add T3_11.v).add v.v) T1_0 T2_8 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix1565 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([178177456090389510, 7312399716919978, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix1568 = some suffix1568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1568
  | decide +kernel

theorem ok_root_11_3 : run_root_11 T4_3 suffix1568 = some suffix1569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1569
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix1569 = some suffix1587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_4 ([0, 3728809401446934970, 3791454747285104738, 3836403202704755378, 3926263668842122226, 3755197251696560610, 3592720220011129570, 3683078084823108202, 4287343930919429826, 4034746613500029114, 0, 3210403769328707570, 3575300578730210370, 3990184893286028714, 3435223067933428082, 3899559004575819962, 3476264774687197290, 3845736694920209770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1587
  | decide +kernel

theorem ok_root_11_5 : run_root_11 T4_5 suffix1587 = some suffix1603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([0, 3538866140718180106, 3444228975749556346, 13, 13, 4305348889737315426, 4125081759130322642, 4016186986258756062, 0, 3809671456233549862, 3638253195600532490, 13, 3593164422512543362, 3575062062972192554, 3593014888620640450, 4143307702068695430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1603
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix1603 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([3056308080279418154, 0, 3465675301441238050, 3563783138594462266, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

noncomputable def run_root_11_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_11.v).add T4_7.v).add v.v) T1_0 T2_8 T3_11 T4_7 v

theorem ok_root_11_7_0 : run_root_11_7 T5_0 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_1 : run_root_11_7 T5_1 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_2 : run_root_11_7 T5_2 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_3 : run_root_11_7 T5_3 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_4 : run_root_11_7 T5_4 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_5 : run_root_11_7 T5_5 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_6 : run_root_11_7 T5_6 suffix1608 = some suffix1608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1608
  | decide +kernel

theorem ok_root_11_7_7 : run_root_11_7 T5_7 suffix1608 = some suffix1611 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_7 ([0, 303979023363239942, 1159706516558974982] ++ tail) = some tail from by
      intro tail
      rfl) suffix1611
  | decide +kernel

theorem ok_root_11_7_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_7.l T5_8.l suffix1612 = some suffix1613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_7.l T5_8.l ([1163946391555272734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1613
  | decide +kernel

theorem ok_root_11_7_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_7.l T5_8.r suffix1613 = some suffix1614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_7.l T5_8.r ([2055201423485826022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1614
  | decide +kernel

theorem ok_root_11_7_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_7.r T5_8.l suffix1614 = some suffix1643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.l T4_7.r T5_8.l ([0, 916309706555240454, 1208498427265003526, 303495127504457734, 617819396722651206, 1434223371686785030, 1748991560231071750, 1051083470089170950, 1388031144724443142, 21, 5, 6353840110375970, 502426566240555014, 5, 6784617633337646, 411510354820985390, 1, 1722436627214036998, 1051541222858932230, 1343774121514061830, 2091757850122735622, 1560421270379380742, 1875233581080604678, 907751124147105894, 21, 6820732717723862, 1524717455580827654, 691648668988788742, 952505680457797638] ++ tail) = some tail from by
      intro tail
      rfl) suffix1643
  | decide +kernel

theorem ok_root_11_7_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_7.r T5_8.r suffix1643 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.l T4_7.r T5_8.r ([0, 2063676434030785358, 5, 1792581375652525138, 17, 5, 5, 2224785854994305734, 17, 5, 5, 1068543549487707890, 2405545186198289002, 5, 5, 1559325520049468826, 2693713577902078258, 2361393829728219414, 3162717606435878450, 2144425765758824862, 3153117044564096946, 2676680623413637126, 3464304686843032706, 2594802814538321926, 3616460057924859298, 1875611437427061726, 5, 1370786672194614586, 2667611686566181226, 2253922216045441662, 5, 0, 5, 5, 1649490872711983110, 3441074393940006922, 5, 5, 2181275500016168966, 3634895831934432530, 5, 5, 871554402404529234, 5, 5, 5, 1096105763505436082, 5, 2371244668621500422, 3582053293817295814, 2190564959588700166, 3590361895165834802, 2551397140865134598, 5, 2451913861611270150, 4157586608238883390, 5, 5, 1191662308942672270, 2794125471597983834, 5, 5, 1759062604883324934, 3145388332695942570, 3009629991160461386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_11_7_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_7.l T5_8.l suffix1708 = some suffix1709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_7.l T5_8.l ([1983847114613362694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1709
  | decide +kernel

theorem ok_root_11_7_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_7.l T5_8.r suffix1709 = some suffix1710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_7.l T5_8.r ([2667910162555073062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1710
  | decide +kernel

theorem ok_root_11_7_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_7.r T5_8.l suffix1710 = some suffix1724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_11.r T4_7.r T5_8.l ([0, 5, 1596009893891977222, 1946573791785553926, 2342960558480027654, 5, 655223421390016518, 1059913845574725782, 1766952083631419398, 2244554765301137414, 2020095436093075462, 1353589475341500422, 1686539102212960262, 2172892274041729030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1724
  | decide +kernel

theorem ok_root_11_7_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_7.r T5_8.r suffix1724 = some suffix1773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_11.r T4_7.r T5_8.r ([0, 5, 2621102176029503902, 17, 2963375318695178398, 5, 2054624224315700282, 5, 5, 2874952918618370054, 2865255638705352710, 3823563652343002014, 3027534303982784518, 5, 5, 0, 5, 5, 2451675774830759942, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2668490516621258758, 5, 2605123840681029638, 4067813116799348822, 1, 5, 2713253946032500742, 3815914565439115270, 5, 5, 2164307071786979334, 3271567935616840614, 5, 5, 2407457248037613574, 5, 3405739638260758146, 2883845021809635334, 3662417871205561522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1773
  | decide +kernel

theorem ok_root_11_7_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_7.l T5_8.l suffix1773 = some suffix1773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1773
  | decide +kernel

theorem ok_root_11_7_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_7.l T5_8.r suffix1773 = some suffix1774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_7.l T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1774
  | decide +kernel

theorem ok_root_11_7_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_7.r T5_8.l suffix1774 = some suffix1780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.l T4_7.r T5_8.l ([0, 5, 7003737381672386, 21, 836176318876873286, 7461571995259694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1780
  | decide +kernel

theorem ok_root_11_7_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_7.r T5_8.r suffix1780 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.l T4_7.r T5_8.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 565494808181733426, 2199826216875522722, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 5, 5, 5, 602349511133623578, 5, 5, 5, 1133694802072695614, 5, 5, 5, 5, 5, 5, 5, 5, 2478987460344412666, 440008474357659914, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_11_7_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_7.l T5_8.l suffix1823 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_11_7_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_7.l T5_8.r suffix1823 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_11_7_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_7.r T5_8.l suffix1823 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_11.r T4_7.r T5_8.l ([0, 349232736365442082, 5, 637947343987011846, 1461991142827307014, 7974812223739162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_11_7_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_7.r T5_8.r suffix1829 = some suffix1861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_11.r T4_7.r T5_8.r ([0, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1570446942935183822, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2875224461613725906, 2326242117644448574, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1861
  | decide +kernel

theorem ok_root_11_7_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_7.l T5_8.l suffix1861 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_7.l T5_8.l ([1848933373648850950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_11_7_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_7.l T5_8.r suffix1862 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_7.l T5_8.r ([2461185615832543534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_11_7_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_7.r T5_8.l suffix1863 = some suffix1872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.l T4_7.r T5_8.l ([0, 1, 13, 2172937383390740486, 1497951558098751494, 898964612994945030, 1, 1632927593142489094, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1872
  | decide +kernel

theorem ok_root_11_7_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_7.r T5_8.r suffix1872 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.l T4_7.r T5_8.r ([0, 2623165781058940934, 2532672254558826614, 9, 1, 2793950732434468870, 3563582361758430402, 2227323718776910262, 9, 1848810947934466830, 9, 2605660881500983302, 9, 2389207341493809158, 3082391418668447570, 9, 9, 2722975168446255110, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_11_7_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_7.l T5_8.l suffix1891 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_11_7_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_7.l T5_8.r suffix1891 = some suffix1891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1891
  | decide +kernel

theorem ok_root_11_7_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_7.r T5_8.l suffix1891 = some suffix1893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_11.r T4_7.r T5_8.l ([0, 2101213555632005126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1893
  | decide +kernel

theorem ok_root_11_7_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_7.r T5_8.r suffix1893 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_11.r T4_7.r T5_8.r ([0, 2929128570853769222, 4364699934079840358, 2857835566240190470, 0, 3681563160306429958, 2713412696328216582, 3924247916511170566, 1, 3672221838919168006, 1, 5, 2398617706765217798, 3627625371274309958, 5, 2551678298290868230, 3618653013452754950, 1, 3789500713599545350, 1, 1, 1, 3753999226212364294, 1, 3537790891143442438, 3564135660920550674, 2974594794068848646, 4149453632640643542, 2902977742627602438, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_11_7_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_7.l T5_8.l suffix1923 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_11_7_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_7.l T5_8.r suffix1923 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_11_7_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_7.r T5_8.l suffix1923 = some suffix1926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.l T4_7.r T5_8.l ([0, 7796711740724030, 368238343353053190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1926
  | decide +kernel

theorem ok_root_11_7_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_7.r T5_8.r suffix1926 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.l.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.l T4_7.r T5_8.r ([0, 1106384640609564378, 9, 2101714441274913574, 9, 0, 1561761306892038798, 5, 872886940947444470, 9, 1867944285899321654, 5, 1390686197201760502, 2677989942461658674, 413818124664567226, 9, 5, 891102670813656062, 2020929980170500042, 1161496038310146150, 9, 9, 1787038552341237766, 9, 9, 1107522052509659694, 9, 2704554753273190634, 746750656928282570, 9, 9, 2165122013540545238, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_11_7_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.r T4_7.l T5_8.l suffix1960 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_11_7_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.r T4_7.l T5_8.r suffix1960 = some suffix1960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1960
  | decide +kernel

theorem ok_root_11_7_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.r T4_7.r T5_8.l suffix1960 = some suffix1963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_11.r T4_7.r T5_8.l ([0, 1399267336463470598, 2020570124594098182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1963
  | decide +kernel

theorem ok_root_11_7_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.r T4_7.r T5_8.r suffix1963 = some suffix1978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_11.r.v).add T4_7.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_11.r T4_7.r T5_8.r ([0, 2209800652387774934, 3073875924449949586, 2777165566677274630, 3681905116002121026, 1444763923508098514, 2597021450925275490, 2111251945514595326, 3101608352363313154, 2678549465668268038, 9, 2948470182415388678, 3727363968859583454, 1940793784476365566, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1978
  | decide +kernel

theorem ok_root_11_7_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_11.v).add T4_7.v).add T5_8.v) T1_0 T2_8 T3_11 T4_7 T5_8 suffix1611 = some suffix1978 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_8 T3_11 T4_7 T5_8 suffix1612 = some suffix1978
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1861)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1773)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1708)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1614)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1613)
            · exact ok_root_11_7_8_b0
            · exact ok_root_11_7_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1643)
            · exact ok_root_11_7_8_b2
            · exact ok_root_11_7_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1710)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1709)
            · exact ok_root_11_7_8_b4
            · exact ok_root_11_7_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1724)
            · exact ok_root_11_7_8_b6
            · exact ok_root_11_7_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1774)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1773)
            · exact ok_root_11_7_8_b8
            · exact ok_root_11_7_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1780)
            · exact ok_root_11_7_8_b10
            · exact ok_root_11_7_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1823)
            · exact ok_root_11_7_8_b12
            · exact ok_root_11_7_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1829)
            · exact ok_root_11_7_8_b14
            · exact ok_root_11_7_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1923)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1891)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1862)
            · exact ok_root_11_7_8_b16
            · exact ok_root_11_7_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1872)
            · exact ok_root_11_7_8_b18
            · exact ok_root_11_7_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1891)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1891)
            · exact ok_root_11_7_8_b20
            · exact ok_root_11_7_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1893)
            · exact ok_root_11_7_8_b22
            · exact ok_root_11_7_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1960)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1923)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1923)
            · exact ok_root_11_7_8_b24
            · exact ok_root_11_7_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1926)
            · exact ok_root_11_7_8_b26
            · exact ok_root_11_7_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1960)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1960)
            · exact ok_root_11_7_8_b28
            · exact ok_root_11_7_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1963)
            · exact ok_root_11_7_8_b30
            · exact ok_root_11_7_8_b31

theorem ok_root_11_7_9 : run_root_11_7 T5_9 suffix1978 = some suffix1990 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_9 ([0, 2874504564772026530, 2837952614966843634, 3035829360478124250, 2622645689669638658, 2964909743702547050, 9, 2884030802234030210, 3055123504529922026, 9, 9, 3073788049418561914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1990
  | decide +kernel

theorem ok_root_11_7_10 : run_root_11_7 T5_10 suffix1990 = some suffix1991 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_10 ([3162141213234404034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1991
  | decide +kernel

theorem ok_root_11_7_11 : run_root_11_7 T5_11 suffix1991 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_7 T5_11 ([3798346486961609098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix1608 = some suffix1992 := by
  have h12 : allH [] run_root_11_7 suffix1992 = some suffix1992 := rfl
  have h11 := prepend (f := run_root_11_7) ok_root_11_7_11 h12
  have h10 := prepend (f := run_root_11_7) ok_root_11_7_10 h11
  have h9 := prepend (f := run_root_11_7) ok_root_11_7_9 h10
  have h8 := prepend (f := run_root_11_7) ok_root_11_7_8 h9
  have h7 := prepend (f := run_root_11_7) ok_root_11_7_7 h8
  have h6 := prepend (f := run_root_11_7) ok_root_11_7_6 h7
  have h5 := prepend (f := run_root_11_7) ok_root_11_7_5 h6
  have h4 := prepend (f := run_root_11_7) ok_root_11_7_4 h5
  have h3 := prepend (f := run_root_11_7) ok_root_11_7_3 h4
  have h2 := prepend (f := run_root_11_7) ok_root_11_7_2 h3
  have h1 := prepend (f := run_root_11_7) ok_root_11_7_1 h2
  have h0 := prepend (f := run_root_11_7) ok_root_11_7_0 h1
  exact h0

noncomputable def run_root_11_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_11.v).add T4_8.v).add v.v) T1_0 T2_8 T3_11 T4_8 v

theorem ok_root_11_8_0 : run_root_11_8 T5_0 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_1 : run_root_11_8 T5_1 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_2 : run_root_11_8 T5_2 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_3 : run_root_11_8 T5_3 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_4 : run_root_11_8 T5_4 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root_11_8_5 : run_root_11_8 T5_5 suffix1992 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_08
