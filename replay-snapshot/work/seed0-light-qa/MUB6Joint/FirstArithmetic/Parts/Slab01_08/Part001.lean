import MUB6Joint.FirstArithmetic.Parts.Slab01_08.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_0_0_5 : run_root_0_0 T5_5 suffix916 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_5 ([0, 673510705199711434, 7355994252347018, 9, 21, 1795408243260833798, 0, 367583367226597382, 21, 430923625107014566, 21, 1, 1088686500351102982, 1142813406120181766, 251795459119783942, 1471760089744450054, 621010390773096990] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_6 : run_root_0_0 T5_6 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_7 : run_root_0_0 T5_7 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_8 : run_root_0_0 T5_8 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_9 : run_root_0_0 T5_9 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_10 : run_root_0_0 T5_10 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0_11 : run_root_0_0 T5_11 suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix933 := by
  have h12 : allH [] run_root_0_0 suffix933 = some suffix933 := rfl
  have h11 := prepend (f := run_root_0_0) ok_root_0_0_11 h12
  have h10 := prepend (f := run_root_0_0) ok_root_0_0_10 h11
  have h9 := prepend (f := run_root_0_0) ok_root_0_0_9 h10
  have h8 := prepend (f := run_root_0_0) ok_root_0_0_8 h9
  have h7 := prepend (f := run_root_0_0) ok_root_0_0_7 h8
  have h6 := prepend (f := run_root_0_0) ok_root_0_0_6 h7
  have h5 := prepend (f := run_root_0_0) ok_root_0_0_5 h6
  have h4 := prepend (f := run_root_0_0) ok_root_0_0_4 h5
  have h3 := prepend (f := run_root_0_0) ok_root_0_0_3 h4
  have h2 := prepend (f := run_root_0_0) ok_root_0_0_2 h3
  have h1 := prepend (f := run_root_0_0) ok_root_0_0_1 h2
  have h0 := prepend (f := run_root_0_0) ok_root_0_0_0 h1
  exact h0

theorem ok_root_0_1 : run_root_0 T4_1 suffix933 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([0, 0, 187833824860475390, 21, 0, 1238135141824835110, 2174496999433955994, 0, 8925664114494346, 21, 17, 1436399559582644202, 477379645642044174, 17, 17, 522414304253421506, 0, 8178136134144790] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix951 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix951 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([3417064221083429162, 4610776555013373374] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix953 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([3719530090244392922] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix954 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix954 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix956 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([0, 0, 0, 3263054557353816070, 4167706233278566982, 0, 0, 3200355730286444550, 0, 4465682188132319238, 4609296793754788222, 21, 21, 4331852582519665382, 0, 2831662148053770246, 2056960051668377606, 3652417014662664482, 1, 2831314891919597574, 2796732625997644770, 2390713378489851910, 0, 4484623560248438790, 4078257557081966426, 4611160233896649330, 4222030178565605618, 4222751030312001542, 21, 3755997876040118830, 3691387175304190050, 231, 3745175687861258778, 3998910799282548742, 4294763701672609722, 4610457615507914950, 4285283201315620826, 4044229880099873390, 3826381588009199882, 3836509637711642630, 4385012118591284810, 3209757500024954886, 4610455275888304542, 4611288184361550662, 2319004957363298310, 0, 3501833697722929158, 4609112162412221650, 5, 5, 3361931060850294790, 4608803600075997438, 3510013725744763262, 4364945545404355714, 0, 1876737555199537158, 3634209854094053798, 5, 5, 2146733123459104774, 2831104404685742086, 5, 2830691955451629742, 1116310340084142342, 1652819271828648278, 5, 5, 1561893577499975686, 227, 1507441930715083326, 2002838035754029742, 5, 5, 2921247006247886854, 5, 2184165455315341358, 5, 2462622547394756614, 5, 0, 227, 4509733502099499842, 5, 4401106869091835238, 219, 4608829839965341730, 3960295024524006698, 4608219297905973834, 227, 231, 227, 227, 219, 219, 227, 227, 4348590045637121082, 4582090494012357098, 5, 5, 4456684589230739462, 21, 5, 5, 3782301102737725010, 3997211137657670474, 5, 5, 4313936149775036422, 4609796988837881954, 5, 4609191029558573850, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3626746682126900518, 5, 5, 5, 5, 5, 5, 5, 5, 0, 1, 2848977610382213126, 2236506169412993030, 2866684781885759494, 2875656306941485062, 1903889771367809030, 2435296634245128198, 1759572754557157590, 2299925441924956310, 2579182909078904838, 1993671647757664262, 2497907465373179910, 5, 2597373890671861766, 2534183386093670406, 2633051016187781126, 0, 4024012397606952966, 4527633803896287238, 21, 21, 3897392879820857350, 4610811505210135250, 4609531942808463010, 227, 231, 3511277926566748166, 21, 3672959492969914374, 4608881338003645834, 21, 4194886593892929542, 3673716316551815174, 21, 4015656651117146118, 4609216765720778522, 3565049684795457542, 3055791582318957642, 0, 3707662429002405074, 4607621448075491618, 5, 5, 4310832286687170566, 5, 5, 227, 227, 5, 5, 3546120914507190902, 4608086305758091218, 3090871028147033618, 4031283348050549194, 5, 21, 21, 5, 5, 5, 5, 3843737297405153286, 21, 5, 5, 3183102417336013534, 3961991754349025122, 5, 5, 3425966420256411654, 4610395194050146926, 5, 3681915160303244978, 4493211964689465350, 3492860090188279814, 0, 3509872490041139246, 3353265681299406854, 4609382137183600934, 3217656796555465326, 4329341761807283242, 4591386769949200862, 3574461907236558498, 4394098924323869126, 0, 0, 3889264633686633042, 21, 0, 4608724638834403970, 4339281883802066270, 9, 3906461795585367622, 4609198133863762442, 4608442289256340534, 4285775619314777026, 5, 4330099082228931146, 0, 4608129427599042722, 3898720735811607178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix1191 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([1939344211367432510, 0, 5, 0, 5, 5, 5, 5, 5, 3433688892719519170, 0, 3037117399590917434, 3725486299340117810, 9, 3635352330415625562, 5, 3307078006605879674, 3501656302604523370, 0, 4355340909861149618, 3914878662888921562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix1212 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([3063884013090380194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix1213 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([0, 0, 5, 5, 9, 5, 5, 5, 2911219911319623298, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1223 := by
  have h12 : allH [] run_root_0 suffix1223 = some suffix1223 := rfl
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

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_1.v).add v.v) T1_1 T2_8 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_1.v).add T4_0.v).add v.v) T1_1 T2_8 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix1223 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix1223 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix1223 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_1_0_3 : run_root_1_0 T5_3 suffix1223 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_1_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.l T4_0.l T5_4.l suffix1225 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.l T4_0.l T5_4.l ([3910021686481079814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_1_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.l T4_0.l T5_4.r suffix1226 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.l T4_0.l T5_4.r ([0, 9, 9, 2297695503494453850, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_1_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.l T4_0.r T5_4.l suffix1235 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.l T4_0.r T5_4.l ([0, 1766827945895235582, 1, 1, 0, 1, 2829365420375416718, 1, 1, 13, 1, 13, 1, 3244043790561927166, 3045595437038837510, 1, 2632020459575066622, 3841944401794785278, 1, 3360943170686930942, 2829950506212793934, 1, 2533266697641680894, 13, 13, 1, 0, 1, 1, 1, 1, 2137424883826855934, 1, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_1_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.l T4_0.r T5_4.r suffix1279 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.l T4_0.r T5_4.r ([0, 1023497110430371246, 9, 6597842103979918, 21, 2251962549944225206, 9, 1802776864548162910, 1132383701138771150, 9, 0, 2396950101760556246, 9, 1739894575742763006, 1104879190136671106, 9, 9, 2900938292869730270, 2297342470068653062, 9, 9, 1785414305601036278, 9, 9, 9, 13, 9, 2631119724557392998, 2162833994256578826, 423, 427, 3423022380095487198, 9, 3234257441660342086, 451, 2523547784565497062, 9, 2046763924296048422, 1407183151914392578, 9, 9, 3009706381101612998, 2460144863280122974, 0, 9, 21, 9, 9, 9, 9, 9, 9, 735752160072738218, 21, 9, 9, 1946212267802912354, 9, 9, 9, 9, 9, 9, 9, 0, 1096970448653447166, 21, 21, 2289535059748777910, 1343304149771308710, 1, 21, 1254807507819126782, 21, 13, 1415977470638378886, 423, 423, 575902978539106302, 21, 2568881381646143270, 451, 1966375396654911278, 980192871938260214, 1426172948901502974, 7821078953737910, 873026205578326014, 21, 13, 1713408559848042166, 13, 980500495446322894, 0, 21, 21, 21, 627303608173459026, 21, 21, 21, 618902923336124866, 21, 21, 2792623203362073594, 2207173746269071290, 2298463094175808442, 1532473106738706538, 1560498301672561686, 1096549135426062522, 521194907962371734, 7442787253324250, 13, 9, 13, 1380194964342737274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_1_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.r T4_0.l T5_4.l suffix1394 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_1_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.r T4_0.l T5_4.r suffix1394 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.r T4_0.l T5_4.r ([2927344464813795850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_1_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.r T4_0.r T5_4.l suffix1395 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_1.r T4_0.r T5_4.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_1_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.r T4_0.r T5_4.r suffix1396 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_1.r T4_0.r T5_4.r ([2622388016377960786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

theorem ok_root_1_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.l T4_0.l T5_4.l suffix1397 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

theorem ok_root_1_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.l T4_0.l T5_4.r suffix1397 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.l T4_0.l T5_4.r ([1939011561856493658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_1_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.l T4_0.r T5_4.l suffix1398 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_1_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.l T4_0.r T5_4.r suffix1398 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.l T4_0.r T5_4.r ([1408333666146314298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_1_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.r T4_0.l T5_4.l suffix1399 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_1_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.r T4_0.l T5_4.r suffix1399 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.r T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_1_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.r T4_0.r T5_4.l suffix1399 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_1.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_1_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.r T4_0.r T5_4.r suffix1399 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_1.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_1.r T4_0.r T5_4.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_1_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.l T4_0.l T5_4.l suffix1400 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.l T4_0.l T5_4.l ([0, 3441820467948690454, 4563396940108142938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_1_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.l T4_0.l T5_4.r suffix1403 = some suffix1419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_1.l T4_0.l T5_4.r ([0, 9, 2928287532515481586, 2406085883747337266, 3580375920098986154, 3035748928523125994, 2659016731145664794, 9, 9, 3986756633199710990, 3018874560152715270, 4445066859575911674, 3625852429694337238, 3370937204321818170, 2722375461631873766, 3190027675668046766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1419
  | decide +kernel

theorem ok_root_1_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.l T4_0.r T5_4.l suffix1419 = some suffix1543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_1.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_1.l T4_0.r T5_4.l ([0, 3483640223408766974, 0, 3509764878602674174, 3360847359272558246, 3109656925689290750, 423, 13, 4175175512396128166, 13, 3608711518668164974, 13, 3028161649069530622, 13, 2785582539887190014, 13, 13, 3897056665152929790, 3905681544232050278, 3443011086860509182, 435, 13, 4472465864042217110, 13, 3879015456888557182, 5, 3316418293115395526, 3218095014412738558, 3137003841850056702, 13, 13, 3083611151571619830, 0, 1, 423, 1, 1877240702591856638, 1, 3127653190260895574, 1, 2678032098369498958, 1, 2326919012800102398, 1886203939319787518, 13, 13, 3002388372327526398, 423, 2588703744244027358, 2201500081594125846, 13, 3379969118217318014, 1, 2930374414546284174, 2858396355847548926, 2615404286201274366, 1, 2120733995155918846, 13, 13, 13, 3482672301644860510, 3055665964968020994, 2966288994238733862, 2471451456999656870, 13, 4357830779138449158, 0, 4518509089290256382, 435, 3934035069207982078, 435, 4607776308549881022, 3978490472230940302, 4167342589627714862, 5, 3816317568134684062, 3565012682271211518, 3700182089459867638, 4320086746353720822, 3834507226153971190, 471, 4303470923918118494, 435, 4473710509080062866, 4608977043814849750, 3907435632352358182, 4087658782435380638, 4068799959474523302, 3610870956742086190, 0, 3416983127990398974, 435, 9, 2471522880197561274, 3609855008929099414, 3654811840324054358, 3281699165694496422, 3155633697830567206, 3155844822205755390, 3048140906433933310, 2769146590342893566, 2427040445078154846, 13, 3416376147319787014, 13, 3466461554783227182, 3299890310589295258, 9, 9, 3826124547638701462, 3961188555844226010, 9, 3209624520527952666, 3475806948662439742, 3444642390841781734, 2651930550514322378, 3646165281000352974, 3273013023835204862, 3897372902750071410, 3407263394757053058, 3736918972327885762, 3084257664949799858, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1543
  | decide +kernel

theorem ok_root_1_0_4_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l suffix1544 = some suffix1577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l ([0, 427, 427, 423, 427, 3805687525034294350, 3206885559743457386, 451, 451, 2739773360308231246, 2316391616392575362, 459, 427, 3500128776908823846, 9, 3307049509389516550, 467, 455, 459, 435, 427, 4291935435515562794, 3625544394638780074, 455, 455, 459, 459, 459, 427, 3923379009152744606, 3324506709477505218, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix1577
  | decide +kernel

theorem ok_root_1_0_4_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r suffix1577 = some suffix1610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r ([0, 1928748681668297818, 9, 427, 672983982952570886, 9, 9, 467, 1640197187918057478, 9, 9, 427, 628246701997212422, 9, 9, 467, 9, 2180915299767558566, 1802947461432745990, 427, 1326190388472242182, 3017805534412849902, 2504677253098094598, 467, 2072978089284161542, 2100325066000561378, 9, 427, 781536472701329414, 2811229006317675906, 9, 467, 1847929895513473214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1610
  | decide +kernel

theorem ok_root_1_0_4_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l suffix1610 = some suffix1643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l ([0, 423, 423, 900505224361258702, 8767162591902146, 423, 451, 2272813684872126022, 423, 423, 427, 1008582665711710206, 8960308154813550, 2722522738556661486, 467, 2191916018054754038, 309591695005048122, 423, 427, 1625224558345837426, 423, 455, 443, 2624296765342973166, 423, 459, 427, 1391608587283009142, 423, 467, 467, 2480322315618389502, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1643
  | decide +kernel

theorem ok_root_1_0_4_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r suffix1643 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r ([0, 427, 21, 21, 451, 997163032599589038, 6897625559034158, 21, 427, 21, 21, 467, 105749177228038358, 62202540074203202, 21, 427, 754945701300383750, 494664286451266422, 21, 443, 1542300905754267654, 443, 1326787606364549750, 427, 7858466121916494, 8803078018094466, 21, 467, 1042717852663525382, 467, 665268506031288870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_1_0_4_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l suffix1674 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l ([0, 4039733641332976634, 3661431917013526802, 3842146633691196614, 3778524742528010778, 13, 3949661416397130338, 13, 9, 13, 3616905080556194738, 13, 4282928012461828898, 3895619123272558578, 4094400989139012570, 4156827093804312722, 17, 13, 4192855778944444794, 13, 3913853055159167354, 13, 3914213024480537202, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_1_0_4_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r suffix1699 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r ([0, 9, 9, 3233590068319872506, 2693158937938129334, 17, 3580366899939092362, 9, 9, 9, 3098939188916176866, 9, 9, 9, 3526324576783385794, 9, 3589374481630835702, 2954596534659559430, 17, 3814554097616590426, 3458770350009512750, 9, 9, 3490655522165024282, 2819857672926257710, 9, 9, 3958668753678059402, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_1_0_4_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l suffix1728 = some suffix1757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l ([0, 3379107101932039382, 3297589310193384114, 13, 2704138903027047170, 13, 3617098593199037114, 13, 13, 13, 3063916701363325914, 13, 2569338777989254150, 13, 13, 3617885842827889666, 451, 3190791545224961062, 2956490230166714746, 13, 3833324151661418970, 13, 3433255849948789274, 13, 467, 13, 467, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1757
  | decide +kernel

theorem ok_root_1_0_4_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r suffix1757 = some suffix1790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r ([0, 2792931761426789946, 2162789565880857302, 2181695980561233722, 5, 3643442892254451674, 2972794666841273490, 5, 5, 2712103767627733130, 1874312204577133214, 1974766887627651362, 1461331469283620098, 3369347837819197754, 3116539578098382090, 13, 2460355821855307338, 451, 2433247573159440854, 451, 5, 3760844620364248698, 3126172316677960590, 3090912502448387898, 5, 467, 2316056685585625366, 467, 1830767556286215110, 3626123385143326722, 3315058901736485798, 3145095843103381618, 2667706319984653610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1790
  | decide +kernel

theorem ok_root_1_0_4_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l suffix1790 = some suffix1818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l ([0, 2587046771158948966, 9, 2272339828274109934, 1740897987384581134, 13, 9, 13, 2622837253789342934, 9, 13, 1849116259472383054, 13, 2785266675782523906, 2460928810690812410, 2506667664605191566, 459, 13, 3108830743410186842, 13, 459, 5, 9, 13, 2020384969402096586, 9, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1818
  | decide +kernel

theorem ok_root_1_0_4_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r suffix1818 = some suffix1845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r ([0, 9, 1200440339866220794, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 459, 907874245769495550, 9, 9, 467, 9, 9, 9, 1480015128437987754, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1845
  | decide +kernel

theorem ok_root_1_0_4_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l suffix1845 = some suffix1871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l ([0, 1723753477504704510, 674753891375521462, 1211033586427293694, 135104786890722934, 13, 2029276260283039430, 13, 1381703492554305238, 1201367278902320646, 13, 13, 1967312688723984382, 459, 1400615606991146982, 684544086972640358, 13, 467, 13, 1715216155114843534, 13, 1390773506773359998, 17, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1871
  | decide +kernel

theorem ok_root_1_0_4_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r suffix1871 = some suffix1901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r ([0, 8063873706564074, 21, 21, 1096996795572325042, 538463704914568626, 8501946376219586, 21, 314343497924615162, 21, 1272883411514047614, 9, 8774230855528126, 21, 467, 8047183179457502, 8917075735103602, 21, 467, 637842084138885806, 467, 8353937400009710, 458792971710503642, 8222727509563122, 36026308598196986, 21, 1471375874854411178, 908233605683259122, 486384609527196870, 8538260840114026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1901
  | decide +kernel

theorem ok_root_1_0_4_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l suffix1901 = some suffix1902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l ([2974249329853565418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1902
  | decide +kernel

theorem ok_root_1_0_4_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r suffix1902 = some suffix1917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r ([0, 9, 9, 9, 9, 9, 9, 3180601953324976242, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1917
  | decide +kernel

theorem ok_root_1_0_4_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l suffix1917 = some suffix1923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l ([0, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1923
  | decide +kernel

theorem ok_root_1_0_4_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r suffix1923 = some suffix1951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r ([0, 2514574304891439802, 9, 1912050727709911818, 664606631677392506, 13, 9, 13, 2370450319965026258, 13, 9, 13, 737015846582929874, 9, 1934480766119876714, 2136316844698387454, 1273089336877623690, 1308806490882045026, 13, 3252271840599741842, 13, 2649805438039455314, 13, 9, 13, 1070572489784690650, 9, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1951
  | decide +kernel

theorem ok_root_1_0_4_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l suffix1951 = some suffix1984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.l ([0, 455, 459, 435, 443, 4607319410495523098, 4156828404431324178, 455, 455, 459, 459, 459, 459, 4598733891707607986, 3779264624236611322, 455, 455, 471, 447, 447, 447, 4607715465943516890, 4607267574486221054, 455, 447, 459, 459, 459, 447, 4608084412722317610, 4535658070719243230, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix1984
  | decide +kernel

theorem ok_root_1_0_4_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r suffix1984 = some suffix2017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.l T5_4.r.r ([0, 2496404733248675846, 1, 443, 1776673294157570054, 3405053632661053446, 1, 455, 2361507463354912774, 2379583590478676494, 1, 459, 1470674883706224646, 3144433849041912646, 2631208862310654006, 467, 2226513721313460230, 1, 1, 447, 1, 3378621363717586950, 1, 447, 1, 2686004277832220678, 1, 447, 1, 3590246274544418822, 1, 471, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2017
  | decide +kernel

theorem ok_root_1_0_4_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l suffix2017 = some suffix2050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.l ([0, 435, 443, 2084336891338185002, 443, 435, 443, 2867430079325698666, 443, 435, 443, 1886890428627332058, 1184444039419852730, 435, 455, 2804753012074933406, 475, 435, 443, 2390405915937781650, 2012253579036824642, 435, 447, 3020491271962318986, 2660124734288557418, 435, 447, 2300834888375322962, 1760702592959722906, 435, 455, 3084020375209982618, 463] ++ tail) = some tail from by
      intro tail
      rfl) suffix2050
  | decide +kernel

theorem ok_root_1_0_4_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r suffix2050 = some suffix2083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.l T4_0.r.r T5_4.r.r ([0, 443, 1371912259746918406, 1192546246527545998, 998667557848215710, 443, 1983803150900752390, 443, 1705116371731345862, 443, 908454992270094342, 459365427604853502, 233746277907394566, 467, 1592499067147464710, 443, 1273228110061367614, 443, 1, 1705789409468609014, 1480447044450512966, 447, 2281137431522349062, 2290689429179724558, 2011378729837654342, 447, 1525324780758298630, 1202221836931166582, 1071090129608437766, 475, 2128252427377823750, 443, 1750548097668214950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2083
  | decide +kernel

theorem ok_root_1_0_4_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l suffix2083 = some suffix2104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.l ([0, 4571158354035993074, 4174842308575225474, 4364687335206980250, 4607195809345468034, 13, 4472078929883134034, 4490480262745254778, 4355056139031447586, 13, 4247576153619179722, 13, 13, 4490094273658389674, 4607996106858498314, 4607635948442309786, 4607354155839108834, 4607372092816565834, 4239206670147979874, 4598971273357026994, 4418633774182148162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2104
  | decide +kernel

theorem ok_root_1_0_4_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r suffix2104 = some suffix2132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.l T5_4.r.r ([0, 3796540597216232190, 3332881577543831558, 4021720079941857622, 3054221186687447046, 17, 4084770083681277154, 3715475580175339870, 3751785767075136666, 9, 4111967363810681646, 3117227275359309830, 4012712602125035042, 9, 4282927892346676738, 3823561546633998854, 4120799813135708358, 1, 4040244883183628342, 1, 4391014858137350934, 3832824368547754022, 4219992942425170430, 1, 4580482505034543110, 3171732411095732230, 4607231028568118290, 4075895139916828678] ++ tail) = some tail from by
      intro tail
      rfl) suffix2132
  | decide +kernel

theorem ok_root_1_0_4_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l suffix2132 = some suffix2165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.l ([0, 3870175382538853090, 455, 3443107473181432610, 2952162380684982578, 13, 4076580103930804418, 13, 3654020192326826266, 13, 455, 13, 3119059406775916970, 13, 13, 13, 13, 4149504112141465978, 3942189545692329370, 3708942996062796250, 3226944337648547490, 13, 4337868046853846882, 13, 3735243547020883930, 3825596783185791658, 3978508064469129066, 3461447327316843234, 3443459316978227194, 13, 4005045877485967530, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2165
  | decide +kernel

theorem ok_root_1_0_4_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r suffix2165 = some suffix2198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_1.l.r T4_0.r.r T5_4.r.r ([0, 455, 2658656355706990870, 475, 5, 3815231163832726850, 3234513957372818102, 3208173424492934714, 5, 467, 1839149702327562390, 475, 475, 3923440125135623810, 3441529418827166326, 3388404614855391002, 2839019225002013738, 3298263692327514782, 2829986724036210830, 2821559481865860130, 5, 3824546500935939130, 3315811984317870590, 3289396744852338002, 5, 455, 2848115188698066950, 2957646844039000886, 2416429296248680958, 4238788855773222050, 3518416325229670806, 3465150852648400346, 2983284122534802254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2198
  | decide +kernel

theorem ok_root_1_0_4_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l suffix2198 = some suffix2229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.l ([0, 3082565694932392818, 2758236711933712562, 2858194485412633902, 459, 4014035675513887990, 3451095411623229762, 3600504764297239934, 459, 5, 2560377257684113962, 2624033873482226982, 2218745568547576610, 3226346292783422186, 13, 3082854991455591542, 3609583320544844426, 3253746917116614226, 459, 459, 4437426627798211490, 3959966778985822058, 3870852682882313186, 459, 5, 2839741043228809506, 2957590198931692782, 2516334772809112074, 3591181619727342042, 13, 3528913363855981354] ++ tail) = some tail from by
      intro tail
      rfl) suffix2229
  | decide +kernel

theorem ok_root_1_0_4_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r suffix2229 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.l T5_4.r.r ([0, 2262867819849397610, 9, 459, 1016215968337461430, 2928757771305256450, 9, 459, 2055631747988439470, 9, 9, 1633383806356428866, 1142448179607295202, 9, 9, 2506324794027800738, 9, 2578234228874277486, 1, 459, 1615185711376343046, 3289045715725403054, 1, 459, 2389065279979462662, 2425419309661763066, 1993074338140246838, 1832021551352911250, 1264388571793248670, 3055271685185525394, 9, 2902843678102599290, 2245275178539246230] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_1_0_4_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l suffix2262 = some suffix2295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.l ([0, 2337240738133499902, 459, 1796932519746784734, 1166429349694442074, 3101370464679062934, 459, 13, 475, 2237704536661696358, 1562385096672025830, 17, 17, 13, 2597354335470476630, 13, 13, 2814745520446295310, 459, 17, 1625796579915532346, 3380725582518840350, 459, 2922048912794020950, 2562359076746066282, 17, 1923033594436492050, 17, 17, 13, 2930783435113991042, 13, 2373111136298929106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2295
  | decide +kernel

theorem ok_root_1_0_4_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r suffix2295 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.l T4_0.r.r T5_4.r.r ([0, 459, 8531247242551318, 495393847458080354, 8821134706180790, 459, 1534018212704178182, 475, 198006593021800478, 540429510839982346, 8697888214201442, 17, 8882364304139714, 1751148412428319226, 1043715428458046530, 1116888814436821554, 189148455688881362, 459, 1052996610560729094, 1026818628767409218, 405322670905102374, 459, 1844889684836364294, 475, 995292569610039638, 1152919093763806794, 369293789893165374, 17, 17, 2319094331376543346, 1354947570457083910, 1652817349887526818, 855681302998704750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_1_0_4_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l suffix2328 = some suffix2339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.l ([0, 3986429386756762066, 13, 3833865112626088594, 13, 13, 4463705145033910394, 13, 4095188239887706370, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2339
  | decide +kernel

theorem ok_root_1_0_4_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r suffix2339 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.l T5_4.r.r ([0, 9, 9, 3590411764021135034, 2928519984737182454, 13, 9, 9, 9, 3271197081478441242, 9, 13, 9, 3833351671381714162, 9, 4229852241716380638, 3306857529126674438, 4328544190266377802, 4004145001573384694, 9, 9, 3699091564938979186, 3037116265721004990, 13, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_1_0_4_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l suffix2364 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3609591127493462378, 13, 3173436854031567298, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_1_0_4_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r suffix2381 = some suffix2414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_1.l.r T4_0.r.r T5_4.r.r ([0, 467, 2586791010582974470, 467, 1876365965860532934, 13, 3608170560153539438, 13, 2920197517603763378, 13, 2344124293239047490, 13, 1498717919166764338, 13, 13, 13, 13, 475, 2786070706699255814, 475, 1683941682191433734, 3833979461061043946, 3950620130651664646, 13, 3091528160727004030, 3245063441393616898, 2812744653033013654, 2705414337268983938, 2012444935478628830, 13, 3536865031925572786, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2414
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_08
