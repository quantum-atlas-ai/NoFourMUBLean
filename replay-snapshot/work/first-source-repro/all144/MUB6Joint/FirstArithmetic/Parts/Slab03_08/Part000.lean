import MUB6Joint.FirstArithmetic.Parts.Slab03_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_8.v).add v.v) T1_3 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([4269190457073247214, 4610729542479536266, 1, 3503184051073060870, 3808997541904760838] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 3227861517101699838, 2948748484717187078] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix11 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 2425559418733481990, 2777427950901515346, 2272656310715543694] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix15 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2695465956547917834, 2758094250729010402] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix17 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3153553287265384626, 3434850549720686598, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix20 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 3465839201432367150, 3398030232488005638, 3452328230457799334, 3519653689901969678, 3344373447084527622, 3190996513295692094, 0, 0, 0, 3699991085719659858] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix33 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3464086148603310134, 0, 3483844923914973294, 1, 3326192376778150862, 3474705834729009422, 3344198297022460302, 1, 1, 3092110775041004526, 3136988647983673710, 1, 3100986290665943486, 1, 1, 0, 3199757740092067846, 2911764935954092038, 1, 2992565760414445662, 1, 2893609774060924934, 2442968448867471366, 1, 1, 1, 2073295258966478854, 0, 3110037161080714274, 2938900358060921898, 2830822848996168986, 3146487570033012894, 3101469414826963110, 0, 5, 5, 0, 5, 5, 5, 5, 2029349653685728062, 5, 5, 5, 5, 5, 2435033942672191494, 1, 970643060046164622, 773196377416005330, 2921123077334904838, 2696048855274500102, 1975376373433790470, 0, 0, 21, 5530993330125402, 130610774614539662] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix93 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 2731638525957804038, 0, 0, 1858318369648800462, 2407976989353357318, 0, 21, 6300652304348170, 0, 0, 5056098926876858, 707590480421975186, 0, 0, 0, 481891785925163874, 1396367491873110122, 0, 1901673246667235326, 2395938144357335038] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_8.v).add T3_8.v).add v.v) T1_3 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix115 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix115 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0, 5628810740905586, 735009529443332102, 21, 636911324751220742, 21, 5878293752050898, 21, 6978053916607898, 6985845155444498, 21, 0, 1, 1244824909863317782, 601804499617472598, 8476319535416318] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_8.v).add T4_6.v).add v.v) T1_3 T2_8 T3_8 T4_6 v

theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_8 : run_root_8_6 T5_8 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix133 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_8_6_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.l T4_6.l T5_10.l suffix136 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.l T4_6.l T5_10.l ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_8_6_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.l T4_6.l T5_10.r suffix139 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.l T4_6.l T5_10.r ([0, 5, 1856581534513508358, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_8_6_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.l T4_6.r T5_10.l suffix144 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.l T4_6.r T5_10.l ([1432767761427201158] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_8_6_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.l T4_6.r T5_10.r suffix145 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.l T4_6.r T5_10.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_8_6_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.r T4_6.l T5_10.l suffix148 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.r T4_6.l T5_10.l ([0, 21, 411309704799237562, 21, 528966245030172066] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_8_6_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.r T4_6.l T5_10.r suffix153 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.r T4_6.l T5_10.r ([0, 5, 5, 1812325012879208662, 2460930650546712582, 519316932143059270, 1541791655919022086, 0, 5, 5, 5, 5, 5, 5, 5, 5, 637246150461075942, 988298223111819326, 979387780096233966, 1623085567036092598, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 1596160572439171078, 2109552891255967750, 2307447520273272838, 2865875736696909830, 5, 5, 5, 5, 519906270140183006, 1344099679774896134, 0, 952674046027682102, 1227279248385421318, 1245381633037209910, 1632532759723143174, 889746796571832686, 1141851618740162630, 1159962773773840758, 1470588002785423382, 5, 1227991696575156230, 529379661771436622, 835457310774399214, 808558857666703982, 1227138536381886622, 484501995197117062, 754586031536386390, 727705170698564278, 1078801223738888502, 21, 466804255617634454, 359025726948553262, 935266310797914366, 21, 412884205449957654, 332092090315518606, 647282491546988758, 0, 1, 1, 2109817133943353350, 1, 1, 1929849216720957446, 1, 5, 5, 5, 1, 1723237701374390278, 1, 1299187103127973894, 1, 1893486099674353670, 2487890340828655622, 1087746790825127942, 1, 1605555031178186758, 2199932892626604038, 1025100732417290246, 1, 1561081554728374278, 2200442631693799430, 809121644713316358, 1, 1273106540151992326, 1912441233108176902, 5, 5, 800122658073522182, 242054912538571590, 1444695435816931334] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_8_6_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.r T4_6.r T5_10.l suffix258 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_8.r T4_6.r T5_10.l ([0, 1379442447787890818, 1217964175812540306] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_8_6_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.r T4_6.r T5_10.r suffix261 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_8.r T4_6.r T5_10.r ([0, 5, 9, 3379603246266609670, 9, 0, 5, 5, 5, 5, 1857421953988555694, 2586661599636878030, 2794029135481837066, 3581718862028076282, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 3288976383044219366, 3959871483483779302, 4275004408745423906, 4608279122466829278, 5, 5, 5, 5, 3599697620764072346, 4608287600161683386, 0, 9, 2235909315569381502, 9, 9, 2001959912858365958, 9, 5, 9, 1308379233319383734, 2109650050366828998, 9, 3163297968186831962, 1133037932462527238, 1686699211568853246, 9, 2776384572311057414, 9, 1849425884172219166, 9, 9, 9, 1516432525637743310, 9, 0, 2740180137554137094, 3145468468958859270, 3460597271039570262, 3960408465221873822, 2506221844336218118, 2920499787079454726, 3280699907085668510, 3780511079826649094, 5, 5, 5, 5, 2290752594433273886, 2731999379916148742, 9, 3353398829935014310, 2893003208723001542, 3599935846486028294, 4023133155253809974, 4608486173931557558, 2497073950509363206, 3181497274659901446, 3681282251128926846, 4608785678778405182, 2506748703235109406, 3155143423472693542, 3335225483275760866, 4105217350268015526, 2137832233723998526, 2849277344424652830, 3011239323996001442, 3709217646134866814, 3361622953571551442, 4536912132460132138, 5, 5, 2101811335149074354, 3029890657565447562, 3745570957996910882] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.l T4_6.l T5_10.l suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.l T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.l T4_6.l T5_10.r suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.l T4_6.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.l T4_6.r T5_10.l suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.l T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.l T4_6.r T5_10.r suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.l T4_6.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.r T4_6.l T5_10.l suffix361 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.r T4_6.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_8_6_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.r T4_6.l T5_10.r suffix361 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.r T4_6.l T5_10.r ([315135409367544890] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_8_6_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.r T4_6.r T5_10.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_8.r T4_6.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_8_6_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.r T4_6.r T5_10.r suffix362 = some suffix363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_8.r.v).add T4_6.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_8.r T4_6.r T5_10.r ([2985214472176265754] ++ tail) = some tail from by
      intro tail
      rfl) suffix363
  | decide +kernel

theorem ok_root_8_6_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.l T4_6.l T5_10.l suffix363 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.l T4_6.l T5_10.l ([0, 21, 5162166277552698, 21, 5539376770653542] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_6_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_8.l T4_6.l T5_10.r suffix368 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_8.l T4_6.l T5_10.r ([0, 5, 5, 41085767967044606, 1130929884458119302, 1148715102308923258, 2306112934150927450, 5, 592022994356793926, 5, 5, 689057180925278234, 5487004883253314, 906135960837813698, 409833162071948614, 1963917235394435522, 21, 150889090235299570, 403142542754135462, 1776802001870154354] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_8_6_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.l T4_6.r T5_10.l suffix388 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.l T4_6.r T5_10.l ([0, 1414497383361806054, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_8_6_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_8.l T4_6.r T5_10.r suffix391 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.l.v).add T4_6.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_8.l T4_6.r T5_10.r ([0, 2675152461190134830, 3823560488541706586, 5, 2396315299703955454, 3090406135558753318, 2218137172075752854, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_8_6_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.r T4_6.l T5_10.l suffix399 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.r T4_6.l T5_10.l ([0, 21, 21, 0, 21, 6469325552571962, 21, 21, 6988269568144930, 21, 21, 21, 6415549209668298, 21, 21, 21, 21, 21, 21, 21, 6732882809276586, 21, 21, 21, 6423959392635866, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_8_6_10_b21_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.l suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.l ([6081835594626274] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_6_10_b21_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.r suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.r ([303029089252052998] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_8_6_10_b21_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.l suffix430 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.l ([0, 168335227985023726, 762264918295572670, 1091245209007684118, 867, 33737412550308742, 867, 867, 867, 5, 5, 5, 5, 21, 7296124595204558, 7665172927657226, 867, 6108197902264010, 5004512468595826, 4915687113521986, 867, 21, 867, 867, 867, 21, 6714556822328674, 7144610681567970, 1010390740804565618, 21, 891, 7549926996093258, 867] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_6_10_b21_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.r suffix463 = some suffix496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.r ([0, 1721324295377735686, 2495995550889455622, 3035872862050185846, 3967888625441435918, 1068878983035645958, 871, 867, 871, 5, 5, 5, 5, 610567093795819526, 1515614048773304326, 891, 891, 1333073070175662830, 2531047355930759710, 1698394281825269966, 3895618994072037026, 891, 895, 867, 871, 537593509071286950, 1802743497539711110, 1474217170207504550, 3653580389218752170, 891, 891, 891, 891] ++ tail) = some tail from by
      intro tail
      rfl) suffix496
  | decide +kernel

theorem ok_root_8_6_10_b21_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.l suffix496 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.l ([6741653963072826] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_8_6_10_b21_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.r suffix497 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.r ([6768214749937878] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_8_6_10_b21_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.l suffix498 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.l ([0, 7014847580390374, 286000564518564470, 867, 867, 7225945214387218, 232230047823217366, 97333164630713506, 867, 21, 7516018389054134, 7823614580978994, 7850191671440070, 21, 7665569175180062, 7924855696545082, 8004200834634590, 21, 6768179806586234, 867, 867, 21, 7084873363916178, 867, 867, 21, 21, 21, 867, 21, 21, 21, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_6_10_b21_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.r suffix531 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.r ([0, 871, 1434048492869849094, 867, 871, 547323692266160454, 1087623465838436358, 871, 871, 106568976665538566, 1043097135659479046, 891, 871, 7718569155760334, 692124554322169862, 891, 871, 895, 871, 867, 871, 6900361988301822, 168810218688446830, 871, 871, 891, 891, 891, 871, 7621125557634226, 895, 891, 871] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_8_6_10_b21_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.l suffix564 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_8_6_10_b21_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.r suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.r ([7303371739869894] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_6_10_b21_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.l suffix566 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.l ([0, 5, 5, 5, 5, 21, 21, 8617663789570330] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_8_6_10_b21_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.r suffix574 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 8002866118997130, 8371838564364534, 648206966547544026, 1398680506496710282, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_8_6_10_b21_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_8_6_10_b21_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.r suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.r ([7849098420765638] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_8_6_10_b21_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.l suffix593 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.l ([0, 21, 21, 8742307373151282, 21, 21, 8680941173527674, 21, 21, 8521594249857098, 21, 21, 8504354385012698, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_8_6_10_b21_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.r suffix608 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.r ([0, 8258961387761974, 647672956523835398, 729168263392522958, 1553176886371152246, 8294223152755198, 287649229843189766, 180143079175295566, 918732924302291094, 5, 5, 17, 630502324719482042, 1134905122325197758, 8073561246655754, 8354864659804886, 891, 891, 21, 8390340996981670, 891, 891, 21, 9005336844522494, 612486887364401162, 1193450698309695282, 21, 17, 396314612148750258, 891710150399502074] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_6_10_b21_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.l suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.l ([6415301447493722] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_8_6_10_b21_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.l T5_10.r.r ([6247841670981122] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_8_6_10_b21_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.l suffix640 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.l ([0, 21, 356495200532597290, 590795724621205502, 1918538861338529510, 21, 6204496306514226, 6388603850141054, 867, 21, 21, 115045219864793086, 1199620098812686334, 21, 21, 21, 903, 21, 834263119111097566, 1, 2000307170281811966, 21, 21, 1, 1068682837760794622, 21, 1, 1614083481092370430, 21, 1, 655459545292763134] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_8_6_10_b21_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.r suffix671 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.l T4_6.l.r T5_10.r.r ([0, 1567795790412228842, 9, 2990395246193257598, 3715474425498118946, 636197919117707386, 1640381321829812114, 895, 895, 546370894325877066, 1865775523282888682, 906116366593948630, 3207838375874808602, 895, 934308760160937626, 891, 891, 9, 2792623693322333910, 9, 9, 2018603314509995678, 9, 1068928802041040038, 9, 2415336783221223190, 13, 69798935158434910, 9, 1470135427885055998, 2370538281878052550] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_8_6_10_b21_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.l suffix702 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_8_6_10_b21_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.r suffix703 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.l T5_10.r.r ([7162961158039242] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_8_6_10_b21_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.l suffix704 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.l ([0, 21, 6776426616981650, 6978354080615298, 867, 21, 7101993505556530, 7295236599859834, 899, 21, 21, 21, 899, 21, 21, 21, 899, 21, 21, 21, 87567317940207614, 21, 21, 21, 7074794143284662, 21, 21, 7496104271503070, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_8_6_10_b21_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.r suffix735 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.l T3_8.r.r T4_6.l.r T5_10.r.r ([0, 6380620365596674, 897820165416494898, 895, 871, 6908540095899570, 213818968233748170, 899, 871, 895, 895, 891, 891, 7550254804854722, 7567744410601202, 899, 895, 258651937108073274, 9, 1253576936517893726, 2109031780752784678, 6934486378486410, 9, 583130514345434622, 1515067318730865910, 7232917592976122, 313283783674362610, 457538712562499582, 1497465069578395374, 21, 7479320118016586, 7698526423588454, 691981151882976926] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_8_6_10_b21_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.l suffix768 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_8_6_10_b21_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.r suffix769 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.l T5_10.r.r ([7443284975224714] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_8_6_10_b21_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.l suffix770 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.l ([6906052112510114] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_6_10_b21_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.r suffix771 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.l T4_6.l.r T5_10.r.r ([0, 7539272914520442, 1025070300782348314, 2101307464923728958, 13, 21, 7975036269332362, 755755921202073014, 939026918282131682, 21, 8898337288472562, 756591549217344734, 13, 21, 13, 13, 13, 21, 187744634096880710, 1097470941741772766, 2020277856836660662, 21, 21, 21, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_8_6_10_b21_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.l suffix796 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_8_6_10_b21_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.r suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.l.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.l T5_10.r.r ([7905560471037922] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_8_6_10_b21_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.l suffix798 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.l.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.l ([0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_6_10_b21_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.r suffix810 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_6.l.r.v).add T5_10.r.r.v) T1_3.r.r T2_8.l.r T3_8.r.r T4_6.l.r T5_10.r.r ([0, 21, 8099100153177938, 891, 891, 21, 8178694226855730, 899, 899, 21, 21, 21, 954759150089513754, 21, 21, 21, 639508030804724282, 21, 7896318199704274, 53370971973672958, 962771971639910270, 21, 8028783186766330, 8388709687721358, 8748443971731302, 21, 21, 21, 882410864904613454, 21, 21, 360284369330556278] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_8_6_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.r.v).add T4_6.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_8.r T4_6.l T5_10.r suffix427 = some suffix842 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.r T2_8.l T3_8.r T4_6.l T5_10.r suffix428 = some suffix842
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix638)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix496)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix430)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
            · exact ok_root_8_6_10_b21_b0
            · exact ok_root_8_6_10_b21_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_8_6_10_b21_b2
            · exact ok_root_8_6_10_b21_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix498)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix497)
            · exact ok_root_8_6_10_b21_b4
            · exact ok_root_8_6_10_b21_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
            · exact ok_root_8_6_10_b21_b6
            · exact ok_root_8_6_10_b21_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
            · exact ok_root_8_6_10_b21_b8
            · exact ok_root_8_6_10_b21_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix574)
            · exact ok_root_8_6_10_b21_b10
            · exact ok_root_8_6_10_b21_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix593)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
            · exact ok_root_8_6_10_b21_b12
            · exact ok_root_8_6_10_b21_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
            · exact ok_root_8_6_10_b21_b14
            · exact ok_root_8_6_10_b21_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix702)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix640)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
            · exact ok_root_8_6_10_b21_b16
            · exact ok_root_8_6_10_b21_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix671)
            · exact ok_root_8_6_10_b21_b18
            · exact ok_root_8_6_10_b21_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
            · exact ok_root_8_6_10_b21_b20
            · exact ok_root_8_6_10_b21_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix735)
            · exact ok_root_8_6_10_b21_b22
            · exact ok_root_8_6_10_b21_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_8_6_10_b21_b24
            · exact ok_root_8_6_10_b21_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix771)
            · exact ok_root_8_6_10_b21_b26
            · exact ok_root_8_6_10_b21_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix798)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix797)
            · exact ok_root_8_6_10_b21_b28
            · exact ok_root_8_6_10_b21_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix810)
            · exact ok_root_8_6_10_b21_b30
            · exact ok_root_8_6_10_b21_b31

theorem ok_root_8_6_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.r T4_6.r T5_10.l suffix842 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_8.r.v).add T4_6.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_8.r T4_6.r T5_10.l ([0, 77483748529954814, 2613567382935687046, 6618755399191862, 2325997315055496742, 719170171821285102, 422333754949627238, 1, 1, 87998899496267774, 1, 1, 116140976357019646] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_8_6_10_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.l T5_10.r.l suffix856 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.l T5_10.r.l ([0, 2450959037076863026, 3508741355809535746, 3950269481577593746, 4607504305937398282, 867, 867, 3072837976883550890, 4598576592938072586, 5, 5, 5, 1318079558540097554, 867, 2542749849035782738, 3407079697727150570, 2540193859828457470, 3661431468656110790, 3824185259019915262, 17, 867, 867, 3072704855524372478, 4337393057594257326, 1938940570738786302, 3109225374919458054, 3717228916766371126, 413290048481869822, 867, 2632864486581309438, 3451947546953002558] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_8_6_10_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.l T5_10.r.r suffix887 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.l.v).add T5_10.r.r.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.l T5_10.r.r ([0, 4499119187888698842, 4607618725161956738, 4607741715224475850, 4607943931235153930, 867, 871, 4607865057818491002, 4608076018516723642, 5, 5, 5, 5, 891, 891, 4600128025218922826, 4609012140214695986, 4300942332635400954, 4607389263010056618, 17, 17, 867, 871, 4607688234945015014, 4607908240601361186, 3689943436807342850, 13, 3987268972950694874, 13, 891, 891, 3861467250354031710, 4077516887517719330] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_8_6_10_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.r T5_10.r.l suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_6.r.r.v).add T5_10.r.l.v) T1_3.r.l T2_8.l.l T3_8.r.l T4_6.r.r T5_10.r.l ([3941499094093152254] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_08
