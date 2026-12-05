import MUB6Joint.FirstArithmetic.Parts.Slab10_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_11.v).add v.v) T1_10 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([6579472237844894, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix5 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4538465775921402, 0, 0, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix12 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 5861464135585102, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix17 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 0, 0, 2622777003999411478, 2036742331916890110, 0, 163514967364774362, 121737135092322302, 1202468567480011274, 1179950251791085382] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_11.v).add T3_6.v).add v.v) T1_10 T2_11 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix28 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([0, 0, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

noncomputable def run_root_6_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_6.v).add T4_3.v).add v.v) T1_10 T2_11 T3_6 T4_3 v

theorem ok_root_6_3_0 : run_root_6_3 T5_0 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_6_3_1 : run_root_6_3 T5_1 suffix32 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_1 ([0, 2334298521617293310, 7030175966493910, 2290062824693312870, 0, 232296705321803774, 403872617794916302, 988044652892659710, 5913184501394818, 1033674007827402750, 0, 21, 7363955984478206] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_6_3_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.l T4_3.l T5_2.l suffix46 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.l T4_3.l T5_2.l ([0, 2821469986545802958, 9, 2100446824408031230, 9, 2100851122874511358, 2146556544955748134] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_6_3_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.l T4_3.l T5_2.r suffix53 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.l T4_3.l T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_6_3_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.l T4_3.r T5_2.l suffix54 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.l T4_3.r T5_2.l ([0, 1588065480671755154, 9, 611934429102020114, 493199486973517654, 1209852953979489358, 115565329453735934, 953750341950704774, 7691016528824658, 8391108348495994] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_6_3_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.l T4_3.r T5_2.r suffix64 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.l T4_3.r T5_2.r ([0, 9, 585160084231473058] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_6_3_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.r T4_3.l T5_2.l suffix67 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.r T4_3.l T5_2.l ([0, 2839748268717726974, 2155298518160674814, 2183095103245545470, 2254755427023474686, 2291598841131016190] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6_3_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.r T4_3.l T5_2.r suffix73 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.r T4_3.l T5_2.r ([0, 2291485981520522558, 2391365351498776230] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_6_3_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.r T4_3.r T5_2.l suffix76 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.l T3_6.r T4_3.r T5_2.l ([0, 1678629174295657338, 1895265129523591594, 8521345037833738, 522416388928779450, 2011983139210320554, 17, 8995578788255146, 846675004545877210, 35172879518117886, 0, 1507920523225959630, 9, 576204102244755882, 801428364725750010, 1616200076141833654, 1670322951903276142, 630466925220694602, 846666499340101994, 1089226899094917014, 1219963667770428910, 8891875245075386, 297236892604820138, 1309946943724965886, 1292276133757251334, 171135540624223310, 513409425853491962, 864170337906781758, 9, 8927007960189930, 9, 918371631181180718, 1053541570610359782, 108085162836544614, 387308593144728434, 7994284529969378, 0, 8856854409905706, 189150613452965354, 21, 8866166284641230, 45035030458410578, 351280011227342362, 8698705799300094, 8980498372682646, 8557985309829002, 8874988004083498, 21, 8646358804317450, 8698645564073922, 45035666380883786, 21, 8743115902911730, 21, 8883594908854394, 21, 8997892611934386, 21, 0, 13, 567450615474433158, 17, 13, 1678709168587460606, 53459562009063422, 9004932105195318, 13, 486245274458853374, 8970056702561862, 0, 17, 17, 846674522540419866, 17, 17, 1589081868011163646, 1472534158999478270, 450358348413701390, 729581929020582810, 1832170446008524798, 17, 711566731915460142, 17, 17, 17, 297236072467361030, 17, 0, 8864787600500586, 21, 17, 21, 8504534848620770, 21, 8671403018349074, 21, 0, 234185935802640114, 17, 8804164493280298, 99078750467408862, 17, 17, 17, 8865642561898594, 216172246230042578, 8566859320288650, 8848651922982170, 72056560193767786, 387308800305146026, 8663521937901082, 8962949684659618, 8856717297043858, 17, 21, 8822040003708634, 17, 333045327644429686, 8610658679228906, 8751250444585458] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_6_3_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.r T4_3.r T5_2.r suffix196 = some suffix210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.l T3_6.r T4_3.r T5_2.r ([0, 9, 1175438819984802922, 17, 1337427677536025210, 9, 603482286328080082, 1202408320071198250, 1472676060918716946, 1850978850230966426, 810647526155589290, 1310547273457579490, 9, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix210
  | decide +kernel

theorem ok_root_6_3_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.l T4_3.l T5_2.l suffix210 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.l T4_3.l T5_2.l ([0, 1, 1, 1, 1, 1660080537937653758, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_6_3_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.l T4_3.l T5_2.r suffix217 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.l T4_3.l T5_2.r ([0, 1768840692693860158, 1651382142896184886] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

theorem ok_root_6_3_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.l T4_3.r T5_2.l suffix220 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.l T4_3.r T5_2.l ([0, 106577693605539830, 7180662660050894, 8136176066821982, 21, 8048121583307266, 6943533865836502, 79793660509560646, 7815077127035658, 8426103497698806, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_6_3_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.l T4_3.r T5_2.r suffix231 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.l T4_3.r T5_2.r ([0, 1007675868259101902, 864084194023095422, 9, 494762637021600042, 1044254567825258610, 899690650654481542, 1336689442273893194, 449497942861462066, 13, 9, 80783314646997618, 350814574452342022] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_6_3_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.r T4_3.l T5_2.l suffix244 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.r T4_3.l T5_2.l ([0, 1, 1633489811644301310, 1, 1687853850259627918, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_6_3_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.r T4_3.l T5_2.r suffix255 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.r T4_3.l T5_2.r ([0, 1832119545997827646, 9, 1958167211780611270, 1759582582955056342, 5, 5, 9, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_6_3_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.r T4_3.r T5_2.l suffix264 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.l T2_11.r T3_6.r T4_3.r T5_2.l ([0, 0, 1, 1, 21, 8038453326884254, 1, 1, 21, 8231778503487142, 1, 1, 7691295943040710, 1, 1, 21, 7849505500512198, 1, 21, 1, 21, 1, 1, 21, 0, 1088778677070479358, 945182990638997502, 8478760207707390, 8883844049222742, 1309472402141003774, 1183855912725741566, 8698550964338158, 135107633064787166, 1, 1079754551721992134, 8109582564269614, 62513795645316454, 1, 1363406282567982854, 188323747617316494, 530694205060685038, 1, 576231001622912870, 8628147492080822, 8936379879869518, 1, 684405177641910270, 8777578044312942, 108085811685981374, 1, 1, 8364436969299318, 8663856117734670, 1, 1, 8496318306082350, 8813363996073398, 0, 21, 21, 21, 0, 8285470057883842, 8593650922850402, 21, 8444134890808866, 8408581100865802, 8734397101516954, 21, 8532121674532378, 8048121943714258, 8347489577728378, 8259494531516194, 8153666587195946, 44473043737065914, 21, 17345893083641642, 21, 8672592157681994, 21, 21, 8769332051192210, 21, 8479172948150794, 21, 8567133945256538, 21, 0, 1, 1615325063958945790, 21, 98479392414171134, 1804476050924388350, 737334226093985790, 602723817571737598, 1, 1, 21, 332117170014224382, 1, 746377614968496078, 1, 21, 1, 21, 21, 0, 1534634542462648318, 1435986839956643838, 8971058157780854, 405296922039950702, 1750767519045861374, 1715033811865051014, 621125836644294454, 909347743036611918, 1, 1597514049472437902, 665537761679253022, 908829070270143670, 1, 5, 1043712239313362414, 1210420398366137518, 1, 954497718234267646, 8953345327537790, 270215192280415550, 17, 162128247373922166, 17, 1, 1, 8636952790327094, 251937134800281086, 1, 1, 332790268111626086, 639008839143792086, 0, 21, 21, 8337538482735938, 21, 21, 21, 21, 0, 8549249970084266, 8892709696338218, 21, 8620082696783450, 8707468100721338, 81064532818254354, 8435012824434514, 8725627323463394, 8267990152125146, 62610587674286666, 21, 44429063599429490, 98419018821540794, 467731840438901426, 21, 53515427800086530, 21, 8883638369282578, 21, 8724862265764674, 9006715006327514, 21, 8716555983710258, 21, 8663882453777114, 21, 21, 8778197386861482, 21, 7400819293388678, 575321037349068134, 21, 8100933188082378, 7787714510331774, 899619441027849318, 21, 17345575640898266, 7985402108907054, 8619497603472894, 8346870918359698, 8169914188828278, 8821644881919558, 8461143052827314, 1, 8338177895210470, 21, 1, 125519566213225942, 8276511317113650] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_6_3_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.r T4_3.r T5_2.r suffix460 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.l T2_11.r T3_6.r T4_3.r T5_2.r ([0, 972399069303413682, 1445356392264243770, 495044112329210026, 1062488869012215762, 0, 1499169511041932934, 1535356903863885174, 666532286191131650, 873697963455675090, 1751159692232498734, 5, 1071530342302620694, 1166211685027945258, 1642682201789177214, 5, 1053049957382101954, 1134229237197183746, 5, 5, 1318603705259400138, 5, 954761995943591766, 504402544668744750, 693553849227066186, 17, 1161303074174672502, 1228954001601469846, 495149235667213526, 639334912654056450, 5, 837193765587262662, 945341866650377218, 1643311976769657226, 0, 234169585392720002, 495360771493533674, 206866513004676634, 414058484033684954, 387309410449578298, 612489443248699514, 224977668637759114, 450157649897207354, 368881750488734082, 585089716865611994, 287676219918047018, 476871384623634138, 692964666967595498, 828160702500837706, 323766589696907162, 530967356810598202, 144114961345264018, 360287803521448194, 8866381396387690, 162059214671423258, 17, 17, 17, 17, 44921644019669618, 297105630899280330, 8699333248325682, 224889707464226786, 126030340576779026, 333213584257456730, 26775304484198570, 260962485031934018, 1080705577975338890, 1160925422603475818, 1507808258444761682, 467767428319836634, 981221766028351730, 1354562314031864522, 1651870386830186962, 773923890123512194, 1210799467800828066, 387309495212317942, 9, 71916853165480498, 9, 576416407550434446, 1116795775037217554, 63050365918313010, 711480776876914986, 539947935077506174, 1035352775858330450, 44692945768815306, 630143304897608178, 828019638343310306, 1237847315910236866, 143807227705170626, 747227987732076994] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.l T4_3.l T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.l T4_3.l T5_2.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.l T4_3.r T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.l T4_3.r T5_2.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.l T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.r T4_3.l T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.r T4_3.l T5_2.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.r T4_3.r T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.l T3_6.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.r T4_3.r T5_2.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.l T3_6.r T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.l T4_3.l T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.l T4_3.l T5_2.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.l T4_3.r T5_2.l suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_6_3_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.l T4_3.r T5_2.r suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.l.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.l T4_3.r T5_2.r ([395982459844410398] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_6_3_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.r T4_3.l T5_2.l suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.r T4_3.l T5_2.l ([458459404452343806] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_6_3_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.r T4_3.l T5_2.r suffix554 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.l.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.r T4_3.l T5_2.r ([1201967870763245134] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_6_3_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.r T4_3.r T5_2.l suffix555 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.l.v) T1_10.r T2_11.r T3_6.r T4_3.r T5_2.l ([8038436759243762] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_6_3_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.r T4_3.r T5_2.r suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_6.r.v).add T4_3.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_6.r T4_3.r T5_2.r ([171013636843002894] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_6_3_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_6.v).add T4_3.v).add T5_2.v) T1_10 T2_11 T3_6 T4_3 T5_2 suffix45 = some suffix557 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_11 T3_6 T4_3 T5_2 suffix46 = some suffix557
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix210)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix54)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix53)
            · exact ok_root_6_3_2_b0
            · exact ok_root_6_3_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix64)
            · exact ok_root_6_3_2_b2
            · exact ok_root_6_3_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix76)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix73)
            · exact ok_root_6_3_2_b4
            · exact ok_root_6_3_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
            · exact ok_root_6_3_2_b6
            · exact ok_root_6_3_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix244)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix220)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix217)
            · exact ok_root_6_3_2_b8
            · exact ok_root_6_3_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix231)
            · exact ok_root_6_3_2_b10
            · exact ok_root_6_3_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix264)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix255)
            · exact ok_root_6_3_2_b12
            · exact ok_root_6_3_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix460)
            · exact ok_root_6_3_2_b14
            · exact ok_root_6_3_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b16
            · exact ok_root_6_3_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b18
            · exact ok_root_6_3_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b20
            · exact ok_root_6_3_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b22
            · exact ok_root_6_3_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix553)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b24
            · exact ok_root_6_3_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
            · exact ok_root_6_3_2_b26
            · exact ok_root_6_3_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix554)
            · exact ok_root_6_3_2_b28
            · exact ok_root_6_3_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
            · exact ok_root_6_3_2_b30
            · exact ok_root_6_3_2_b31

theorem ok_root_6_3_3 : run_root_6_3 T5_3 suffix557 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_3 ([0, 2444970576327931482, 9, 2228349373858355506, 2525718744932555178, 2084586081696708618, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_6_3_4 : run_root_6_3 T5_4 suffix564 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_4 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_5 : run_root_6_3 T5_5 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_6 : run_root_6_3 T5_6 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_7 : run_root_6_3 T5_7 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_8 : run_root_6_3 T5_8 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_9 : run_root_6_3 T5_9 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_10 : run_root_6_3 T5_10 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3_11 : run_root_6_3 T5_11 suffix565 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix32 = some suffix565 := by
  have h12 : allH [] run_root_6_3 suffix565 = some suffix565 := rfl
  have h11 := prepend (f := run_root_6_3) ok_root_6_3_11 h12
  have h10 := prepend (f := run_root_6_3) ok_root_6_3_10 h11
  have h9 := prepend (f := run_root_6_3) ok_root_6_3_9 h10
  have h8 := prepend (f := run_root_6_3) ok_root_6_3_8 h9
  have h7 := prepend (f := run_root_6_3) ok_root_6_3_7 h8
  have h6 := prepend (f := run_root_6_3) ok_root_6_3_6 h7
  have h5 := prepend (f := run_root_6_3) ok_root_6_3_5 h6
  have h4 := prepend (f := run_root_6_3) ok_root_6_3_4 h5
  have h3 := prepend (f := run_root_6_3) ok_root_6_3_3 h4
  have h2 := prepend (f := run_root_6_3) ok_root_6_3_2 h3
  have h1 := prepend (f := run_root_6_3) ok_root_6_3_1 h2
  have h0 := prepend (f := run_root_6_3) ok_root_6_3_0 h1
  exact h0

theorem ok_root_6_4 : run_root_6 T4_4 suffix565 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([0, 0, 7942018947270410, 774152939007739250, 0, 8461400911291698, 21, 8646024677123330, 815150425001296310, 7717616015419610, 862056695414294442, 0, 8215119181236002, 8382210806703906, 21, 21, 0, 206778552216925810, 747236895486727674, 215961673591772738, 783415226355152306, 8743271502218354, 152568231205795818, 13, 179748158845401058, 711208098987071282, 21, 8734345930807346, 441203226973951882, 21, 8575990763084058, 378038483291453570, 8522973326625130, 0, 1940893105994720078, 1724192558106408866, 1589427617621464642] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_10 : run_root_6 T4_10 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix28 = some suffix602 := by
  have h12 : allH [] run_root_6 suffix602 = some suffix602 := rfl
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

theorem ok_root_7 : run_root T3_7 suffix602 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3291397375737732374, 0, 8264435669985938, 7795609232026458, 0, 0, 558442220107247542, 1220473155668630566, 8530185583864178, 351279587621910570, 0, 17, 17, 17, 1444861403662916862, 3336724243428678974, 0, 71536419570458582, 1044165152322100262, 8152597903809234, 53822681379772938, 503927102362360394, 440203338412203582, 1133797563758025690, 7933000587647930, 413547615834086066, 692656160162978490, 153006931538091598, 8557797239806730, 476659273544244526, 8364420891982730, 0, 1507992285395032682, 1805265272571959634, 855322780307036330, 1310168844723034042, 1125300877125490954, 17, 5, 5, 1017003611739134330, 1390820024343599266, 5, 5, 17, 17, 17, 1062065798303980418, 5, 476862159150652058, 981221362536290714, 728887541746375314, 522002339834370522, 1607000928777410650, 8108668533873610, 342070923723021122, 0, 2102494403997210434, 0, 21, 0, 0, 21, 8777811755230594, 17, 0, 459366850515244194, 17, 8662325625091658, 17, 0, 21, 8496482907559826, 21, 8566740175157354, 8311833765492986, 8390938607040938, 21, 0, 180108798676063890, 792554367248078298, 8840020128126154, 1, 450122114184255362, 17, 8875144529679802, 386851954464135218, 936255872865146738, 8672851494557330, 468154456966600162, 674888498834053298, 1143227658344077298, 8716806306961250, 8795893029951602, 17, 8637563590105442, 459094420562647202, 107672663417166290, 17, 21, 8813151198794858, 8319792902248634, 774222485586450266, 21, 8839419511928170, 21, 8549319142152506, 0, 1905022416271790654, 1598522563745551762, 1751336572927612450, 1071856314558247822, 990554420506990554, 8038292622811718, 1336749956179714054] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix717 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([3377707237290367362, 7742300916304026, 0, 0, 7857706461029722, 936448727135809542, 340886911405121542, 21, 6996208885057138, 6697389408488462, 6838470954695710] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix728 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2084346804121242290, 9, 855418534587370526, 1724085187851299474, 6759066127985306, 8152836816407726] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix734 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([17, 612232813364169386] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_11.v) T1_10 T2_11 L3 L4 L5 suffix0 = some suffix736 := by
  have h12 : allH [] run_root suffix736 = some suffix736 := rfl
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


end MUB6Joint.Seed0Native.Slab10_11
