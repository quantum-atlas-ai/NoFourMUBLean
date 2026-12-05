import MUB6Joint.FirstArithmetic.Parts.Slab09_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_2.v).add v.v) T1_9 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 13, 8879688934018334, 1098275783729794054, 8572374922685646, 1363759463359671194, 21, 1210909754887596858, 8748193737534518, 1534940229639695082, 8756680794246286, 0, 1750981070198770498, 504170068186795302, 13, 1886133039468210858, 729446806503058526, 13, 13, 1165829777721363362, 3300175360027547642, 389053522241031526, 0, 243075639930596622, 21, 278937311316520046, 21, 423334008577616942, 8423356846255050, 21, 549258841999412178, 8854091251354426, 8291398413691818, 21, 0, 1193044889967725402, 8774684835785894, 1372968972913371658, 8563578922240866, 1400333618053442306, 17, 17, 234183312940526678, 8968898927889266, 0, 13, 17, 900170176826362746, 17, 17, 13, 13, 8712855748856306, 13, 17, 17, 17, 1192895356352826338, 13, 459363192101522298, 17, 13, 13, 1238204032243796386, 2165910370703492842, 13, 13, 135042025838807882, 1373461554013669442, 3008400837479117266, 0, 17, 8819314993531162, 17, 2310343510393585942, 0, 8537010329906270, 21, 21, 21, 8870883764850110, 1184248795931184074, 8616870900943810, 17, 21, 8960325259586330, 287513501686623446, 13, 8273703333022530, 369291113102313866, 21, 8476325990898218, 2053541168859313202, 0, 17, 21, 21, 17, 21, 8362793085052970, 1152919178197365502, 0, 8390716309267790, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix104 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 21, 0, 8247816626031458, 7949256495762002, 0, 13, 0, 1345727472529706254, 1381633124187590094, 5, 5, 0, 0, 0, 1760014657614335646] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add v.v) T1_9 T2_2 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix122 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add T4_5.v).add v.v) T1_9 T2_2 T3_2 T4_5 v

theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix124 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_0 ([0, 2865149520398858634, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_4 : run_root_2_5 T5_4 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix127 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix127 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([2228138329557276986] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix128 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([0, 13, 0, 13, 1016947107470789634, 13, 13, 935715188410903566, 0, 665719113186544586, 647810267751435122, 1052861555104607178, 1079971113690057626, 5, 683777491834534562, 13, 13, 13, 1246542727495178530, 1894757608903444842, 1759719988188949526, 1561315314156661562, 2988345315590928230, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_5_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_5.l T5_11.l suffix153 = some suffix154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_5.l T5_11.l ([989890325560454486] ++ tail) = some tail from by
      intro tail
      rfl) suffix154
  | decide +kernel

theorem ok_root_2_5_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_5.l T5_11.r suffix154 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_5.l T5_11.r ([431250458646073326] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_2_5_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_5.r T5_11.l suffix155 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_5.r T5_11.l ([0, 13, 665824666570165886, 1007983888798100822, 656940612592332566, 656747098420825374, 170543056911453878, 638838252993998134, 62658975977058126, 1143021509252099422, 13, 1192649066099944870, 13, 818815112815807814, 1165565895509101554, 827989437875465590, 13, 1061956715523436134, 13, 1116105464050503454, 1052887943492259086, 710693536833482406, 1079997502060834118, 710860662458093414, 1543753914822241726, 13, 1246410786467614030, 13, 1318600321833553318] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_2_5_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_5.r T5_11.r suffix184 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_5.r T5_11.r ([0, 8238055543746478, 89399846293553150, 9, 5, 1, 854558852309364734, 989604453211467734, 1255400703171026942] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_2_5_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.r T4_5.l T5_11.l suffix193 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.r T4_5.l T5_11.l ([0, 242433525014916334, 8105967889919342, 13, 9, 728567197796568254, 233109666453212750, 242152049879358582, 7573898651290894, 13, 908407718201806046, 872414105320713010, 367720676543171702] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_2_5_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.r T4_5.l T5_11.r suffix206 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.r T4_5.l T5_11.r ([6545092011585094] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_2_5_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.r T4_5.r T5_11.l suffix207 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.r T4_5.r T5_11.l ([0, 161474284821720294, 8176456851115358, 53572611693104326, 8290986390138158, 8158855891299186, 21, 8264580772670130, 7957340420836106, 800765529733598098, 296476721167650030, 791925456279784218, 179682198161099974, 251440724643195530, 9, 125647798450071890, 8203129231346162, 701642356963306710, 143231187843116750, 683786288002387174, 0, 296723010921450710, 8325904356773542, 233839741838519534, 8457974508662470, 8492798096182242, 21, 8598454216108970, 8176980644088974, 602871028735445994, 17535019020693118, 576007760611994594, 8712640756444830, 206686203098614562, 8238098477501518, 125814923843996394, 8378990550944790, 773823095984721302, 1, 755949434837708246, 683566917966729214, 404607091486895374, 8009227417513886, 332734215268199726, 8158941202788310, 1043951112897940646, 710623168038825894, 1053090253455666366, 773814411845054462, 728769507843902466, 125234381578243886, 710922235017915386, 2319, 152247183015525454, 7723595323870414, 8395877604596738, 0, 21, 21, 21, 21, 8431354654902706, 7983484268472914, 8545815508126002, 8089204871555546, 21, 21, 21, 21, 8316815813065730, 7732691829615870, 8440089846913978, 7847242768026838, 21, 21, 21, 21, 305527900087622402, 7873086123166862, 215675809815444154, 2319, 8229009946450266, 7600952834787850, 8352301227301034, 2319, 1210355600994077610, 908557251741101310, 1264530737842334562, 0, 882006244844718858, 467754244453870846, 873130986985229026, 413948543503854878, 548854221813393954, 8448792854440898, 503994147433630146, 8633648288574290, 13, 9, 1134234212407405042, 837119782868683650, 845986244225149242, 9, 837137374703470778, 287909327251597810, 1273555529241103298, 1070814381465193998, 1309707471503584186, 1116035095641771638, 1025919122504575746, 629523190902762838, 1035075855298702026, 2319, 13, 1363469192591633574, 13, 1435676320227470518, 1273537937323690514, 1034741604438543282, 1309698675737930170, 2323, 863556439613819578, 259871780048120870, 863780739943999962, 0, 80629394429602002, 8150309807540610, 8782932452706338, 8291227743078602, 8378724515919650, 9, 8501998700770882, 8010246721472170, 9, 9, 413992524113028850, 152555632034064226, 9, 9, 8739115716736154, 9, 665719113446828514, 8061713021119442, 629883830465956194, 2319, 170437503968770114, 7732572589934826, 44591801158833986, 2319, 989881529753553114, 503387217631537690, 990048655554512938, 2319, 584654320636827418, 9, 521841420465960418, 2319] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_2_5_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.r T4_5.r T5_11.r suffix364 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.r T4_5.r T5_11.r ([0, 7847222043020718, 7975001568595390, 21, 9, 8238322745343518, 9, 9, 16598956571758590, 0, 1, 250945364273340414, 21, 21, 178957602733539326, 305133446760742910, 7601357050609086, 7724803008626110, 1042472000209034486, 1, 1, 673562878561841150, 1, 1371761077423595518, 1, 619510320667332606, 790691473359798270, 1748886410611400294, 7047108244917590, 0, 21, 21, 7452545065847522, 21, 21, 6881012824280782, 21, 6836448960810622, 6880927599705734, 1298175192995994982, 21, 6670251032365682, 21, 412783164743938046, 0, 161149457789075454, 566421119880404726, 5, 9, 142964467549117654, 9, 9, 9, 9, 9, 9, 9, 1272751606429589502, 1497958289491935230, 5, 664651462668394494, 1676801956422622798, 871870247228022782, 2010182935449181438, 1335968569208823806, 1633224114665693102, 5, 871930922894147310, 9, 1191722161794981446, 2181398654470855658, 1722347645239827814, 123779557309074758, 0, 9, 88622737434483146, 9, 9, 9, 9, 9, 9, 9, 9, 6880095215033846, 1235058325683445038, 178070233146670414, 1685607623044373434, 6634440274618882, 177798138379397322, 1158243037759936938, 9, 9, 1024773059313900098, 9, 9, 9, 916449732091799282, 9, 1325204862027250650] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_2_5_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.l T4_5.l T5_11.l suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.l T4_5.l T5_11.l ([1750660013214272442] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_2_5_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.l T4_5.l T5_11.r suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.l T4_5.l T5_11.r ([1714173820317871318] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_2_5_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.l T4_5.r T5_11.l suffix466 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.l T4_5.r T5_11.l ([0, 9, 1417697106438081482, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_2_5_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.l T4_5.r T5_11.r suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.l T4_5.r T5_11.r ([1867692031816924638] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_2_5_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.r T4_5.l T5_11.l suffix472 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.r T4_5.l T5_11.l ([1687090649425439426] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_2_5_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.r T4_5.l T5_11.r suffix473 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.r T4_5.l T5_11.r ([2027931386477464122] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_2_5_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.r T4_5.r T5_11.l suffix474 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_2.r T4_5.r T5_11.l ([0, 9, 13, 1089039887201012354, 9, 9, 13, 1498291308620442482, 13, 0, 9, 13, 9, 9, 9, 13, 9, 9, 13, 13, 13, 13, 9, 13, 1426633937100081610, 9, 9, 13, 1200781054808910314, 1579602392329799658, 0, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 1291684277627201306, 998906322288346978, 9, 9, 936040644939609274, 9, 13, 9, 13, 9, 9, 9, 9, 9, 13, 9, 2227522639891727786] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

theorem ok_root_2_5_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.r T4_5.r T5_11.r suffix532 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_2.r T4_5.r T5_11.r ([0, 9, 9, 9, 1750159066711751790, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_5_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.l T4_5.l T5_11.l suffix555 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.l T4_5.l T5_11.l ([1597370499680521382] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_2_5_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.l T4_5.l T5_11.r suffix556 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.l T4_5.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_2_5_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.l T4_5.r T5_11.l suffix556 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.l T4_5.r T5_11.l ([0, 13, 1, 1462636344259308918, 1282501155240267734, 1651457675673791854, 13, 1786688809604075006] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_2_5_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.l T4_5.r T5_11.r suffix564 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.l T4_5.r T5_11.r ([0, 1, 2047387947422834686] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_2_5_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_5.l T5_11.l suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_5.l T5_11.l ([1416083022888016974] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_2_5_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_5.l T5_11.r suffix568 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_5.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_2_5_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_5.r T5_11.l suffix568 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_2.r T4_5.r T5_11.l ([0, 1165262429587549414, 836270958513319702, 1210434765043051822, 0, 1, 1264539532811448046, 1, 944687202505305614, 1, 935838332681686646, 1151295135114604542, 1462508800868691326, 1, 1525660350553796038, 1687328657592094718, 1228339212482088182, 1124316865534185470, 1264504348766702878, 2319, 1, 1, 1579408910298759166, 1, 1, 2029724858634071822, 1, 1741380133525098014, 1, 1849563281303228054, 2272023016129138686, 791349311365741670, 106274402734571294, 773559212918078550, 0, 530400017378557270, 313554961221709822, 458535937143913870, 430719237794566142, 8017696750631966, 7117110961749366, 8141005068786626, 7196589088226614, 890600026889468950, 367694390190026750, 2319, 2319, 413262447097068242, 7160688144604382, 2319, 2319, 1160442169622281926, 1, 1192099307977301870, 1722390755322605566, 5, 836200871975976294, 1042004335736111102, 1480136170833018214, 1713338884679397374, 1570313716161215918, 1983537630530965502, 1106293421464443966, 1014858661421137918, 1142445389228538918, 2319, 13, 1480048211067809078, 1687627209846180786, 0, 13, 1678347331740561246, 1732759962983517350, 1840582514207035390, 1480470423097043946, 1381048183825878758, 1534632365763808226, 2319, 13, 13, 13, 2065718472521494046, 13, 1687257774408535310, 1768744779839580858, 2323, 13, 13, 2587485641342046206, 1948501736204127478, 2227021474624319486, 2083688889635917102, 2515234550345535486, 13, 2785722666091098110, 13, 2416225186801381054, 13, 2785502763757498246, 1381083368299551458, 1132716886227754086, 1480356073938557514, 0, 1210280833876826866, 2319, 2319, 2319, 827510050166151554, 7248014061566930, 2319, 2319, 1471419243721378266, 2188947339520609682, 2323, 2319, 1174199260744661066, 1491017722374470282, 2351, 2319, 1750299372210576414, 1938491893955366910, 2339, 2319, 1462016219677366994, 1334490463092014854, 1552202561207720554, 2319, 1975435373373930226, 2244815722254257606, 2119629726127618738, 2323, 1759201018793982346, 1902119938537651154, 1894405764495849682, 2323, 1741556055268154814, 1930047996232953854, 1525119390154808582, 1739832776292474878, 13, 2461322755382546102, 17, 2119365843085736666, 3472280202010652222] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_2_5_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_5.r T5_11.r suffix712 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_2.r T4_5.r T5_11.r ([0, 0, 1, 1, 1, 1956341155525324798, 1, 1, 17, 0, 1217478687366623230, 104443870172868606, 1190342148392267774, 941813445032857598, 2368928423272783694, 5082452835938302, 94812458414690302, 2017665408094026790, 1, 17, 1, 2720709183029096446, 2413937197173296670, 1560005083877978110, 0, 1, 2379960420192174078, 1, 1884282883528577022, 2190484089822986238, 1, 2253938044431114238, 2569163960629043198, 1, 2055427954905620478, 2460673198770200574, 2937242778339384654, 1, 1, 1, 1, 1, 17, 3450643153375084542, 1, 2846871495651630630, 1242998917300645574, 0, 1361329074845528062, 2319, 2639381543616781662, 220920709543308990, 2319, 2332873324646243034, 1523277693952434174, 17, 2319, 2846687572275502058, 1216822710934137538, 17, 2319, 2603089139494812010, 17, 3152729163292684286, 1, 17, 2319, 17, 17, 2323, 17, 17, 2323, 17, 2774225169052195458, 17, 3441178316765679614, 3251605976815733346] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_5_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_5.l T5_11.l suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_5.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_5_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_5.l T5_11.r suffix790 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_5.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_5_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_5.r T5_11.l suffix790 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.l T4_5.r T5_11.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_2_5_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_5.r T5_11.r suffix792 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.l T4_5.r T5_11.r ([2929433235878993462] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_5_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_5.l T5_11.l suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_5.l T5_11.l ([2397427937594640866] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_2_5_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_5.l T5_11.r suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_5.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_2_5_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_5.r T5_11.l suffix795 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_2.r T4_5.r T5_11.l ([0, 13, 13, 0, 13, 13, 13, 13, 2101650512995699530, 13, 13, 13, 13, 13, 13, 1911584535438256682, 2065595327430277250, 0, 13, 1678136226481760770, 1786715198261741634, 2323, 1471366467574617922, 1272697911392704378, 1534566395981182490, 2323, 13, 13, 2128575354320160650, 13, 9, 13, 1858289008655774654, 13, 2452069266404166570, 13, 3918839768697633530, 13, 2262575034855217514, 2155561766618675058, 2323, 13, 13, 13, 13, 13, 13, 2956173358275081650, 13, 2974337290918790698, 13, 13, 3608100189928716658, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_2_5_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_5.r T5_11.r suffix849 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_2.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_2.r T4_5.r T5_11.r ([0, 2244305550732406262, 2973871098389004014, 3396160833699453874, 2405165158723897970, 0, 1973975980080090246, 9, 2323, 3017885643410774682, 9, 9, 2323, 9, 9, 2676792917885085794, 9, 9, 9, 9, 9, 17, 3940655930107022678, 17, 17, 2323, 17, 4309950387312642874, 17, 17, 3733490554334226058, 17, 3305649663449634882, 3343175261570972266, 9, 3544822648973960658, 9, 3602885150639222066, 3859591412171531922] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_5_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add T4_5.v).add T5_11.v) T1_9 T2_2 T3_2 T4_5 T5_11 suffix152 = some suffix888 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_2 T3_2 T4_5 T5_11 suffix153 = some suffix888
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix555)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix193)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix154)
            · exact ok_root_2_5_11_b0
            · exact ok_root_2_5_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix184)
            · exact ok_root_2_5_11_b2
            · exact ok_root_2_5_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix207)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix206)
            · exact ok_root_2_5_11_b4
            · exact ok_root_2_5_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
            · exact ok_root_2_5_11_b6
            · exact ok_root_2_5_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix472)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
            · exact ok_root_2_5_11_b8
            · exact ok_root_2_5_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
            · exact ok_root_2_5_11_b10
            · exact ok_root_2_5_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix473)
            · exact ok_root_2_5_11_b12
            · exact ok_root_2_5_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix532)
            · exact ok_root_2_5_11_b14
            · exact ok_root_2_5_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix790)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix556)
            · exact ok_root_2_5_11_b16
            · exact ok_root_2_5_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
            · exact ok_root_2_5_11_b18
            · exact ok_root_2_5_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
            · exact ok_root_2_5_11_b20
            · exact ok_root_2_5_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix712)
            · exact ok_root_2_5_11_b22
            · exact ok_root_2_5_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix793)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix790)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix790)
            · exact ok_root_2_5_11_b24
            · exact ok_root_2_5_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
            · exact ok_root_2_5_11_b26
            · exact ok_root_2_5_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix795)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix794)
            · exact ok_root_2_5_11_b28
            · exact ok_root_2_5_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix849)
            · exact ok_root_2_5_11_b30
            · exact ok_root_2_5_11_b31

theorem ok_root_2_5 : run_root_2 T4_5 suffix124 = some suffix888 := by
  have h12 : allH [] run_root_2_5 suffix888 = some suffix888 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add T4_6.v).add v.v) T1_9 T2_2 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix888 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([0, 1812710612640209850, 5, 3607796398054972090, 3600183232642947466, 4283142519715272458, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix895 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_10 ([0, 0, 1399726687098858502, 0, 1116158240207317850, 648012577405073906, 1588869075531753986, 1318846612003641346, 2381555386901218858, 1993951148933450798, 3440442681560130722, 2805000646618482722, 2642460699341539322] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_2_6_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_6.l T5_11.l suffix909 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_6.l T5_11.l ([0, 1062159025654623622, 5, 612018965293665614, 8914967802933214, 351277024113622878, 1228783416042793914, 864343690411273654, 17, 1426792265436646822, 1237861026420289534, 5, 1143215022426803598, 828147929756200958, 1238107273597873678, 1175057505895624702, 1724038637312781902, 1624897872684231702, 1480984994998693414, 17, 1787757534997126974] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_2_6_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_6.l T5_11.r suffix930 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_6.l T5_11.r ([0, 5, 5, 5, 1160852430381506558, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_2_6_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_6.r T5_11.l suffix938 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_2.l T4_6.r T5_11.l ([2715430290473360470] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_2_6_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_6.r T5_11.r suffix939 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_2.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_2.l T4_6.r T5_11.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_2_6_11_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.l.l suffix941 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.l.l ([8774230097718374] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_2_6_11_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.l.r suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.l T5_11.l.r ([8475961949105390] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_6_11_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.l.l suffix943 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_2_6_11_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.l.r suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.l T4_6.l.r T5_11.l.r ([8801790859709638] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_2_6_11_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.l.l suffix944 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.l.l ([8431946965928394] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_2_6_11_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.l.r suffix945 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.l T5_11.l.r ([8115979257203282] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_2_6_11_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.l.l suffix946 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_2_6_11_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.l.r suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_2.r.r T4_6.l.r T5_11.l.r ([8353877327677866] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_2_6_11_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.l.l suffix948 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.l.l ([783217324204468850] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_6_11_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.l.r suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.l T5_11.l.r ([126096545624017990] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_6_11_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.l.l suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_6_11_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.l.r suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.l T4_6.l.r T5_11.l.r ([702558079216736970] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_6_11_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.l suffix951 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.l ([36024544152807290] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_2_6_11_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.r suffix952 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.l T5_11.l.r ([8564151372499018] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_2_6_11_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.l suffix953 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_2_6_11_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.r suffix953 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_2.r.r T4_6.l.r T5_11.l.r ([153119762456749714] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_02
