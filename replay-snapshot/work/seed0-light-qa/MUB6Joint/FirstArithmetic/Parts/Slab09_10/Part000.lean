import MUB6Joint.FirstArithmetic.Parts.Slab09_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_10.v).add v.v) T1_9 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8697172479027802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1369101763384240922, 5285446437644610, 1639318011227679434, 896224692138453370, 474078507309377002, 313321051106124086, 2713193400466675378, 0, 1948232251049472846, 0, 0, 2722621923707065922, 3289687649731746010, 5, 0, 1687250882591012258, 2533539403327510802, 1480329687633569938, 1291225099239692122, 2200617130141948466, 7939629094390762, 7838224170966042, 0, 0, 2776724891909496278, 1326987397322509966, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add v.v) T1_9 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix28 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix28 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([5800224130180666] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix29 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([1702368526936443178, 1113303446365513010, 1191320281606021126] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix32 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([2514235036966852066, 0, 1911403890034135470, 2640942593726223350, 2308212680106152166, 2587224716067459078, 2119316685407130278, 0, 1849363984773693446, 1, 1228070083525152926, 7971530381874190] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_9.v).add v.v) T1_9 T2_10 T3_2 T4_9 v

theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix44 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([0, 2893214013531902950, 3441794973433861986, 3027803483836748254, 2704599252687918578, 2257089661727939958, 2830331057646081022, 3145072552922060530] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_2_9_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_9.l T5_5.l suffix53 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_9.l T5_5.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 1677190080614228278, 1159847431234330630, 2181082661757187070, 1560174869161337366, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_2_9_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_9.l T5_5.r suffix68 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_9.l T5_5.r ([0, 9, 9, 754636993835122862, 7557900934730006] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_2_9_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_9.r T5_5.l suffix73 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.l T4_9.r T5_5.l ([0, 9, 9, 9, 9, 9, 9, 2657861230324807338, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3089476194828867898, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_2_9_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_9.r T5_5.r suffix119 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.l T4_9.r T5_5.r ([0, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 367449213974852334, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1078445328584586746, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_2_9_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_9.l T5_5.l suffix165 = some suffix171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_9.l T5_5.l ([0, 1, 1, 2765957547051655190, 2298527974919577606, 1216481660466676310] ++ tail) = some tail from by
      intro tail
      rfl) suffix171
  | decide +kernel

theorem ok_root_2_9_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_9.l T5_5.r suffix171 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_9.l T5_5.r ([0, 1, 1, 1, 1, 1, 573095559526604942] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

theorem ok_root_2_9_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_9.r T5_5.l suffix178 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.l T3_2.r T4_9.r T5_5.l ([0, 3053816911028281350, 3143520622962910086, 2720815207388495982, 17, 3062454845913957530, 1, 9, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_2_9_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_9.r T5_5.r suffix187 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.l T3_2.r T4_9.r T5_5.r ([0, 2577450774798979078, 5, 1865460448777818170, 1596528193114148870, 2603570859430924694, 1847963722400657550, 1, 1, 3018113826251943942, 2568584595758379014, 9, 9, 9, 9, 1, 1621303282968252590] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_2_9_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_9.l T5_5.l suffix204 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_9.l T5_5.l ([0, 5, 268653421291419666, 1209361635303715622, 169601850424754374, 1902537144371516938, 862698340935553990, 908200563659773714, 780116556604061706, 5967771063396122] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_2_9_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_9.l T5_5.r suffix214 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_9.l T5_5.r ([0, 7515247579218734, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_2_9_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_9.r T5_5.l suffix217 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.l T4_9.r T5_5.l ([0, 5, 1015854482388425346, 2442703691891874722, 1641352688752925950, 2388538373330442306, 0, 9, 9, 9, 9, 1280042623779821498, 708608366193014378, 1711886192230070618, 1234996727607466042, 5, 133413855274474518, 5, 439297676723363046, 5, 619592144344062266, 5, 970397574227827298, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 6231610517682938, 5, 5686244587871374, 2793294613828344394, 0, 9, 9, 1684695849496378766, 9, 2062682615408384658, 2199, 2341878793789205234, 1999648756250290866, 5, 619010327094238734, 5, 690451765576867822, 5, 2203, 2000274459390385342, 2203, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 446603189199215942, 1261015746809740822, 860529292256959926, 5, 5, 5, 5, 5, 1614878075521079562, 5, 0, 5, 5, 5, 5, 5, 5, 5, 1533285426226273390, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 753424064399285806, 5, 5, 5, 5, 1360596805590784490, 9, 1891519737499147154, 1103679854878907226, 87217531357502194, 843346738365340838] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_2_9_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_9.r T5_5.r suffix330 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.l T4_9.r T5_5.r ([0, 7496276842277402, 556556250352987390, 7503831355263954, 0, 9, 9, 9, 9, 42585279342216610, 6969189506303514, 2199, 2211, 7470927038905186, 7233209490799790, 7373525813029874, 7471721708353730, 7585404934310034, 2203, 2211, 9, 9, 9, 9, 9, 9, 9, 9, 6574125276703258, 6195790524500818, 6529599384693410, 7470111315756554, 0, 9, 9, 9, 9, 2199, 2211, 2207, 2483, 6872200678710854, 7135636449652014, 105423043178364926, 6774412872642230, 2203, 2211, 2203, 2211, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5650257074412734, 6159923269946306, 437577560240606558, 5636195352227102, 0, 9, 9, 15420530319563058, 6817753272228242, 600421713422088778, 222585142306806450, 7284869132201102, 7055621226409414, 21, 7197183172348634, 7355186165435090, 6791876084681822, 7099476970408962, 9, 9, 21, 9, 9, 21, 6493813734386490, 6132804855393358, 21, 304918655580249766, 7744211915045114, 7664234646988938, 0, 295683633606303246, 7620022369852878, 367433046774783806, 7399742309482262, 754875315926342694, 7673365829835966, 2203, 2211, 5, 5, 106910500557692718, 5, 413265823038184654, 5, 539150872202976662, 6811185945468454, 6485516006891334, 6740241684627006, 6521451880627598, 6793645182082190, 6019903131901710, 6441578382917046, 5, 21, 5, 21, 5, 7048912095714878, 0, 21, 7504951623519790, 7725592431676430, 21, 7505278007414102, 7592860788190406, 21, 21, 7994079174876702, 21, 21, 6722666561473766, 21, 9, 9, 9, 21, 6160606001376294, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_9_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_9.l T5_5.l suffix470 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_9.l T5_5.l ([0, 2397432327342207678, 1812518375009738758, 753156668712952830] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_2_9_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_9.l T5_5.r suffix474 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_9.l T5_5.r ([0, 1308633524389175302, 665031794402164742, 1, 1, 6108662978716334] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_2_9_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_9.r T5_5.l suffix480 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.l T2_10.r T3_2.r T4_9.r T5_5.l ([0, 2874149559532000610, 0, 2414756232281658286, 2009704944937476350, 2711175633958696226, 2351010740721607278, 1, 1, 3458773197260358134, 3261054309028192262, 5, 1623552062330041674, 2226189961890109394, 1830172287723419258, 13, 13, 2766665923033080566, 1441160573643630314, 995594327111255402, 1819462332214249546, 1396123933192472354, 1, 2242800757099349058, 13, 699399345787475930, 1360632444751215130, 824880011156248898, 1811009999364908498, 3314657537265014834, 0, 2819261200105473834, 3251606786424374146, 2873303841382180938, 2756209985001088850, 3350686101715780762, 3377707622317892166, 17, 3296642249074730170, 2477771236290074890, 2203, 2756211294863530562, 2467980824541559162, 3189058708232033762, 3081165831263982542, 3332672115371267874, 3332672106907518290, 2071663460174285090, 1783432964007094370, 2044641338458089770, 2395922667529192970, 17, 1603290031194454826, 1076412864157809314, 1945562975549856578, 1576267711868095234, 2296844321783994466, 2026628413054486298, 17, 2260814957829933122, 2883429411398975494, 3341679443899343454, 5, 2010834976026662426, 5, 0, 5, 5, 5, 2082382035472620170, 13, 2550932945242355402, 5, 2829522803609434042, 13, 5, 5, 5, 5, 5, 1032700679019305882, 5, 1198757592524922022, 13, 1882882875381340682, 13, 5, 13, 2991480866708337986, 1864498921352198090, 1112635347022743074, 1765419076472473762, 2269822320218310282, 978525765744809978, 1333496497869937242, 2008834131392157578] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_9_5_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.l suffix577 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.l ([0, 1514858217654722566, 1, 2199, 2211, 1, 1, 1, 1, 1015988325184443366, 7753737646482054, 2211, 2211, 1, 1, 2487768201595232430, 2055862003857276934, 527650656595838050, 5650544847635438, 968624724221634090, 500654618182452642, 1, 1, 1918541575616127550, 1387195873065586726, 6126443949254386, 6547968876259026, 32475132485249130, 6081673227462634, 13, 1, 1369859546165208130, 681028705730208414] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_2_9_5_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.r suffix610 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.r ([0, 1, 7338229774340806, 213624169961615438, 79016990894715742, 1, 1, 1, 1, 7814339342132290, 8332901127299774, 7619893321737858, 1, 1, 1515834222100348934, 746166904287555590, 6195348103075034, 5676069813474738, 21, 1, 860793252293267462, 546169666091872694, 21, 6494535205267434, 1, 5932586357416502, 6468353010062334] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_2_9_5_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.l suffix637 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.l ([0, 2199, 2199, 2199, 2199, 3242792902848233478, 2820104916007399430, 3278627593031369454, 3161533582065422534, 2199, 2199, 2199, 2199, 2199, 2199, 2199, 2199, 9, 9, 1738396323530778794, 9, 2179749782546359466, 1819461640835453758, 2359893346558207562, 2107691535715808594, 590463522506467778, 23449344612804930, 1040383152311667402, 554424963027651162, 1585275718585714066, 896356831405089798, 1981591703833651026, 1513217188262438482] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_2_9_5_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.r suffix670 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.r ([0, 2211, 636970166562845954, 2219, 1163459807609353866, 2397210289813295110, 1920259291067969822, 2675830384805015862, 2217118179275043550, 2211, 2211, 2211, 2223, 2211, 2223, 2219, 2223, 9, 5701599065896810, 9, 9, 1261146902280098342, 906039366713865006, 1702367225949328506, 1279459448577848490, 6054464610175218, 6458663647185170, 5416336010775114, 6027234518051354, 203320968652821374, 5913898904835250, 806292453835486610, 95215735575115194] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_2_9_5_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.l suffix703 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_2_9_5_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.r suffix704 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_2_9_5_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.l suffix705 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.l ([0, 1, 1, 3814556300477567054, 3535869298599145478, 1, 1, 3450895934330920966, 1, 3895868281728622598, 3459704611683475462, 1, 1, 2810253897504719438, 1, 17, 2738195775219741414, 2567060453962457654, 2251949174720053254, 2666138975615534242, 2467980523451663094, 1, 3170542228157218878] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_9_5_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.r suffix728 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.r ([0, 1, 1, 3261562794020597766, 2982633925421035526, 1, 1, 1, 1, 1, 1, 3099877993904017414, 2223, 1, 1, 1, 1, 1, 1, 2540037177052205438, 5, 1, 1, 1, 5, 1847222835608768518, 1334212322322477062, 2098685225385480470, 1558648669094277302, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_2_9_5_b15_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.l suffix761 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.l ([0, 890520853719299906, 116363512687228634, 1070356898416433242, 152198795869034514, 1, 2038296643707229370, 1570335698757649302, 5, 593691978525317650, 13, 114661469706287738, 6873552901908946, 13, 574037427452380738] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_2_9_5_b15_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.r suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.r ([7744305705862070] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_2_9_5_b15_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.l suffix777 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.l ([0, 2203, 2211, 2203, 2211, 2272044019830216074, 2211, 2227, 2227, 5, 872607043150682810, 1624017464390064890, 1052473736659213202, 1975492384674289690, 1507566778664974242, 2173290008281094354, 1723396418737019018, 159152108573055994, 6477651695737610, 329580594512010606, 5888142050376838, 1289300527826032666, 654548067190671202, 1432663650283952474, 2227, 5, 7190383822011470, 871256826505600142, 33851264689249662, 619434063228672410, 1307772271284198082, 700050255995148978] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_2_9_5_b15_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.r suffix809 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.r ([0, 2211, 7905963568581026, 2211, 2211, 2211, 8390800532874158, 2211, 2211, 8452441968376706, 8293463712865074, 17301105507572982, 8205227980209230, 828064194502211450, 8910164611479530, 917951469129480338, 8822014711011626, 6784943453096570, 21, 6388887615712154, 6713896112991026, 6416431115331346, 6802702988437378, 2211, 2211, 21, 7066577112169622, 21, 7252222535285130, 7374706270710122, 6847559549713090, 7110694798756442] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_2_9_5_b15_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.l suffix841 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.l ([2010923202843811878] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_2_9_5_b15_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.r suffix842 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.r ([1407906478444519430] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_9_5_b15_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.l suffix843 = some suffix856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.l ([0, 3064404875037278806, 2875605534283235430, 3397055521060209374, 3280287386065100950, 1, 13, 2641778993162540234, 1802746069371241374, 2342276425330197986, 2000161183408800866, 2891794744372052262, 1677058695874017074] ++ tail) = some tail from by
      intro tail
      rfl) suffix856
  | decide +kernel

theorem ok_root_2_9_5_b15_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.r suffix856 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.l T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.r ([0, 2488673811682181126, 1993655723777245190, 2223, 2223, 1, 1, 1, 1, 2021051902507180894, 1418141298217992878, 2290973211016340414, 1634155750544155350, 1, 3227326109097590814, 2876388024892178438, 1262586793029739086, 357697519547719974, 2491, 302699948467835182, 13, 1, 2612931966712610822, 2226048605443158022, 13, 313558724106675578, 1159435009788126866, 331133318174737994, 13, 1722420147171525126] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_2_9_5_b15_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.l ([185465355083433098] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_2_9_5_b15_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.l T5_5.r.r ([6195781709989090] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_9_5_b15_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.l suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.l ([770123610791774074] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_9_5_b15_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.r suffix889 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.l T4_9.r.r T5_5.r.r ([5399516575471274] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_2_9_5_b15_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.l ([1279567651570008254] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_2_9_5_b15_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.l T5_5.r.r ([690365268604792838] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_2_9_5_b15_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.l suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.l ([1756412108970894418] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_2_9_5_b15_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.r suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.l T3_2.r.r T4_9.r.r T5_5.r.r ([662037597500707046] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_2_9_5_b15_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.l suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.l ([6144001666598682] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_9_5_b15_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.r suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.l T5_5.r.r ([6653349854414618] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_2_9_5_b15_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.l suffix896 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.l ([140385644320983490] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_2_9_5_b15_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.r suffix897 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.l T4_9.r.r T5_5.r.r ([6187088326330562] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_2_9_5_b15_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.l suffix898 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_2_9_5_b15_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.r suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.l T5_5.r.r ([105372795393409638] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_2_9_5_b15_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.l.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.l ([1324638831719908866] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_2_9_5_b15_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_5.r.r.v) T1_9.l.r T2_10.r.r T3_2.r.r T4_9.r.r T5_5.r.r ([284729530221454450] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_2_9_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.l T2_10.r T3_2.r T4_9.r T5_5.r suffix576 = some suffix902 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.l T2_10.r T3_2.r T4_9.r T5_5.r suffix577 = some suffix902
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix886)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix637)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix610)
            · exact ok_root_2_9_5_b15_b0
            · exact ok_root_2_9_5_b15_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix670)
            · exact ok_root_2_9_5_b15_b2
            · exact ok_root_2_9_5_b15_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix705)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
            · exact ok_root_2_9_5_b15_b4
            · exact ok_root_2_9_5_b15_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix728)
            · exact ok_root_2_9_5_b15_b6
            · exact ok_root_2_9_5_b15_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix841)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix777)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix776)
            · exact ok_root_2_9_5_b15_b8
            · exact ok_root_2_9_5_b15_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix809)
            · exact ok_root_2_9_5_b15_b10
            · exact ok_root_2_9_5_b15_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix843)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
            · exact ok_root_2_9_5_b15_b12
            · exact ok_root_2_9_5_b15_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix856)
            · exact ok_root_2_9_5_b15_b14
            · exact ok_root_2_9_5_b15_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix894)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix890)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
            · exact ok_root_2_9_5_b15_b16
            · exact ok_root_2_9_5_b15_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
            · exact ok_root_2_9_5_b15_b18
            · exact ok_root_2_9_5_b15_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix892)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix891)
            · exact ok_root_2_9_5_b15_b20
            · exact ok_root_2_9_5_b15_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix893)
            · exact ok_root_2_9_5_b15_b22
            · exact ok_root_2_9_5_b15_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix898)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix896)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix895)
            · exact ok_root_2_9_5_b15_b24
            · exact ok_root_2_9_5_b15_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix897)
            · exact ok_root_2_9_5_b15_b26
            · exact ok_root_2_9_5_b15_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_2_9_5_b15_b28
            · exact ok_root_2_9_5_b15_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix901)
            · exact ok_root_2_9_5_b15_b30
            · exact ok_root_2_9_5_b15_b31

theorem ok_root_2_9_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_9.l T5_5.l suffix902 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_9.l T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_2_9_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_9.l T5_5.r suffix903 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_2_9_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_9.r T5_5.l suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.l T4_9.r T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_2_9_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_9.r T5_5.r suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.l T4_9.r T5_5.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_2_9_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.r T4_9.l T5_5.l suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.r T4_9.l T5_5.l ([950338565951317106] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_2_9_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.r T4_9.l T5_5.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.r T4_9.l T5_5.r ([5426819942474454] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_2_9_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.r T4_9.r T5_5.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.l T3_2.r T4_9.r T5_5.l ([1657332444285995138] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_2_9_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.r T4_9.r T5_5.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.l T3_2.r T4_9.r T5_5.r ([707073034731730930] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_2_9_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.l T4_9.l T5_5.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.l T4_9.l T5_5.l ([5853318481545226] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_2_9_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.l T4_9.l T5_5.r suffix910 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.l T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_2_9_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.l T4_9.r T5_5.l suffix910 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.l T4_9.r T5_5.l ([4740776115809074] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_2_9_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.l T4_9.r T5_5.r suffix911 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.l T4_9.r T5_5.r ([5922926040197778] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_2_9_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.r T4_9.l T5_5.l suffix912 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_9.r T2_10.r T3_2.r T4_9.l T5_5.l ([789132620672140418] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_2_9_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.r T4_9.l T5_5.r suffix913 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_9.r T2_10.r T3_2.r T4_9.l T5_5.r ([6134750282851610] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_10
