import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_2.v).add v.v) T1_3 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1902683293947661250, 1596289501101157250, 9, 6880300997102162, 7539655095306338, 1097871163259361378, 197098461261101546, 13, 1444116170729003786, 1777233009740483346, 4430347250746271858, 3407757819452070498, 4186958989310827370, 21, 3501981516576070322, 3961347970024086330] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3527455818087668950, 4030728489169870758, 0, 0, 1319550470053320658, 0, 80664577774983458, 953514082130156718, 0, 2850327231789544858, 2112185837385282398, 0, 2282583710042976262, 1822576868884122410, 0, 3101768816459040034, 3237048578848301062, 0, 1399744431778430646, 3326587951854626994, 3538274735117158218, 3979425239999776122, 0, 0, 4240396764392319578, 4609014506194806722, 0, 0, 4608069004656720514, 4256278224457178318, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 17, 0, 8108066435749650, 0, 8001440558590394, 0, 792403538926556178, 0, 1089245119677943814, 0, 9, 2886102145339146246, 0, 0, 9, 0, 3371289773902875026, 0, 4409840860671994730, 4066758067135315214, 0, 4607699936897927514, 4003707380228131634, 4139360630872787778] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 2684152500640811930, 17, 2585073291784702778, 2296843087674886890, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2287835921832451198, 2080670630934568222, 2413937011413335246, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2235802804271929610, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([6388979539836446, 1380496591675342030, 6863564701908566, 0, 7276689276018110, 1344639019108319230, 530401800625635326, 0, 0, 2804292518564663294, 0, 2569024569768914942, 2370268644435824638, 2947010321465839214, 1271759128089022462, 2037458346300461054, 0, 2072103884190404606, 1801448505985273214, 2703293166758817214, 2441460608796486830, 780097797761478654, 1622393462654185470, 0, 0, 0, 3037082339783494742, 2658532907386138470, 9, 9, 2371781979965182238] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add v.v) T1_3 T2_2 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix121 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([385587655443308222, 6968955401629070, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix124 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([7258710865547078, 7329303811100318, 97735840712712190] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix127 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([665100366799925246, 1849380398715379478, 0, 1975033351655923438, 1614367707828854630, 1903169443991657442, 1263622554095091710, 763389216469401598, 0, 654319187321470974, 1088071345603877458, 7216918881580474] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_4.v).add v.v) T1_3 T2_2 T3_7 T4_4 v

theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix139 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix139 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix139 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix139 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_7_4_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.l suffix141 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.l ([1715345604567584766] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_7_4_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.r suffix142 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_4.r ([0, 1947053781708439550, 1892720581348020222, 2397325366442577918, 2342996607078313982, 1560316106420396030, 1388907088322936830, 2256010887888379790, 0, 543, 543, 543, 543, 1231, 543, 543, 543, 1231, 543, 995, 543, 1231, 1231, 995, 543, 543, 543, 543, 543, 1231, 543, 543, 543, 1231, 543, 995, 543, 1231, 543, 1231, 543, 1, 1595588336067694590, 2118198680691945470, 2036861509121445886, 1245142975563235326, 1051251087900000254, 1692405128185372670, 0, 1231, 995, 995, 995, 1231, 1115, 995, 995, 1231, 1115, 995, 995, 1115, 1115, 995, 995, 1231, 1231, 995, 995, 1231, 1231, 995, 995, 1231, 1231, 995, 995, 1231, 1231, 995, 995, 1739941292824309758, 1141622602138427390, 1361753041842475006, 709399779972980734] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_7_4_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.l suffix227 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.l ([3055904811122126846] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_7_4_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.r suffix228 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.l T4_4.r T5_4.r ([0, 2892668067406376958, 2847364099491278822, 9, 0, 995, 1231, 995, 995, 995, 995, 0, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543, 995, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543, 3474018373646684038, 0, 543, 543, 995, 543, 995, 995, 543, 995, 543, 543, 995, 543, 995, 2622539724738252798, 2559216960258764798, 3135923178206294014, 3099621968524587006, 2197502429649453054, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 995, 543, 995, 543, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 3208419748344074238, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 2253254523417735166, 1895925936009419962, 0, 543, 1884073433094647806, 2442440166323924990, 1614622217890631678, 0, 543, 543, 995, 543, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 0, 995, 543, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_4_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.l suffix388 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.l ([2371815530236485174] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_7_4_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.r suffix389 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.l T5_4.r ([0, 5, 1335910062052350722, 1813545888593747094, 0, 1231, 863, 1231, 543, 863, 863, 863, 1231, 1231, 1231, 863, 1231, 863, 1231, 863, 543, 1231, 543, 1231, 1231, 1231, 1231, 543, 1231, 1231, 1231, 1580453719978284106, 5, 917154285676927994, 1300310980865039894, 0, 1231, 1231, 1231, 1115, 1231, 1231, 1231, 1231, 1231, 1115, 1115, 1115, 1231, 1115, 1231, 1115, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1115, 1231, 1231, 1231, 5, 1089824840002573634, 1088555207358421714, 521242203121523690, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_7_4_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.l suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.l ([3074665946523860990] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7_4_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.r suffix461 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.l T3_7.r T4_4.r T5_4.r ([0, 2976048996189020158, 0, 1231, 543, 1231, 543, 863, 863, 863, 1231, 543, 995, 543, 1231, 863, 1231, 863, 1231, 543, 543, 543, 543, 1231, 543, 995, 543, 1231, 1231, 1231, 0, 543, 863, 995, 995, 995, 1231, 3691298035803767814, 543, 543, 995, 1231, 0, 863, 863, 1231, 863, 863, 863, 1231, 1231, 3139004696167694398, 2219346746659299326, 0, 995, 995, 995, 995, 1231, 863, 1231, 995, 995, 995, 995, 995, 1231, 1115, 1231, 995, 995, 995, 995, 995, 1231, 1231, 1231, 995, 995, 995, 995, 995, 1231, 1115, 1231, 995, 3083268104812399702, 0, 995, 995, 995, 1231, 995, 995, 995, 995, 995, 995, 1231, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 0, 1231, 863, 1231, 863, 863, 863, 1231, 1115, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 1231, 0, 1231, 1231, 1231, 13, 1231, 1231, 1231, 1231, 0, 543, 543, 543, 543, 1231, 543, 2517510095827476038, 0, 1231, 995, 995, 543, 1231, 995, 995, 995, 995, 995, 1231, 995, 995, 995, 0, 995, 995, 995, 995, 995, 995, 995, 995, 954760865780086090, 1706860916673471522] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_4_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.l suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.l ([1551913746556715006] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_7_4_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.r suffix636 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.l T5_4.r ([0, 1, 1, 1775757992174161918, 1, 826158711281573886, 1524373866163572734, 0, 1115, 1115, 995, 995, 1115, 1115, 1115, 995, 1, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1, 1, 995, 995, 1231, 1115, 1231, 995, 1, 1115, 1115, 1, 1115, 1, 1, 1181959531535806462, 1, 367231392436338686, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_7_4_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.l suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.l ([2155456719509794814] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_7_4_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.r suffix680 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.l T4_4.r T5_4.r ([0, 1, 2289114980083134462, 2847534309607755774, 2181836911018807294, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 2893316776008282110, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1, 2631484239466016766, 1992782058876719102, 1794430461898862590, 13, 2550990127609024478, 1532915515865681918, 2100289388278886398, 1245449807675584510, 868255248267149310, 1152623464467513342, 736516627571847166, 1443475313624412158] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_7_4_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.l suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.l ([1651405973040209918] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_7_4_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.r suffix760 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.l T5_4.r ([0, 827187270820830630, 529914863355436310, 764579919236702198, 0, 1115, 1115, 1115, 1115, 1231, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1231, 1115, 1231, 1115, 1231, 1231, 1115, 1115, 7559467407285566, 1115, 1115, 729580395145926338, 791447108716044286, 89022280331698174, 558355167339518090, 7941526458023150, 7839967712034102] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_7_4_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.l suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.l ([2218876044114857710] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_4_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.r suffix798 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.l T2_2.r T3_7.r T4_4.r T5_4.r ([0, 1858790384366595774, 0, 1115, 995, 995, 995, 1115, 1115, 1115, 995, 1115, 1115, 1115, 995, 1115, 1115, 1115, 1115, 995, 995, 995, 995, 1231, 1115, 1231, 995, 1115, 995, 995, 995, 1231, 1115, 1231, 995, 2686907357549825010, 0, 995, 995, 995, 995, 1231, 995, 995, 995, 995, 995, 13, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 13, 995, 995, 1544730566045451586, 2417566592308250066, 1804518490545753590, 1381356047760502198, 2380680175435524890, 1481345636041779034, 13, 296557418580918270, 0, 1231, 995, 995, 995, 1231, 995, 995, 995, 995, 1115, 995, 995, 995, 702222924846051326, 567450851267335874, 1310543548362663394, 8124784190520894, 818779928049528478, 270212803506968674, 1116721191933593546] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_4_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.l suffix890 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_4_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.r suffix890 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_4_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.l suffix890 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_4_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.r suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.l T4_4.r T5_4.r ([1642242309818093566] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_7_4_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.l suffix891 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_7_4_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.r suffix891 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_7_4_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.l suffix891 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_7_4_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.l.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.l T3_7.r T4_4.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_7_4_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.l suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_7_4_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.r suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.l T5_4.r ([7558449056509566] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_7_4_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.l suffix893 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_7_4_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.r suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.l T4_4.r T5_4.r ([692980239463395326] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_7_4_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.l suffix894 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_7_4_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.r suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.l T5_4.r ([8064104782814798] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.l suffix895 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.r suffix895 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_3.r T2_2.r T3_7.r T4_4.r T5_4.r ([0, 8222330724408790] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_3 T2_2 T3_7 T4_4 T5_4 suffix140 = some suffix897 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_2 T3_7 T4_4 T5_4 suffix141 = some suffix897
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix142)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix461)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix760)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.l suffix898 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.l ([0, 1829323032872914942, 1738846754961870846, 2279585894511644670, 2216104886181736446, 1235442048476561254, 1262278928380140926, 0, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1505186764859707390, 1387715251735638014, 1955458371131527166, 1855983715845328894, 780692535051288574, 618255385883426550, 0, 1115, 47, 543, 47, 1115, 47, 543, 47, 1115, 1115, 995, 995, 1115, 1115, 995, 995, 1231, 543, 543, 543, 1231, 543, 543, 543, 1059687047269187582, 1050574363600932862, 995, 995, 1115, 1115, 995, 995, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1023451688059645950, 47, 47, 47, 47, 47, 47, 47, 1640563343021690878, 1514124264542359550, 718214186911645254, 736035071417056502, 1015284635913477878, 1051119919037443342, 1235379865399996414, 1077450739591745534, 42779796241014630, 87613482400882158, 348874839224270846, 276588744412175998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.r suffix1055 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_4.l T5_5.r ([0, 1693670115798413022, 2125707790363275110, 1253174972220033986, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 991794670443873666, 1693397178999001086, 645180226725555446, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 924170306906630794, 1496030701397274254, 1060012769225911130, 1023975176273627570, 339507197917924486, 321475207373744826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_7_4_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix1128 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l ([2784032530379222910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_7_4_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r ([2720692169469153014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_7_4_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix1130 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l ([3135559042163248694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_7_4_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r ([3081278627001232822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_7_4_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix1132 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l ([0, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_7_4_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix1165 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_7_4_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix1198 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

theorem ok_root_7_4_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix1228 = some suffix1261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r ([0, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 47, 47, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1261
  | decide +kernel

theorem ok_root_7_4_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix1261 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l ([2495828250817925118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_7_4_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix1262 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r ([2414350427591413758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_7_4_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix1263 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l ([3063290015475412942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_7_4_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r suffix1264 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.r ([2990942493965291334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_7_4_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l suffix1265 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.l ([0, 543, 47, 543, 543, 543, 47, 543, 543, 995, 995, 995, 995, 995, 995, 995, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 995, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_7_4_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r suffix1298 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_7_4_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l suffix1331 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.l ([0, 543, 543, 995, 543, 543, 543, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 995, 995, 543, 995, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_7_4_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r suffix1364 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.l.r T3_7.l.r T4_4.r.r T5_5.l.r ([0, 543, 47, 543, 543, 47, 47, 543, 47, 995, 47, 995, 995, 543, 47, 995, 995, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

theorem ok_root_7_4_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l suffix1397 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.l ([2171934926887006126] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_7_4_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r suffix1398 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.l T5_5.l.r ([2081612529156476726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_7_4_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l suffix1399 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_7_4_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.l T4_4.r.r T5_5.l.r ([2559208975461830086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_7_4_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l suffix1401 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_7_4_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r suffix1429 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.l T5_5.l.r ([0, 543, 47, 543, 543, 543, 47, 543, 47, 543, 47, 543, 47, 47, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_7_4_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l suffix1462 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_7_4_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r suffix1478 = some suffix1507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.l.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.l T3_7.l.r T4_4.r.r T5_5.l.r ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1507
  | decide +kernel

theorem ok_root_7_4_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l suffix1507 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.l ([1766707477373333502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_7_4_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r suffix1508 = some suffix1509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.l T5_5.l.r ([1631270004338970622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1509
  | decide +kernel

theorem ok_root_7_4_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l suffix1509 = some suffix1510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.l.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.l.r T3_7.l.l T4_4.r.r T5_5.l.l ([2352122192367701974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1510
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
