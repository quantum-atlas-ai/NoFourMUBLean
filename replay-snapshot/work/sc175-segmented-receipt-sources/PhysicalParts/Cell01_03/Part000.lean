import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_3.v).add v.v) T1_1 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2677618683913178550, 2542800966471724478, 8617158513150402, 1026464480229919130, 1143522886051908146, 13, 17, 2805739120503528282, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 2560674626839686206, 13, 1966261049038711934, 1751712788320799982, 2643407024706284506, 0, 0, 1670619962741738982, 558442383902392318, 0, 1274188846956548038, 2219161916685814982, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 647494500974694398, 8036993156361982, 8212279932153398, 0, 1237241124698066942, 368236375178850302, 935552845706391550, 350085521795813374, 440688664535453422, 0, 542024055548862358, 2128452207982062354, 0, 0, 738077536980536814, 0, 0, 26719662023045118, 801249965013463038, 8423789396168654, 692759092026118142, 8222474578357790, 440488547350023766, 8072761329511838, 8204290005561158, 8353137201696286, 0, 1994263409091104198, 1426633934806486966, 440514033937764350, 558019748889255446] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 21, 21, 0, 7975608901316254, 8124550435720630, 8045136926518702, 0, 21, 0, 1272935404398836530, 7620424073063362, 0, 8011377137176006, 7984671651187982, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 5, 7452080032639458, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([5, 1972583398014623086, 2635643726415773446, 5, 1829606556832889746] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix83 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2234854696276717566, 1342202818546630414, 0, 2036816428441829374, 1568358479120572414, 1595639818806878206, 2082352493356666878, 2198308032264273614, 2658320054960291446, 5, 0, 402028130358786770, 0, 1505850048342392150, 5, 0, 0, 1389099411169205614, 1587486476012264410, 2244807242776977406, 2713761827614514702, 0, 5, 5, 2906062014843423498, 2695265546466547970, 0, 2777208854931305666, 13, 5, 13, 0, 13, 13, 13, 13, 13, 3253938698878721454, 0, 1695335595895622750, 5, 0, 0, 0, 3508309606158559514] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add v.v) T1_1 T2_3 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix128 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 726841147014807550, 1461181441049645054, 6890022173978078, 268326211629821950, 0, 1469847974609968158, 1190386830755135254, 1015125360187120918, 645715459599871998, 2342582151335115642, 1622460373229124538, 1459446294073016318, 0, 1551024906817916926, 1090804366097317886, 2991370923593235486, 2207666145465634814, 0, 294760264876986366, 265718411486900074, 0, 772343097472716798, 819898080683573246, 304679291147254862, 1705254580732627602, 0, 13, 2668259641055562854, 0, 681999428897660286, 1181041274044546214, 6037466221690078] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_3.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_3 T3_8 T4_3 v

theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.l suffix162 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.l ([0, 556276940049993510, 871625610859711902, 394428935815573038, 1236100680241843294, 934376843991019062, 1389337386716941218, 1191257910251904134, 853444391525543142, 349102677062111038, 1069696286936919062, 745524924372634974, 7751952363593078] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.r suffix175 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.l T5_0.r ([0, 1, 1, 376633490594975742, 620639281587130366, 1, 7461741640880094, 1, 817598719815528446, 1471216933564059278, 700865794299805470, 1660649592572169162, 439428730887327742, 1, 142472810028953598, 485557724405444606, 8818208953523518, 8273980946328910, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.l suffix194 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.l ([0, 1407580182997449530, 1024853585666468866, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.r suffix198 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.l T4_3.r T5_0.r ([0, 737062215302118830, 828174153871957334, 115724131406671542, 8511067343539998, 54039523892952334, 1182962146560531362, 1895122645942393042, 1552424501901990170, 2174636093649556962, 529949555030187350, 513133286406585646, 989404677952346858, 918730103012022594, 8467657669336158, 936366099152062946, 1035665192953051194] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.l suffix215 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.l ([7066338253086302] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.r suffix216 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.l T5_0.r ([0, 1, 1, 1, 1, 7373935622836086, 188017873486704638, 7391665662717614, 1, 7984337100746038, 8651350982380926] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.l suffix227 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.l ([592648741747387662] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.r suffix228 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.l T3_8.r T4_3.r T5_0.r ([0, 7629090746674742, 8107319185632886, 43825090381467006, 8379997554003254, 8081403109870870, 7576382614621806, 0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 412970700474776678, 8687491300351118, 7514922152275446, 7896616889355886, 7682150496013630, 8125357712968982, 8081265474235550, 8809774710361166, 8213386763615234, 45032179787463410, 8309337896463534, 8415002262858722] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.l suffix272 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.l ([0, 5, 1487367757778385926, 5, 1789566569798433238, 1235968841925843970, 482836514468789986, 1407255126987537178, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 5, 2013923975511407006, 5, 1122212116913191278, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 5, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 485264131654417386, 5, 7830396057615670, 8010990213733462, 5, 5, 5, 960613667739531978, 5, 1258264903903344890] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.r suffix367 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.l T4_3.l T5_0.r ([0, 1398192428853960702, 2311468117566365354, 2149712913571511258, 2649647107341057266, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 1685613201550970878, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 0, 703, 703, 703, 703, 331, 703, 703, 703, 331, 703, 331, 703, 331, 703, 331, 703, 703, 703, 703, 703, 331, 703, 703, 703, 331, 703, 331, 703, 331, 331, 331, 703, 3235123863532599338, 2846811533461380162, 2676132912197269814, 3225434958977366670, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 2193622462286933582, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 0, 331, 703, 331, 703, 331, 331, 331, 331, 331, 331, 331, 3583229238119252590, 331, 331, 331, 331, 331, 331, 331, 703, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 1309610714195933690, 1417960987775457330, 13, 197643818675162390, 13, 71956444885932954, 1660961854553794730, 2182987984888002218, 2318329070048662722, 13, 996412783295724838, 13, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 1834706681778817986] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.l suffix589 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.l ([0, 5, 5, 1434505161177504386, 1614816220500171090, 5, 5, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 5, 584348837707725434, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_8_3_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l ([2388896656910186822] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_8_3_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r ([2969846882919779030] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_8_3_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l ([2372079110659765466] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_8_3_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r ([2885905768223584926] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_8_3_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix616 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l ([0, 703, 703, 703, 703, 331, 703, 703, 703, 331, 331, 703, 703, 331, 331, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 331, 331, 703, 703, 331, 331, 331, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_3_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix649 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_8_3_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix682 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 5, 703, 703, 5, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_8_3_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix705 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_3_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l ([2802735409350571878] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_8_3_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r ([3541096027870197866] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_3_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_3_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r ([3390124208988557318] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_8_3_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix740 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l ([0, 331, 331, 703, 703, 331, 331, 331, 331, 331, 331, 331, 3326323263235002374, 331, 331, 331, 331, 331, 331, 331, 703, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_8_3_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix772 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r ([0, 331, 703, 703, 703, 331, 703, 703, 703, 331, 703, 703, 703, 331, 331, 331, 703, 331, 703, 703, 703, 331, 331, 331, 703, 331, 703, 703, 703, 331, 331, 331, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_8_3_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix805 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l ([0, 703, 5, 703, 703, 5, 703, 5, 5, 703, 5, 703, 703, 703, 703, 5, 703, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_8_3_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix823 = some suffix856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r ([0, 703, 703, 3002758479178600454, 3164971062449745926, 703, 703, 703, 703, 3326630590307291142, 3425885172005965830, 5, 3335813411160379398, 703, 703, 719, 703, 703, 703, 5, 2895168054737842238, 703, 703, 703, 703, 5, 3129108944982782006, 5, 3111042010232090630, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix856
  | decide +kernel

theorem ok_root_8_3_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l suffix856 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.l ([1580380845120599554] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_8_3_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r suffix857 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_8_3_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l suffix858 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_8_3_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r suffix858 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.l T4_3.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_8_3_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.l ([423281608091498786] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_8_3_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r suffix859 = some suffix860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.l T5_0.r.r ([1751192176574637850] ++ tail) = some tail from by
      intro tail
      rfl) suffix860
  | decide +kernel

theorem ok_root_8_3_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l suffix860 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.l ([981482220780779266] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_8_3_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r suffix861 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.l.r T4_3.r.r T5_0.r.r ([1886493679241287002] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_8_3_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_8_3_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r suffix863 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_8_3_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_8_3_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r suffix864 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.l T4_3.r.r T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_8_3_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l suffix865 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.l ([1796483258842534962] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_8_3_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r suffix866 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.l T5_0.r.r ([2069355656682228174] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_8_3_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l suffix867 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.l ([2057639741397922454] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_8_3_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.r.v).add T3_8.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.r T3_8.l.r T4_3.r.r T5_0.r.r ([2516742540719387390] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.r suffix611 = some suffix869 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_3.r T3_8.l T4_3.r T5_0.r suffix612 = some suffix869
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix856)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
            · exact ok_root_8_3_0_b11_b0
            · exact ok_root_8_3_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
            · exact ok_root_8_3_0_b11_b2
            · exact ok_root_8_3_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_3_0_b11_b4
            · exact ok_root_8_3_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_8_3_0_b11_b6
            · exact ok_root_8_3_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_8_3_0_b11_b8
            · exact ok_root_8_3_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_3_0_b11_b10
            · exact ok_root_8_3_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_8_3_0_b11_b12
            · exact ok_root_8_3_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_8_3_0_b11_b14
            · exact ok_root_8_3_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_8_3_0_b11_b16
            · exact ok_root_8_3_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
            · exact ok_root_8_3_0_b11_b18
            · exact ok_root_8_3_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_8_3_0_b11_b20
            · exact ok_root_8_3_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_8_3_0_b11_b22
            · exact ok_root_8_3_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_8_3_0_b11_b24
            · exact ok_root_8_3_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix864)
            · exact ok_root_8_3_0_b11_b26
            · exact ok_root_8_3_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
            · exact ok_root_8_3_0_b11_b28
            · exact ok_root_8_3_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix868)
            · exact ok_root_8_3_0_b11_b30
            · exact ok_root_8_3_0_b11_b31

theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_0.l suffix869 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_3.r T3_8.r T4_3.l T5_0.l ([0, 763240629381524726, 132710258969350142, 1024554883575876594, 637280439864520062, 6864488026517358, 21, 6961502135856862, 99455661040991126, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 1488029889728707266, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 564660479988641270, 5095315991203562, 979220146556873774, 0, 331, 331, 331, 275, 331, 21, 275, 331, 331, 275, 275, 331, 275, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 275, 21, 7751935477251262, 21, 34378069296536606, 5683571708546306, 601805345735105186, 0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 21, 21, 0, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_8_3_0_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix988 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_8_3_0_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix1005 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r ([1262556925822713854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_8_3_0_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix1006 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_8_3_0_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r suffix1039 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.r ([0, 331, 703, 703, 703, 703, 703, 703, 703, 331, 331, 331, 703, 331, 703, 331, 703, 331, 703, 331, 703, 331, 703, 703, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_8_3_0_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.l ([268186847968325630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_8_3_0_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r suffix1072 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_8_3_0_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l suffix1073 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.l ([7127911670616022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_8_3_0_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r suffix1074 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.l T3_8.r.r T4_3.l.r T5_0.r.r ([0, 703, 703, 703, 703, 703, 331, 703, 331, 703, 703, 703, 703, 703, 703, 331, 331, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_8_3_0_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l suffix1094 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_8_3_0_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r suffix1114 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.l T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_8_3_0_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l suffix1127 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.l ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_8_3_0_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r suffix1160 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.l T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_8_3_0_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l suffix1193 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.l ([0, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_8_3_0_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r suffix1200 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.l T5_0.r.r ([1632415531371863974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_8_3_0_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l suffix1201 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.l ([0, 331, 331, 275, 331, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 275, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 275, 331, 331, 331, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_8_3_0_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r suffix1234 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_3.r.r T3_8.r.r T4_3.l.r T5_0.r.r ([0, 331, 331, 331, 331, 331, 1, 331, 703, 331, 331, 331, 331, 331, 2073768741329444150, 275, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_8_3_0_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l suffix1266 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.l ([8141855747534270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_8_3_0_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r suffix1267 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.l T5_0.r.r ([836961452825455726] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_8_3_0_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_3.r.l T3_8.r.l T4_3.l.r T5_0.r.l ([8247644542201022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_03
