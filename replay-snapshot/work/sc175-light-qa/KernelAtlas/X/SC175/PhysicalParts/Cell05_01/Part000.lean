import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_1.v).add v.v) T1_5 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1079345913014524338, 7682758319970914, 52455499219647242, 1087693757312146266, 7075725191588466, 6768308905253826, 1982023640523019506, 21, 7013538754693698, 6433637575563418, 2947450224127252426, 7425873168918746, 4610182590211699922, 4159558048442947674, 2209789680257404886, 4132476170966931226, 4609830101985630610, 3537771028477782762, 2857815445524499434, 2336101576148238238, 3961365502407744042, 3898287697101880374, 2966007389789555774] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix23 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 1819726928035657754, 0, 131919147398986090, 3499303957969290246, 3616775127981234266, 3681289384545491410, 7214964177775090, 88787770825709874, 1336510735160152070, 0, 3717802962481496070, 4608916107495441206, 3424635680228149746, 0, 0, 1948221267979018046, 5, 2245519410600414710, 1183189701185060862, 2695685859340607382, 1885496546980569086, 0, 4320871913821904902, 4608459067257627786, 3906045851773577698, 0, 2848438811246706230, 3289378321732739030, 2803569940091440098, 3091580413992750246, 0, 2506871155000875978, 4608103169305285994, 4481983237111872122, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_1.v).add T3_2.v).add v.v) T1_5 T2_1 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix62 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([2828267054759013258] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix63 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([4938828958075330, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix66 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix66 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix67 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix69 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([134350731682459654, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix71 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 1201705392419513926, 530550249146975522, 7993426962311090, 4346576181003642570, 0, 2578495512066034194, 2587520304316712306] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_1.v).add T3_2.v).add T4_9.v).add v.v) T1_5 T2_1 T3_2 T4_9 v

theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.l suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.l ([1614594715762564678] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.r suffix81 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.l suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.l ([2397711409543650694] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.r suffix82 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.l T4_9.r T5_0.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.l suffix83 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.l ([0, 1505885099374156650, 808522584856468298] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.r suffix86 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.l suffix86 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.l ([2333320298415267230] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.r suffix87 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.l T3_2.r T4_9.r T5_0.r ([1425084402831989990] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.l suffix88 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.l ([0, 2119928795330824770, 683963302681811874, 2461533863873568270, 1327032971177237950, 1930786776793794618, 557704806211565898, 2380135240372182230, 1123922267672607754, 13, 1705989055366818306, 2839801047216458442, 1984732844925242686, 2615069667024291714, 1337107302889973754, 0, 13, 2741469523954623938, 3442940349396781210, 3046869873211632098, 387, 387, 503, 387, 13, 13, 13, 3362042681737504802, 387, 387, 387, 387, 13, 2651894511082275638, 13, 2867464760505116258, 3092785479203259198, 503, 503, 503, 13, 13, 13, 13, 387, 13, 503, 0, 1445220924181542442, 260837516939106250, 1381312961632542062, 593079530244021234, 387, 387, 387, 503, 2642500283156055442, 1447, 2281737323778510194, 1447, 387, 387, 387, 243, 1697528202459653006, 765381069272061138, 1670137185967789842, 773799299250133082, 1625444490725614302, 720327669790913586, 503, 503, 2579907285662868230, 1562640021474951950, 2777524709143594482, 1472409578993563210, 387, 1499572313678586462, 503, 1625038611894500498, 2515868035265763578, 1570412413025524090, 13, 2246245089008278138, 1859560413546677434, 2984224099172812738, 2138334860849887282] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.r suffix175 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.l T5_0.r ([0, 728213580821830894, 520986777620585510, 359651614048395110, 8784646486325570, 0, 44269764784167138, 295825036697148298, 133704572496517986, 8205903652255858, 7977471194585386, 214725230864636730, 52622307302054706, 1447, 8276100371437810, 1447, 7814648652938178, 1447, 8223444064057482, 1447, 7753196269321034, 485349746202908930, 179764623262619090, 413292298244200594, 260077869537958178, 567451366898160762, 431930322146301938, 215380119294843106, 522406772108342238, 8768600613664194, 359855385080764202, 161337069828839538, 8020691161209950, 981184002901678370] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.l suffix209 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.l ([0, 2811953398738665470, 1839713681915518742, 3000568781031874558, 2244448670495817726, 2874340148311719934, 1749299088525893270, 3080987525394243582, 2243974111019671550, 3172548449926843686, 2416296028770492414, 3608641346980999166, 2757910713225625598, 0, 3833865111087844414, 503, 4040059206083391486, 3198265317174022142, 503, 503, 503, 503, 13, 3672096164174064410, 13, 4175465780779741022, 503, 503, 503, 243, 3555398398744193378, 3253815553870474058, 4049725631932517870, 3405746902914076670, 503, 503, 503, 503, 13, 3452026713379702938, 13, 3825060221838420986, 503, 503, 503, 503, 0, 2064277910365929470, 943366732708323278, 2360992564268658686, 243, 503, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1867139376555760966, 1070144431258082290, 2244281415686914046, 1353044717973020438, 503, 503, 503, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3806100879310295038, 3109077255151329278, 2866568203318861286, 5, 2866225666993429638, 1983996236658645946, 3090632227193626246, 5, 3145922676717464442, 2606018487554121310, 3564168103637077606, 2911454828419006462, 3370873959990258354, 2605807862726794454, 4049857574324707086, 2992071540834574190] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.r suffix304 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.l T4_9.r T5_0.r ([0, 5, 1132834340560969094, 1623181479271997054, 1308860551245578238, 1929689165600325630, 0, 565399122358574598, 349420094826224950, 1, 1, 484255344634109414, 286308256249290014, 243, 529010209142611702, 243, 232361577032982158, 243, 243, 243, 243, 243, 243, 718943396214872946, 5, 655857963122039594, 466786184027183874, 243, 5, 243, 457980959921281914, 243, 243, 243, 243, 243, 243, 466829541336161926, 0, 1, 243, 1, 243, 243, 243, 243, 243, 5, 243, 243, 243, 243, 243, 1141736299435138990, 5, 5, 0, 5, 5, 5, 917870515283040418, 243, 243, 584393856645077162, 243, 243, 5, 243, 5, 2028891709550632358, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_2_9_0_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix376 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l ([1759483599625962946] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_2_9_0_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix377 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r ([386436645912172290] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_2_9_0_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix378 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l ([0, 503, 503, 503, 387, 387, 503, 387, 387, 387, 387, 387, 503, 503, 503, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_9_0_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix395 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 503, 503, 503, 503, 503, 503, 387, 387, 387, 503, 387, 387, 387, 387, 503, 503, 503, 503, 503, 503, 387, 503, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_2_9_0_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix420 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_2_9_0_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix421 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r ([152153283791656114] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_2_9_0_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix422 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_2_9_0_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix428 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_9_0_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix442 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_2_9_0_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix457 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_2_9_0_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix482 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_2_9_0_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix515 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_9_0_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix548 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l ([2507273779938885822] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_9_0_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix549 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_2_9_0_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix565 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_2_9_0_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix592 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_9_0_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix625 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_9_0_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix625 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_9_0_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix625 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l ([2407562407603558010] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_2_9_0_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r ([1345206490364933994] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_9_0_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_9_0_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_9_0_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix627 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_2_9_0_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r ([1236962250670388506] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_2_9_0_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l ([2750859353985655190] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_2_9_0_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r ([1751430703449825830] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_2_9_0_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l ([3146388870683919586] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_2_9_0_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix632 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 503, 1053611531323486758, 503, 503, 387, 503, 503, 503, 387, 1652677340751495310, 503, 503, 387, 387, 387, 387, 503, 503, 503, 503, 503, 1769612644338237742, 9, 1796625591854104582, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_2_9_0_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_2_9_0_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r ([1652246598355951622] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_2_9_0_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l ([3119235993176023398] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_2_9_0_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix662 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 9, 503, 503, 503, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.l suffix375 = some suffix682 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.l suffix376 = some suffix682
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix377)
            · exact ok_root_2_9_0_b12_b0
            · exact ok_root_2_9_0_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
            · exact ok_root_2_9_0_b12_b2
            · exact ok_root_2_9_0_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_2_9_0_b12_b4
            · exact ok_root_2_9_0_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_2_9_0_b12_b6
            · exact ok_root_2_9_0_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix482)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_2_9_0_b12_b8
            · exact ok_root_2_9_0_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix515)
            · exact ok_root_2_9_0_b12_b10
            · exact ok_root_2_9_0_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix549)
            · exact ok_root_2_9_0_b12_b12
            · exact ok_root_2_9_0_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_2_9_0_b12_b14
            · exact ok_root_2_9_0_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_9_0_b12_b16
            · exact ok_root_2_9_0_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_2_9_0_b12_b18
            · exact ok_root_2_9_0_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_9_0_b12_b20
            · exact ok_root_2_9_0_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
            · exact ok_root_2_9_0_b12_b22
            · exact ok_root_2_9_0_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_2_9_0_b12_b24
            · exact ok_root_2_9_0_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_2_9_0_b12_b26
            · exact ok_root_2_9_0_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_2_9_0_b12_b28
            · exact ok_root_2_9_0_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_2_9_0_b12_b30
            · exact ok_root_2_9_0_b12_b31

theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.r suffix682 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_1.r T3_2.r T4_9.l T5_0.r ([0, 8064663695227010, 124617676428417882, 7348464887675346, 8582886010677010, 8161360098621594, 0, 387, 7942329759684826, 387, 7551203974118130, 387, 7898383629252746, 387, 7498461759060642, 387, 8170753380186154, 387, 7682922006125274, 387, 387, 387, 387, 53725548148430138, 8355617739699922, 503, 161011983586433242, 387, 8329263795320434, 387, 43953706546239618, 387, 8733506410812754, 387, 62266828788865018, 387, 387, 387, 387, 7867012936678122, 8398640378135842, 21, 0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387, 8294105167992346, 387, 503, 387, 21, 387, 503, 387, 387, 387, 387, 387, 387, 387, 387, 7717694062066042, 782406748592937098, 341151219202397882, 639403313339355998, 0, 423169912056501078, 503, 341419602665805578, 396165983787823814, 503, 233394887414781586, 954673059829879246, 288211465406731030, 738359849464935334, 278799933333575026, 387, 261207545727971982, 387, 170792836046787778, 503, 1098629969770762846, 495209956857918342, 1202353378429956198, 503, 486211613825839854, 188499083143419978, 486298982051561718, 0, 351147657009664574, 503, 503, 9, 503, 503, 387, 225178834591674894, 387, 387, 387, 387, 387, 387, 503, 503, 1193337477529608198, 503, 477213262203834958, 9, 503, 503, 8355437418403426] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_2_9_0_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l ([2963374880780976038] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_2_9_0_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r ([1356408392138497518] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_2_9_0_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l ([3071461846244261598] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_2_9_0_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r ([2243319283159523326] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_2_9_0_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.l suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.l ([2756210036220963842] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_9_0_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.r suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.l T5_0.l.r ([1342652714965802478] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_2_9_0_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.l suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.l ([2927346975862279350] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_2_9_0_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.r suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.l T3_2.r.r T4_9.r.r T5_0.l.r ([2260815077211422430] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_2_9_0_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.l suffix817 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.l ([0, 503, 387, 503, 503, 387, 387, 503, 503, 387, 387, 503, 503, 387, 387, 503, 387, 503, 503, 503, 503, 503, 387, 503, 503, 503, 387, 503, 503, 387, 387, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_2_9_0_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.r suffix850 = some suffix883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.l T5_0.l.r ([0, 387, 387, 503, 243, 387, 387, 503, 503, 243, 243, 243, 243, 387, 243, 243, 243, 503, 503, 503, 243, 387, 387, 503, 503, 243, 243, 243, 243, 387, 243, 243, 243] ++ tail) = some tail from by
      intro tail
      rfl) suffix883
  | decide +kernel

theorem ok_root_2_9_0_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.l suffix883 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.l ([3769518645673922206] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_2_9_0_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.r suffix884 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.l T4_9.r.r T5_0.l.r ([0, 503, 243, 503, 503, 503, 503, 503, 503, 243, 243, 243, 243, 243, 243, 503, 243, 503, 243, 503, 503, 503, 503, 503, 503, 243, 243, 243, 243, 243, 243, 243, 243] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_2_9_0_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.l suffix917 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.l ([0, 387, 387, 503, 503, 387, 387, 503, 387, 387, 503, 387, 387, 387, 387, 503, 387, 503, 503, 503, 387, 503, 503, 387, 387, 503, 387, 387, 387, 503, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_2_9_0_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.r suffix948 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 503, 387, 387, 503, 503, 387, 387, 387, 243, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_2_9_0_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.l suffix981 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.l ([3463274566755765310] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_2_9_0_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.r suffix982 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.l T2_1.r.r T3_2.r.r T4_9.r.r T5_0.l.r ([0, 503, 503, 503, 503, 503, 503, 503, 503, 243, 503, 503, 503, 387, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 243, 503, 243, 503, 503, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_2_9_0_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l suffix1013 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.l ([2901727257120742122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_2_9_0_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r suffix1014 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.l.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.l T5_0.l.r ([1884671158180125354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_2_9_0_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l suffix1015 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.l.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.l ([3224979895318748702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_2_9_0_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r suffix1016 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.r.r.v).add T5_0.l.r.v) T1_5.l.r T2_1.r.l T3_2.r.l T4_9.r.r T5_0.l.r ([2298263717856419030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_01
