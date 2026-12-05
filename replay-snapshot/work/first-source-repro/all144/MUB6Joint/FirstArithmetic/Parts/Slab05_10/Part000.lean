import MUB6Joint.FirstArithmetic.Parts.Slab05_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_10.v).add v.v) T1_5 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1553739303865250834, 0, 17, 17, 17, 17, 0, 21, 0, 0, 1624043304899889994, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix12 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2318955099750191110, 0, 17, 17, 17, 8828710886233666, 0, 8794549034157362, 8346326447720330, 8116983810303594, 21, 864689310109171950, 0, 17, 21, 21, 1211466198589199262, 1166342791182161218, 261207227255652766, 8777512419832742, 62925568943554566, 61866040368636782, 8204592201099250, 21, 7923091630762066, 21, 0, 17, 17, 17, 279220062054351806, 8265503678933306, 8800678750459874, 0, 17, 8433668944390682, 21, 21, 558443062751840130, 198155672428108178, 8432930974312026, 8551541540743230, 21, 17, 21, 21, 21, 314974904093559618, 8519658770590982, 8045189548239234, 7654321653492378, 21, 8072187654239818, 0, 21, 21, 7883656088004066, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 7895982426593202, 21, 0, 0, 5, 350602938487412170, 6772759565039570, 0, 21, 531062109249739602, 5, 0, 21, 21, 261207201132156978, 468065195340601602, 21, 21, 21, 21, 21, 21, 8609324843555578, 8486540125338554, 21, 21, 21, 21, 21, 7524180216331170, 21, 8317962659655414, 629401981798596606, 0, 21, 21, 21, 21, 21, 8072702394305878, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7109814112603494, 21, 1325934799164022358, 0, 21, 21, 6820372407708170, 21, 21, 21, 21, 21, 21, 21, 5364297540185502, 21, 0, 8749091814896150, 0, 21, 7698559951476386, 21, 21, 0, 21, 883906191817473146, 9, 0, 0, 2390732387618133642, 1089867010941144230, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_10.v).add T3_2.v).add v.v) T1_5 T2_10 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_10.v).add T3_2.v).add T4_0.v).add v.v) T1_5 T2_10 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix166 = some suffix233 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([0, 0, 2400090753352077990, 9, 926512943043076102, 1116158241545729202, 0, 1949623240055686546, 1787634391427495826, 756249105514611334, 0, 9, 9, 9, 9, 1508701803285440026, 1062845921102714778, 765291961586910266, 17712561089988074, 9, 9, 9, 9, 1161925104063166634, 9, 9, 1804544879093779170, 971572462484457522, 0, 1427029760967305626, 693286069417405354, 170683795226683610, 8045048321231474, 13, 2372130373902346346, 2263841673058829834, 1777426525241788218, 783621996353383322, 21, 21, 9, 1516591579520125834, 926769561848819062, 620274098813938682, 7661910810783126, 13, 13, 1722987504642804330, 13, 21, 21, 13, 2100982010526517426, 206052885201873738, 8546005230162326, 0, 35216837745533150, 7390946965071010, 7004425351324786, 9, 7626899307591314, 6959104672192738, 21, 1087214887298864946, 7433835996965282, 21, 7204970251127106] ++ tail) = some tail from by
      intro tail
      rfl) suffix233
  | decide +kernel

theorem ok_root_2_0_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.l T4_0.l T5_9.l suffix234 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.l T4_0.l T5_9.l ([0, 2570379179426059730, 1624676799579427590, 2173421087835035170] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_0_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.l T4_0.l T5_9.r suffix238 = some suffix239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.l T4_0.l T5_9.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix239
  | decide +kernel

theorem ok_root_2_0_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.l T4_0.r T5_9.l suffix239 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.l T4_0.r T5_9.l ([0, 9, 1087544354236789818] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_2_0_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.l T4_0.r T5_9.r suffix242 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.l T4_0.r T5_9.r ([1693906892193356162] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.r T4_0.l T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.r T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.r T4_0.l T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.r T4_0.r T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.l T3_2.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.r T4_0.r T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.l T3_2.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.l T4_0.l T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.l T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.l T4_0.l T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.l T4_0.r T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.l T4_0.r T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.r T4_0.l T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.r T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.r T4_0.l T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.r T4_0.r T5_9.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.l T2_10.r T3_2.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.r T4_0.r T5_9.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.l T2_10.r T3_2.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_0_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.l T4_0.l T5_9.l suffix243 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.l T4_0.l T5_9.l ([0, 2120277151495232010, 2551836422432627370, 0, 1490451683975632234, 1598133815119713978, 9, 629825574679876882, 9, 702558444716448026, 594314290677160570, 8239804031592410, 7941234757654850, 2489765294215181810, 2408639289048069938, 9, 1533178422725277650, 936745496247433634, 801637893855550098, 9, 8705919450323450, 9, 0, 5, 989669513484048026, 9, 9, 963073387616279306, 5, 7734998807952002, 7542055844715506, 2435278896254425202, 2552003548422347066, 1614920936086501178, 1821708802072778930, 8583186296740586, 9, 3465968522298718274, 3816783684309097010, 2461068556127250050, 2474254621121316806, 323341411670604242, 1831381758996237638, 2227320569039904766, 0, 8906386747698670, 8555298575883990, 7698276574849898, 6620829208427954, 2147003169175595434, 1939881566873521010, 1151347012518717714, 628630809512627082, 450356044691889342, 225176484083015134, 21, 21, 1895324957619194386, 1661357679438453626, 9, 440891097444482010, 215368015068467198, 278102488968581118, 21, 7170553171889734, 1984477757729598394, 1759262591930133854, 1200420414303300710, 547134585527201638, 296934117278904086, 80691421494317054, 21, 21, 13, 1579729935501184238, 1106654062811687950, 557285277054250542, 0, 17360758636167166, 449319809864597502, 7259339028573478, 7057423824424518, 1813807165719707158, 1993617560376975206, 204809217768795830, 618622293845647358, 126097708724485886, 8028559357652206, 1481495169462197614, 98573966205394430, 377375656066948846, 430983520402059262, 6995000485531358, 1, 1570032242634076062, 1695878512186568702, 618885089034063870, 897853801692958718, 21, 1372678701825928870, 250935258392539134, 520826433100574718, 2848553159966534346, 3208454102121426054, 0, 3128189753608685450, 3164112997586651234, 9, 2929230926252681042, 9, 9, 13, 2803622716658272882, 2605138877872736578, 2487763812609567370, 3298235823730247802, 13, 13, 2164393044904831634, 0, 3308069856071649658, 3609564740609374946, 2991806495346960594, 3198378676934036130, 9, 4158625663082096722, 9, 9, 9, 9, 9, 2830494780815813514, 2956375668014460126, 2442323196069391422, 2522776660896910990, 3415698849717627282, 3564106531188181594, 3387973564776343906, 3563169747571272314, 2524927305451096938, 2587933719768870014, 2056183508587400162, 2028968396818345366, 9, 9, 7644225329876262, 7345544864280494, 1704841165387442954, 1848569325629787430] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_2_0_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.l T4_0.l T5_9.r suffix392 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.l T4_0.l T5_9.r ([0, 2127425965091986298, 3432391322894342978, 2794317605400354814, 1622375297335689214, 3815903490237775614, 3080467058032840614, 3359691054748102422] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_2_0_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.l T4_0.r T5_9.l suffix400 = some suffix508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.l T4_0.r T5_9.l ([0, 0, 9, 9, 21, 21, 21, 21, 9, 9, 9, 9, 9, 9, 9, 9, 0, 124469113778591090, 6908548052699450, 6645086034324034, 21, 771746137791407602, 771126734787336066, 9, 17, 21, 21, 5659340428273762, 9, 1847194992248661930, 9, 9, 7057142071773698, 0, 21, 21, 21, 21, 276664849561257842, 6018558793099658, 21, 21, 21, 21, 21, 21, 9, 9, 9, 9, 21, 21, 21, 21, 6069895992982670, 5815612030246270, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 6415725621185646, 21, 21, 5592549207575370, 5003803445407014, 5153504392898954, 4652547804375786, 21, 21, 21, 7249925622008658, 6960109642329238, 9, 21, 21, 21, 21, 21, 5521492367605382, 5099734908878822, 21, 4783814252805478, 21, 21, 21, 6660534940364462, 21, 21, 21, 21, 1068308149203818978, 1405128619825343566, 329367070401091682, 824165307016878698, 21, 6730938778135582, 21, 21, 9, 735582865347275894, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix508
  | decide +kernel

theorem ok_root_2_0_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.l T4_0.r T5_9.r suffix508 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.l T4_0.r T5_9.r ([0, 671282257122040886, 2359893235382667746, 364798728787169174, 58554383514316022, 2089676389528890502, 17, 17, 6194772433063510, 21, 1180696375207775846, 292969189661347070] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_2_0_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.r T4_0.l T5_9.l suffix520 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.r T4_0.l T5_9.l ([0, 2991920680517773634, 3306517345612385018] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_2_0_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.r T4_0.l T5_9.r suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.r T4_0.l T5_9.r ([3260610845643067238] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_2_0_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.r T4_0.r T5_9.l suffix524 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.l T3_2.r T4_0.r T5_9.l ([0, 2729186381764831850] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_2_0_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.r T4_0.r T5_9.r suffix526 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.l.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.l T3_2.r T4_0.r T5_9.r ([0, 2873302209245137706, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_2_0_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.l T4_0.l T5_9.l suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.l T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_2_0_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.l T4_0.l T5_9.r suffix529 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.l T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_2_0_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.l T4_0.r T5_9.l suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.l T4_0.r T5_9.l ([6404951230516226] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_2_0_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.l T4_0.r T5_9.r suffix530 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.l.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.l T4_0.r T5_9.r ([428789361368575686] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_2_0_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.r T4_0.l T5_9.l suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.r T4_0.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_2_0_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.r T4_0.l T5_9.r suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.l.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.r T4_0.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_2_0_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.r T4_0.r T5_9.l suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.l.v) T1_5.r T2_10.r T3_2.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_2_0_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.r T4_0.r T5_9.r suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_10.r.v).add T3_2.r.v).add T4_0.r.v).add T5_9.r.v) T1_5.r T2_10.r T3_2.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_2_0_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_10.v).add T3_2.v).add T4_0.v).add T5_9.v) T1_5 T2_10 T3_2 T4_0 T5_9 suffix233 = some suffix531 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_10 T3_2 T4_0 T5_9 suffix234 = some suffix531
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix239)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix238)
            · exact ok_root_2_0_9_b0
            · exact ok_root_2_0_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix242)
            · exact ok_root_2_0_9_b2
            · exact ok_root_2_0_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b4
            · exact ok_root_2_0_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b6
            · exact ok_root_2_0_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b8
            · exact ok_root_2_0_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b10
            · exact ok_root_2_0_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b12
            · exact ok_root_2_0_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix243)
            · exact ok_root_2_0_9_b14
            · exact ok_root_2_0_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix520)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix400)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix392)
            · exact ok_root_2_0_9_b16
            · exact ok_root_2_0_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix508)
            · exact ok_root_2_0_9_b18
            · exact ok_root_2_0_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix524)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_2_0_9_b20
            · exact ok_root_2_0_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_2_0_9_b22
            · exact ok_root_2_0_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix529)
            · exact ok_root_2_0_9_b24
            · exact ok_root_2_0_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
            · exact ok_root_2_0_9_b26
            · exact ok_root_2_0_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
            · exact ok_root_2_0_9_b28
            · exact ok_root_2_0_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix531)
            · exact ok_root_2_0_9_b30
            · exact ok_root_2_0_9_b31

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix531 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([0, 2143720186217917694, 2504007683772820638] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix534 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_2_0 : run_root_2 T4_0 suffix166 = some suffix534 := by
  have h12 : allH [] run_root_2_0 suffix534 = some suffix534 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

theorem ok_root_2_1 : run_root_2 T4_1 suffix534 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 6669486504654610, 0, 5548345589099034, 626007395699059718, 1612295292859247458, 21, 5433979224624206, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix543 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3492826391916591986, 3281543211026959042, 6036940548507946, 148626792916806226] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix547 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([3464952038658415026, 3433998190503779194, 9, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix551 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix551 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 2629873491361404962, 0, 3379898751337995758] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix166 = some suffix555 := by
  have h12 : allH [] run_root_2 suffix555 = some suffix555 := rfl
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

theorem ok_root_3 : run_root T3_3 suffix555 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 3942887640684042482, 3880504979165858090, 4611630802602041862, 2831227470772056070, 3390390189254480038] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix561 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3273252689313505286, 3539157937012629510, 2921227252471427478, 2794872539933683718, 2894521540693194082, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix568 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2514839418515223634, 2765727055726244694, 2884775470002255338, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix572 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3986033914759562306, 2975691888298847010] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix574 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3307682827979474882, 3843628776367932310, 3109322134504269698, 3474201846051095562] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix579 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 5, 5, 0, 0, 2750311121662515858, 2137645745161903166, 1444363441862090382, 0, 0, 7522106414861686, 2686995319503006090, 2740757040260507802, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix593 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2678574764469001342, 3200593172174477922, 0, 0, 5, 0, 5, 0, 2102376190811810642, 2543399100588124698, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix604 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2904125588409883218, 2831715009929681974, 3083789165460987206, 2724007647996493062, 2957975047391681338, 3146400073798130702, 0, 2012955881896942766, 2715323136677116698, 2021610464152976942] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix614 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1498738149435165290, 1282899825014483426, 675354049337420394, 3565872631775239518, 1134306996093111742, 738562206858890574, 3637354237194673002, 845962176561139710, 2841187522552273506] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_5.v).add T2_10.v) T1_5 T2_10 L3 L4 L5 suffix0 = some suffix623 := by
  have h12 : allH [] run_root suffix623 = some suffix623 := rfl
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


end MUB6Joint.Seed0Native.Slab05_10
