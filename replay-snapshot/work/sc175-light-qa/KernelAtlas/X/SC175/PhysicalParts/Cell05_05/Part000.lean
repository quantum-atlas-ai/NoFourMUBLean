import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_5.v).add v.v) T1_5 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 1543621972321483578, 0, 1516767500668144450, 1354875408912943778, 13, 13, 1053037476554578570, 567053337522116962, 1660482466855471794, 1435597154854717946, 0, 0, 0, 2912491960119617594, 2678216818650286082, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add v.v) T1_5 T2_5 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add T4_0.v).add v.v) T1_5 T2_5 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix18 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_2 ([0, 2048491322413735190, 2237202753157569790, 0, 13, 1841968446573074842, 1796562422307633970, 1107599855326329042, 1444674721755601522, 1237641080401009170, 9, 1760903936765204498, 1805455272118590202, 0, 423, 423, 1634803087606167218, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 1894880752889281490, 13, 1849580873800039394, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 13, 2084555304308414930, 0, 9, 0, 9, 423, 423, 423, 423, 423, 1323, 423, 9, 423, 9, 0, 3129065476813188534, 2857604338101080062, 4537758069215517442] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.l suffix85 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.l ([2549033928356293110] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.r suffix86 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.l T5_3.r ([1616788157647186794] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.l suffix87 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.l ([2228309853429050298] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.r suffix88 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.l T4_0.r T5_3.r ([2345843248802073394] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.l suffix89 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.l ([2841390341147675734] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.r suffix90 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.l T5_3.r ([3012765000486886146] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.l suffix91 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.l ([3638904518164528822] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.r suffix92 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.l T3_1.r T4_0.r T5_3.r ([3291231327805774458] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.l suffix93 = some suffix178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.l ([0, 981586812130425218, 17, 1246692260254833226, 1026139023967017458, 1670831789934205154, 1517709574754449434, 1607604752172268218, 2337364759115336158, 855451147488458810, 594304045082998682, 981067843187284394, 683988597631473962, 1562745699567163202, 1373594683107055210, 0, 1017501595107063682, 847, 423, 847, 1562745528028632698, 1481680769204745794, 423, 739, 423, 739, 423, 423, 423, 739, 423, 423, 1292529189919872578, 1202457223234557466, 1161678175445448546, 847, 1941048261648708962, 1868990693481248050, 1751896600742516330, 1688846249009649194, 1256500504586876354, 847, 423, 847, 1905019567742571738, 1832961990985176226, 423, 423, 0, 847, 847, 739, 847, 739, 847, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 847, 847, 847, 1805940324560131322, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 2013105181644830730, 1373294426771486754, 1125754777116743538, 2031119674375542578, 1905019074123109970] ++ tail) = some tail from by
      intro tail
      rfl) suffix178
  | decide +kernel

theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.r suffix178 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.l T5_3.r ([0, 819140567018011010, 0, 17, 17, 17, 17, 17, 17, 17, 368938934039681162, 81016421319964554, 1256501325063189882, 17, 0, 847, 847, 847, 847, 17, 847, 847, 847, 847, 739, 847, 739, 847, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 0, 17, 17, 847, 847, 17, 1823954504491480418, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.l suffix224 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.l ([0, 13, 13, 1777923502153616290, 2625422667008646394, 13, 13, 1228207271196441242, 1016652438053567050, 13, 0, 423, 847, 423, 847, 423, 847, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 847, 847, 423, 847, 423, 13, 423, 423, 423, 423, 423, 423, 423, 423, 0, 847, 847, 847, 847, 739, 739, 847, 847, 739, 739, 739, 739, 739, 739, 423, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 423, 847, 0, 13, 423, 423, 423, 423, 13, 423, 423, 0, 847, 847, 847, 847, 847, 847, 847, 423, 739, 847, 847, 847, 847, 847, 847, 847, 423, 847, 847, 847, 2030811176231651754, 13, 13, 1363794646927907050, 1967672820342520114, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 13, 3255271306296867146] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.r suffix358 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.l T4_0.r T5_3.r ([0, 1151887970256771674, 1598210525993921282, 1688713527358868082, 1849695224006437902, 800615995532646890, 629672723890026842, 1115406174774336218, 0, 847, 847, 847, 847, 847, 847, 847, 847, 739, 847, 847, 847, 739, 739, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 1364587370712287054, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 1544022725520476538, 2013078252874811642, 17, 13, 1192807394811836506, 13, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 2044631038102242758, 2710947080550029394, 1922531272201496762] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.l suffix445 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.l ([0, 2715210781882017810, 2760590006171920178, 2913483016479099386, 3066948674884340026, 4142180341659998242, 2733234259952477834, 2760643126327616794, 0, 2589567320442193218, 2562545782924887282, 2589566899585697474, 3535203146304458130, 9, 3629301962749887618, 3872250052022900210, 4079442233614112122, 2571553050806961290, 739, 423, 423, 1323, 3683354096105276350, 423, 739, 2742689948341183514, 2769711228252669242, 2760704097817994474, 9, 3764409925801092226, 2751697207666836414, 2715668436518314870, 423, 2724675403920270386, 9, 3548342722573779790, 3692308368478086202, 3809454859901748166, 0, 2553538669678453922, 2571553179966006338, 739, 739, 3782477302732047358, 3980688694822425438, 4349684883002856682, 4529758740022301818, 739, 739, 739, 739, 739, 739, 739, 739, 2724675601471914966, 17, 2760704175236359322, 847, 3611428310318826374, 3755605229959430902, 3926583660355044362, 4124795035265553270, 2688646881812767534, 847, 847, 847, 3638476403736330950, 3773654915920282150, 3962630186999038774, 847, 9, 3944281760292640018, 4160071697611315074, 4259080770255066778, 3202012820570670898, 3075586721591821938, 3220071525971346698, 4187511144154002730] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.r suffix524 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.l T5_3.r ([0, 2850776657467770386, 3229078708632090618, 3463020114620716730, 3871647671060010874, 2769712216463328198, 17, 0, 2643610937304777678, 17, 847, 1832962439143545086, 4259964966104707742, 17, 4349311230058435762, 4204940912695973090, 739, 17, 739, 739, 4278023482518344078, 4566262989828812990, 739, 1615, 17, 847, 17, 17, 4395072869026403006, 17, 847, 17, 847, 847, 3935863873501020526, 17, 847, 847, 0, 17, 5, 17, 1468171222038132490, 17, 5, 847, 17, 4331715006316942214, 3970604009709901354, 3799308817330607602, 3319150666577159714, 3265107806140294110, 17, 4520848272121664478, 4196215119740408830] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.l suffix579 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.l ([0, 3336978521419804278, 3629897679452355982, 3520548577921359870, 3862297085025982826, 0, 423, 3854421578801340370, 423, 2317770517318217550, 4565351632069490738, 4173707282624372734, 3960637499771984482, 423, 423, 423, 423, 423, 423, 423, 423, 423, 2769710859086669410, 2751695511540369786, 4160559696090707338, 4502309922012141506, 423, 423, 423, 423, 423, 423, 423, 423, 0, 739, 739, 847, 847, 3764442782748446718, 3071020785947647514, 3664558607460241406, 3196501112152661818, 739, 739, 423, 739, 739, 739, 739, 739, 847, 847, 847, 847, 4412787908315280650, 4610893747415159962, 4330935676448020354, 4186635796515657554, 847, 739, 423, 847, 847, 847, 847, 847, 0, 2073239527553347582, 423, 423, 423, 423, 423, 423, 13, 423, 423, 423, 423, 0, 2217205457084698622, 847, 3608661675084880802, 3581692948426791674, 423, 739, 1946184938128273406, 847, 3789942365767442430, 739, 3360114761604799854, 3360290786494127262, 2615412712961535446, 847, 3960848537301817802, 3879713452758931802, 423, 847, 423, 847, 423, 847, 3644681598693022682, 847, 4195379005370669442, 0, 4104999635397908290, 4050903629110974258, 3897420456214403194, 5, 5, 739, 739, 3915320557138090058, 739, 4077731858924705530, 4041676622196119290, 3915320660234082274, 5, 4384794772473124298, 4294608362240218586, 4123119552580032322, 4059998754860701490, 4411737291374990682, 4330575672557704562, 4141028475366545146, 4086941256565921522, 4258254247390352890, 4204149419232204298, 4059787829092292354, 4032730995525424898, 3906479723273788202, 3726423793908849146, 3436243320510474554, 3327972262763595898, 0, 2886804827414070434, 847, 2895811580126365178, 847, 3971672317222765594, 4169892458161542030, 4376890807878653210, 4611069428698829986, 847, 847, 847, 847, 4007727618484953934, 847, 847, 847, 2886805033572655950, 847, 847, 847, 3881829057453990470, 3980820159476728670, 847, 3467309923037948998, 3900113004570532746, 4313338898354223018, 4439382749966505674, 4087494581304694986] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.r suffix744 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_5.r T3_1.r T4_0.r T5_3.r ([0, 3494130925204150978, 5, 3398644637559168110, 5, 0, 847, 847, 847, 847, 2571165517561732222, 5, 2710231426522946978, 5, 739, 739, 739, 739, 739, 739, 739, 739, 847, 847, 847, 847, 4421434665894679754, 5, 847, 5, 847, 847, 847, 847, 847, 847, 847, 847, 0, 5, 5, 5, 847, 5, 847, 5, 5, 847, 17, 5, 5, 5, 847, 17, 847, 847, 847, 5, 847, 5, 0, 847, 847, 5, 5, 739, 847, 847, 847, 739, 847, 847, 847, 847, 847, 5, 5, 847, 847, 847, 847, 847, 847, 847, 847, 0, 847, 847, 847, 847, 847, 847, 0, 5, 5, 5, 5, 739, 5, 739, 5, 5, 5, 5, 5, 5, 5, 5, 4249422858394015106, 5, 847, 847, 5, 5, 5, 5, 5, 3609409428765284650, 5, 3611884092960528418, 3900035777169463018, 3981072898080119562, 0, 847, 847, 847, 847, 4431163058307936998, 17, 4538765604538029226, 5, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 0, 847, 847, 847, 847, 5, 847, 847, 4098236925989624234, 3719161459519789010, 4132874058846967386, 3934539719475467794, 3880223505869969426, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.l suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.r suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.l suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.r suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.l T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.l suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.r suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.l suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.r suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.l T3_1.r T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_0_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.l suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.l ([2463464955109898138] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_0_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.l T5_3.r ([2382400635282154754] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_0_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.l ([3656918556448171626] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_1_0_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.r suffix908 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.l T4_0.r T5_3.r ([0, 2238285232198337930, 2210999142194210690, 2283320670746699370] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_1_0_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.l suffix912 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_1_0_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.r suffix912 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.l T5_3.r ([3918129838024397834] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_1_0_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.l suffix913 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.l ([4044228776082926010] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_1_0_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.r suffix914 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.r T2_5.r T3_1.r T4_0.r T5_3.r ([0, 3467769248340386890, 17, 3620890888732206682, 3828056849937823018, 4331388293213066858, 4087943259551176226] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_1_0_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_1.v).add T4_0.v).add T5_3.v) T1_5 T2_5 T3_1 T4_0 T5_3 suffix84 = some suffix921 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_5 T3_1 T4_0 T5_3 suffix85 = some suffix921
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix93)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix89)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix87)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix86)
            · exact ok_root_1_0_3_b0
            · exact ok_root_1_0_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix88)
            · exact ok_root_1_0_3_b2
            · exact ok_root_1_0_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix91)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix90)
            · exact ok_root_1_0_3_b4
            · exact ok_root_1_0_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix92)
            · exact ok_root_1_0_3_b6
            · exact ok_root_1_0_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix178)
            · exact ok_root_1_0_3_b8
            · exact ok_root_1_0_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_1_0_3_b10
            · exact ok_root_1_0_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_1_0_3_b12
            · exact ok_root_1_0_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix744)
            · exact ok_root_1_0_3_b14
            · exact ok_root_1_0_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b16
            · exact ok_root_1_0_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b18
            · exact ok_root_1_0_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b20
            · exact ok_root_1_0_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_1_0_3_b22
            · exact ok_root_1_0_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_3_b24
            · exact ok_root_1_0_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_1_0_3_b26
            · exact ok_root_1_0_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_1_0_3_b28
            · exact ok_root_1_0_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
            · exact ok_root_1_0_3_b30
            · exact ok_root_1_0_3_b31

theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix921 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_4 ([0, 2184242166640793970, 2994827788584065570, 0, 1382601636652279310, 0, 0, 5, 3782450319259079698, 3610666531433748210, 5, 3003896594867537306, 3800138472648349138] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([2435565386825996450] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix935 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix935 := by
  have h12 : allH [] run_root_1_0 suffix935 = some suffix935 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix935 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 0, 13, 13, 0, 1695807577077992678, 13, 0, 2965005176509571070, 3281751944142679414, 0, 3199289702809083582, 5, 3790927120696352086, 3547386476436134514, 3699780144760625522, 5, 13, 2678546671492679994, 3701030911900658434, 4052567405900077298, 0, 3380639559673976970, 3066234471798106106, 3736876447940220818] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix961 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix961 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix961 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix961 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix963 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix965 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix965 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix965 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix965 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix965 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 1931205707914525154, 0, 1175436504981764258, 864688587129308722, 2552624425524684866, 2616590400161473834, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix973 := by
  have h12 : allH [] run_root_1 suffix973 = some suffix973 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_5.v).add T3_2.v).add v.v) T1_5 T2_5 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix973 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([0, 0, 3934759903696189802, 3583206223404603322, 3754052458909800842, 0, 5, 5, 5, 5, 5, 3835548089179969418, 0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix989 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 5, 3628214943037266002, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix994 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix994 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix994 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix994 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 2948388815877449754, 2975216899360557210, 3673028551681418970, 0, 3146705528660798034, 3344636764764510346, 3853489840024721834, 3236392558640765586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_5.v).add T3_2.v).add T4_6.v).add v.v) T1_5 T2_5 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix1003 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([0, 0, 1787291875589607430, 3020340856837858362, 0, 3173986611128059466, 13, 3763540348364154474, 3583651450105938830, 3727379609840977610, 3745138922345685494, 3619504325100995642, 0, 2895053705125389346, 2993878223381422086, 3264058750275649542, 2453170036810158086, 3245882406277652486, 0, 4420740439310820262, 3979467313163214854, 4321432548922582106, 4231483865172123654, 3690622245461204998, 4590980676875289062, 3852505395505430534, 0, 2993083203535282182, 3155089515969388550, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_2_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.l suffix1035 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.r suffix1036 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.l suffix1036 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.r suffix1036 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.l suffix1036 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.l ([0, 13, 3165480788210682090, 3791023740457887922, 3485236362483402394, 3247091333987338882, 3736844205353634026, 3800541112142879690, 3530096436695525138, 3364184786579204826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_2_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.r suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.l T5_1.r ([3247091994703019118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_2_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.l suffix1047 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.l ([0, 2616587162793658178, 1850975981866825050, 2688644895251956494, 2967867891416474526, 0, 555, 555, 555, 555, 1950055358944309470, 1679840024300701434, 3782473937848280154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_6_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.l.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.l T3_2.r T4_6.r T5_1.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_6_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.l suffix1061 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.l ([0, 4332001054889545758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_2_6_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.r suffix1063 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_2_6_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.l suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_2_6_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.r suffix1064 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.l T4_6.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_2_6_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.l suffix1064 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.l ([0, 4502332997622011522, 4160398590025406930, 4367704396080996838, 0, 555, 63, 63, 63, 63, 63, 4366987514092558098, 4484771631226428050, 0, 555, 555, 555, 555, 555, 555, 555, 555, 4609338045241496574, 63, 555, 63, 1375, 555, 555, 63, 4609926987774744130, 4610357892745779258, 4609909455869453490, 4610463463042086690, 4609882947180164698, 4610331444320467026, 4609856627755009234, 1375, 4609549048176579818, 4609927185246541506, 4609461199133860622, 4609927262677792058, 4609496220078912770, 1375, 1375, 1375, 0, 555, 555, 63, 63, 555, 351, 555, 555, 63, 63, 63, 63, 63, 63, 63, 63, 4565801205602892426, 4530036291156605474, 1375, 4377107417368919254, 555, 1375, 4610366886297991386, 4475676711291198218, 4610507649505957866, 63, 1375, 4547786952979520330, 1375, 1375, 4609690163873174562, 4177679249777366930, 4195456197661474822, 0, 63, 63, 63, 63, 63, 63, 63, 63, 4609443727156090034, 4465821360064567290, 0, 4608863434569810518, 63, 63, 63, 4608766634613752446, 63, 1375, 63, 4356336851034128798, 63, 63, 63, 4338234465824702926, 63, 3968842900134756486, 63, 4609522874578564426, 4609039330635399542, 4609435042707321710, 4609118297635455926, 4609461250387866978, 4608960122848592294, 1375, 63, 4609065744365106174, 1, 4608898786370109926, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4609901011648501554, 63, 63, 63, 4609865775728490314, 4610314264274631018, 63, 63, 63, 63, 63, 63, 4609417493210518970, 63, 63, 63, 4403368154815956098, 4548138651007473602, 4609971423934439918, 4610428957534508346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_2_6_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.r suffix1220 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.l T5_1.r ([0, 3427174583709473798, 3818283725028859038, 3530818779875605686, 2116689787271546274, 3844553828800141914, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4322396269113776970, 63, 63, 63, 63, 63, 3327181414431988750, 4133228192850778306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_2_6_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.l suffix1249 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.l ([0, 0, 555, 555, 555, 1, 63, 63, 0, 63, 63, 2146925966422646790, 0, 555, 555, 555, 555, 555, 555, 555, 555, 555, 63, 1, 63, 555, 63, 555, 63, 4609891915475001942, 4610652570494334290, 4611039512831050214, 1375, 555, 4330545833945481222, 1375, 1, 4609936144896967382, 1, 1375, 1375, 1, 1375, 0, 63, 555, 555, 63, 555, 555, 63, 63, 63, 63, 63, 63, 63, 63, 555, 555, 555, 63, 4611338863066976982, 555, 63, 555, 63, 2300039505936150534, 0, 555, 555, 555, 63, 63, 63, 1, 1375, 1375, 1375, 3019991036129878022, 0, 63, 63, 63, 63, 0, 63, 63, 63, 1375, 63, 1375, 63, 63, 63, 63, 63, 63, 1, 1375, 1375, 63, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4385727719185072134, 4296429944798487674, 1, 3445250452459946342, 3898376977137836038, 4610829437474033806, 3372010540747431942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_2_6_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.r suffix1401 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_5.r.v).add T3_2.r.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_5.r T3_2.r T4_6.r T5_1.r ([0, 0, 555, 63, 63, 63, 63, 63, 1562667981721667714, 2949855902070895898, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 2679543294689844278, 0, 63, 63, 63, 63, 4404271114470037018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

theorem ok_root_2_6_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.l T4_6.l T5_1.l suffix1439 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_5.l.v).add T3_2.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.r T2_5.l T3_2.l T4_6.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_05
