import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_2.v).add v.v) T1_10 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([21, 7888757040286734, 0, 0, 7532429290433266] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([485613586884889870, 0, 0, 1524850438198241762, 0, 0, 0, 2866534668838029842, 0, 1804694409795288798, 1088793593876201022, 2669035219116440202, 2084116434961996658, 1615856568953592910, 0, 1353745898974150454, 7912606492548790, 2299099120292575546, 0, 2983319304972672222, 9, 1687690416670423594, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix29 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1868023964440677258, 0, 0, 0, 2830952175985007330, 2434820127149079274, 13, 3407650730809137666, 3353835950231435874, 2984584736086211034, 2858475150636341826, 3501962131970341130, 3209386486247119082, 13, 0, 0, 2983625962408221522, 3434259393237694850, 3110676746362419450, 0, 2489267942528965114, 2471156787105135250, 1903712030502017618, 0, 1948915152660298298, 1840520898523888298] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix56 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 1876588053741444126, 2137875996320210270, 2480166748188318830, 0, 8188893396500134, 701848753539309566, 7889439046634782, 1805220805153193494, 1435609325690166534, 1751089971420208726, 512899630079205078, 7805782239100582, 936105388959342502, 8020951343525206, 0, 0, 2543138388987486206, 2750567245447962230, 3146619691050172270, 0, 0, 1841240479661919734, 1237626471667485910, 2066173964267744646, 1552702317564701830, 1571147509883080406, 899944434775223654, 1291563847791947014, 944501529310522670, 2353591054002588854, 1894408721633725454, 2129224487899909366, 1867910268065672302, 9, 0, 2075576790139710934, 1715104359695093014, 1, 1859131475171708102, 2264842452546969254, 1652106947628215646, 2363675173356314150, 1832101227343195398, 1976427315492867470, 2048405650204503358, 2715474776373075822, 2066631378284207606, 2706256307644014326, 2147537695873895830, 1571077055240105302, 2102862167614775174, 1400010818532593134, 1, 1643029087571824006, 1877435964361911766, 1976435879657885062, 2634488838780690430, 1904607173016501902, 2679401483459854310, 2021542270445276710, 0, 1426751027219934374, 9, 1174584890157280414, 1435679147536895070, 1097847791811791878, 1697028431484169478, 9, 9, 1598028593497607446, 1237591295885421718, 1751054077776243910, 1435687960809770070, 863906867433139470, 21, 1183547894198750398, 791655819478658126, 1561990751277755710, 1706061847219449078, 1489766125961981086, 1372927699656969598, 944918884167691502, 1561981963774684462, 1201553530974932134, 0, 2462543121487318462, 2003088333573196990, 9, 2724041887476276854, 2237468830674128190, 9, 1859043385392565566, 1, 2147493388991573454, 2264446130145906054, 0, 9, 9, 1886065189315177606, 9, 9, 1453658164105964670, 9, 1733013067649608934, 1417664602998664294, 1904052976207473838, 9, 620048739307286526, 7506465436994854, 0, 1071371070777880238, 1390941694439697982, 1679576493301182302, 1868560362905054958, 0, 431666847732075934, 863871442543111486, 1071291974660328974, 539682870044806502, 1327882623822663094, 890884287163968782, 603067026736271070, 981237230701866614, 422606648581156262, 0, 2030522651924532886, 0, 1192510881060351222, 1543949698201488750, 1161020945350225094, 1751000794412395822, 1399632423324748942, 791804863433821526, 0, 890717681087401078, 1669571736353491890, 7888927895923814, 755481826795392198, 0, 2740996880763595878, 9, 0, 0, 13, 0, 13, 0, 0, 0, 0, 9, 0, 1992545915440135318, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_2.v).add T3_4.v).add v.v) T1_10 T2_2 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix211 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 5, 2398495342799625186, 5, 2506651604812307322, 0, 656086841191046254, 1133222273600200086, 7269427151727450, 1749151070724037346, 1777456145854634802, 0, 5, 1319228604021898822, 5, 2056548098137659866, 2336707048604966158, 5, 98929405291667286, 2399334862206016822, 567312227154206710, 5, 1407871551323249386, 5, 5, 2030585264652426774, 2569966242785925746, 0, 242551917200845958, 1238058102994738478, 1588723930246576466, 8074173962112070, 7199556615604458, 603173700837998142, 8162134707932198, 809464855588723250, 7436930625144922, 1803154826524104386, 0, 7216428370017266, 6847387255889422, 6855487490386538, 446753564124183646, 6081689765923082, 917242272259513346, 21, 0, 2120111479368719902, 35579264859037694, 313180389361327246, 5, 1589390607598493574, 5, 2236594154362641234, 1089349985470103550, 1668938068423351446, 0, 21, 6891126869100818, 8592799676264110, 21, 7515992893692642, 7128526639999130, 21, 21, 7031443810921082, 21, 1239794992055335462, 0, 1032568961600922778, 518924932317152738, 0, 7682688762726802, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_2.v).add T3_4.v).add T4_1.v).add v.v) T1_10 T2_2 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix287 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([0, 2884004673264557574, 3724484426316373902, 3464312475762073598, 3915125869978328958, 2866437819809668374] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.l suffix294 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.l ([0, 2156229262384832326, 881658151950634222, 2479982260666498782, 1381201056504859798, 3001080959731767930, 1362044215446817066, 3796885769050659794, 1730600512817801610, 1750680699658280958, 53031150915628654, 2173464515449847806, 791159188114976230, 2694277547885075346, 690532882507770330, 1085736943890983498] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.r suffix310 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.l T5_4.r ([0, 7898474962414482, 620163345922141042, 7594675366570794, 7603531027360774, 6513220943341610, 5950476947495002] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.l suffix317 = some suffix318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.l ([2747582324053594110] ++ tail) = some tail from by
      intro tail
      rfl) suffix318
  | decide +kernel

theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.r suffix318 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.l T4_1.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.l suffix319 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.l ([2440959277273320026] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.r suffix320 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.l T5_4.r ([797313054515103746] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.l suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.r suffix322 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_10.l T2_2.l T3_4.r T4_1.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_4_1_4_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l ([2759693260736699782] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_4_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r ([1661123497026125230] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_4_1_4_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l ([3029970672928431950] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_4_1_4_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r suffix326 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r ([1964844867310731002] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_4_1_4_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l ([3253976669911784010] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_4_1_4_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r suffix328 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r ([2290489193954024058] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_4_1_4_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l suffix329 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l ([3690350801693186810] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_4_1_4_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r suffix330 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r ([2695180073140738930] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_4_1_4_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l ([3056877664846486678] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_4_1_4_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r ([2427016449219370550] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_4_1_4_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l ([3255141412198423990] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_4_1_4_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r suffix334 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r ([0, 2346021045293497982, 1778339188963831166, 2327936252270202446, 1814332750071188838, 3057756852054957902, 1949493747378253166, 51, 1976444890499116374, 2805607766012936030, 27, 2724455011790274326, 27, 5, 27, 3444872485449768654, 27, 2301028926405729974, 1083, 51, 51, 51, 1083, 51, 51, 2769631625293062046, 27, 51, 27, 3399739680890035838, 27, 51, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_4_1_4_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_4_1_4_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r suffix368 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r ([2307971365392619750] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_4_1_4_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l suffix369 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l ([3672907668235754138] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_4_1_4_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r suffix370 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r ([0, 3736424032224942834, 2760045687860108486, 3862533514628963202, 2732856732325174502, 4508885365309838318, 5, 27, 3961673944326478658, 27, 5, 4410873596994393818, 1083, 1083, 51, 51, 1083, 1083, 51, 51, 1083, 1083, 51, 27, 5, 1083, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_4_1_4_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.l ([2579531425933958774] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_4_1_4_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r suffix399 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.l.r ([0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_4_1_4_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l suffix430 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.l ([0, 1, 3390521323963817750, 51, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_4_1_4_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r suffix435 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.l.r ([0, 1083, 1083, 1, 1089112807584337022, 1083, 1083, 51, 782683675747118126, 1083, 1083, 51, 51, 51, 1083, 51, 51, 1083, 1053127930900950182, 1083, 1083, 1083, 1083, 1083, 51, 1083, 1083, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_4_1_4_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.l ([3136654183940233978] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_4_1_4_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.l.r ([1623578320668990450] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_4_1_4_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.l ([3653855494444948474] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_4_1_4_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r suffix467 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.l.r ([0, 1083, 1083, 2298247433014460414, 1083, 1083, 1083, 51, 51, 1083, 1083, 51, 51, 1083, 1083, 1083, 1083, 1083, 51, 51, 1083, 1083, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_4_1_4_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l suffix491 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.l ([3002851786760396094] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_4_1_4_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r suffix492 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.l.r ([0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_4_1_4_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.l ([3237100230474210950] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_4_1_4_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r suffix526 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.l.r ([0, 51, 1083, 51, 51, 51, 51, 51, 51, 2733664263486332886, 1083, 51, 51, 51, 51, 51, 51, 1083, 1083, 51, 51, 51, 51, 51, 51, 1083, 1083, 51, 51, 51, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_4_1_4_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l suffix559 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_4_1_4_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r suffix560 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.l T5_4.l.r ([0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_4_1_4_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l suffix585 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.l.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.l ([3699735425846352706] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_4_1_4_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r suffix586 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.l.r.v) T1_10.l.r T2_2.r.r T3_4.l.r T4_1.l.r T5_4.l.r ([0, 51, 51, 51, 51, 1083, 1083, 51, 51, 51, 51, 51, 51, 1083, 1083, 51, 51, 51, 51, 51, 51, 1083, 1083, 51, 51, 51, 51, 51, 51, 1083, 51, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_2.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.l suffix322 = some suffix619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_2.r T3_4.l T4_1.l T5_4.l suffix323 = some suffix619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix398)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_4_1_4_b8_b0
            · exact ok_root_4_1_4_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
            · exact ok_root_4_1_4_b8_b2
            · exact ok_root_4_1_4_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
            · exact ok_root_4_1_4_b8_b4
            · exact ok_root_4_1_4_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
            · exact ok_root_4_1_4_b8_b6
            · exact ok_root_4_1_4_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_4_1_4_b8_b8
            · exact ok_root_4_1_4_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_4_1_4_b8_b10
            · exact ok_root_4_1_4_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_4_1_4_b8_b12
            · exact ok_root_4_1_4_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_4_1_4_b8_b14
            · exact ok_root_4_1_4_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix399)
            · exact ok_root_4_1_4_b8_b16
            · exact ok_root_4_1_4_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_4_1_4_b8_b18
            · exact ok_root_4_1_4_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_4_1_4_b8_b20
            · exact ok_root_4_1_4_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
            · exact ok_root_4_1_4_b8_b22
            · exact ok_root_4_1_4_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_4_1_4_b8_b24
            · exact ok_root_4_1_4_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
            · exact ok_root_4_1_4_b8_b26
            · exact ok_root_4_1_4_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
            · exact ok_root_4_1_4_b8_b28
            · exact ok_root_4_1_4_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_4_1_4_b8_b30
            · exact ok_root_4_1_4_b8_b31

theorem ok_root_4_1_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix620 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l ([782737152384191542] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_4_1_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix621 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r ([62064712680401786] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_4_1_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix622 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l ([1165322900557761530] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_4_1_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix623 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r ([575320803565333338] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_4_1_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix624 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l ([826889915443407042] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_4_1_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix625 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_4_1_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix625 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 1083, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_4_1_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_4_1_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l ([1517052233581169870] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_4_1_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r ([854829836305001450] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_4_1_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix630 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l ([0, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1083, 1083, 1372865877898161382, 1052996195664022646, 1083, 1083, 51, 27, 27, 27, 27, 27, 27, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_4_1_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.r ([1160933620074916794] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_4_1_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.l ([1759799142995302866] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_4_1_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.l T5_4.r.r ([656166545673554002] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_4_1_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l suffix666 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.l ([0, 1083, 2379611440254417090, 27, 27, 27, 27, 27, 27, 1083, 1083, 51, 1083, 1083, 1083, 27, 27, 27, 27, 1083, 27, 27, 27] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_4_1_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.l.v).add T2_2.r.r.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.l T2_2.r.r T3_4.l.r T4_1.l.r T5_4.r.r ([764164975389468858] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_4_1_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.l ([116266074674031894] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_4_1_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.l T5_4.r.r ([7744174470794002] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_4_1_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.l ([573351329764675318] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_4_1_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.l T4_1.l.r T5_4.r.r ([7849770050358210] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_4_1_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l suffix694 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.l ([0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_4_1_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.l T5_4.r.r ([6970445696632858] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_4_1_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l suffix708 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.l ([0, 1083, 1083, 1083, 1083, 51, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 51, 1083, 1083, 1083, 51, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_4_1_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.l.v).add T3_4.l.r.v).add T4_1.l.r.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.l T3_4.l.r T4_1.l.r T5_4.r.r ([6777034477975618] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_4_1_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l suffix729 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.l ([0, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 583, 583, 1083, 1083, 583, 583, 1083, 583, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 1083, 583, 583, 1083, 583, 583, 583, 1083, 583] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_4_1_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r suffix762 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.l.v).add T5_4.r.r.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.l T5_4.r.r ([269423534707641486] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_4_1_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l suffix763 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.l.r.v).add T2_2.r.r.v).add T3_4.l.l.v).add T4_1.l.r.v).add T5_4.r.l.v) T1_10.l.r T2_2.r.r T3_4.l.l T4_1.l.r T5_4.r.l ([0, 1083, 1083, 51, 1083, 1083, 1083, 51, 1083, 1083, 27, 27, 27, 27, 27, 27, 27, 1083, 1083, 51, 1083, 1083, 1083, 51, 51, 1083, 1083, 51, 475, 1083, 1083, 51, 51] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_02
