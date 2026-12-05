import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_3.v).add v.v) T1_7 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([17, 1017716051929995418, 17, 1202459882441164258, 1215954039075684358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([720575679636298090, 1876870744446546438, 1652819637690247634, 0, 8162041287633554, 17, 0, 179334742138742530, 800805102000518890, 242341156045940698, 1579378082200420926, 468374032581383690, 2003292170895818758, 17, 0, 0, 7814329501756154, 17, 0, 0, 8012533367327290, 8064876318525994, 989815549491716398, 215776423584260102, 0, 17, 17, 1909494092586393606, 8785375293998834, 0, 1175436412953723638, 1, 17, 1, 0, 1, 1, 1, 1, 1, 3090603403456364550, 0, 0, 0, 3407811249881224190] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add v.v) T1_7 T2_3 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix50 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 8364393609546618, 81063870974630690, 675310382404193326, 0, 431536320051480754, 1912362979070616350, 1372238301571967426, 2596268006529377554, 0, 8188094525721546, 8338443890616850, 7994846343711886, 349992139613547306, 495394715651938362, 8460666177358966, 125784127281822386, 0, 1741366930802566078, 3038592739056632618, 2525744268107968518, 2866721480489357990, 0, 898789179035274138, 3584104278379206130, 0, 2334417113820669906, 3948196718230860758, 2148216004632232142, 2885473259991146502, 0, 1, 3055748532123090950] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_3 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix83 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([0, 7950702712155074, 9, 0, 8161040627862558, 8663176683695566, 8178932551626166] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.l suffix91 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.l ([0, 7586394526526394, 7673934843644802, 7612516366887966, 7814329074060310, 7841223878265642, 7796535167265786, 7906730958703370, 7735309909372062, 7656788847561766, 7735086772472942, 7761826936949730, 269274095616403826] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.r suffix104 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_6.r ([0, 13, 13, 169856950361147562, 1885288603965444238, 13, 502789036548164010, 13, 854219376178677458, 2749451572494417926, 8320859838605034, 2407828151665115142, 1164448780626733162, 13, 286924152175634706, 2326263135321993398, 1229121298257236086, 1426457264343323794, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.l suffix123 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.l ([0, 7967947329039074, 7840618372139938, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.r suffix127 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_6.r ([0, 8021397572569274, 1399677568490737670, 7841360554789362, 1327141076246000406, 602953772787823270, 8539804835440442, 2111192292805267462, 8662254697138034, 1832513666482139142, 8118059913644354, 1633785541033725958, 8275724296014146, 1053655740280991910, 854970444946101546, 2588253087076093958, 2237442451943829510] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.l suffix144 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.l ([386192013175057202] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.r suffix145 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_6.r ([0, 13, 13, 13, 13, 817777016004201018, 2316640209278592266, 1263254932365576890, 13, 1597101443204085466, 2848653616178983278] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.l suffix156 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.l ([7840905732426642] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.r suffix157 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_6.r ([0, 502867746118986362, 1587795520384087618, 7867413759445698, 1034476945224963650, 1326771081992919034, 187835734658099898, 0, 13, 13, 1353819016496633818, 2317281387599320054, 13, 13, 1434620055847475386, 2217912130885522898, 219, 219, 219, 219, 219, 219, 219, 219, 2092233321856169186, 3154730797122973878, 219, 2830954988312719646, 2019912034005857922, 13, 1750074056435455626, 2641496425686217454, 7985860711328426, 881745803645514986, 745815766672788258, 1812562076790437818, 205832214564121474, 1227762258934986722, 1115585555773708154, 2380824286282461638, 584534466193831970, 1867972107040715294, 2263282198305445170, 1813361821176272282] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.l suffix201 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.l ([0, 17, 1814949555998868578, 17, 1418632187776288066, 7941773638511734, 2044633922038236418, 7915136410864726, 0, 267, 267, 267, 7932685400018030, 267, 267, 267, 219, 267, 267, 267, 219, 267, 267, 267, 219, 8100184066845442, 17, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 17, 2251798058919236798, 17, 2292330403195492326, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 17, 0, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 531423631200224418, 17, 710934653635086034, 35825477569599442, 17, 17, 17, 2594071951740970026, 17, 2134704291810182414] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.r suffix296 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_6.r ([0, 747254487522837102, 2759518731805650950, 1558244330610967046, 2111378145332805638, 0, 13, 13, 267, 2295797868118737458, 267, 13, 267, 13, 267, 2980437370526441906, 267, 2656596011866599678, 267, 267, 267, 267, 998289990329866218, 2353310553985381078, 267, 13, 267, 2866992873733853190, 267, 267, 3083246105837830426, 0, 7770657205234718, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 620457911959861274, 1939612268878418654, 233649382006036538, 1525927122118374110, 267, 1876025656017810802, 440243540940880258, 219, 267, 2390389183374888966, 315249947210847930, 219, 267, 267, 219, 219, 0, 2228111932711518362, 1, 219, 219, 219, 4112665292855087110, 219, 219, 219, 1, 219, 219, 219, 219, 219, 219, 1, 1, 1, 1, 3325595269117997062, 13, 219, 1, 1, 1, 219, 1, 3510382763359891462, 1, 219, 219, 2058142876647677966, 3214680700406439942, 2076157562399367890, 2593579308216496134, 0, 267, 4337836874649780230, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 2985815674628624390, 267, 267, 267, 3260605088435273842, 267, 267, 3817798574646050822, 0, 267, 219, 219, 219, 219, 219, 219, 219, 267, 267, 219, 219, 267, 219, 219, 219, 267, 2549036428747972826, 267, 219, 267, 267, 219, 219, 267, 267, 267, 2427438376002966094, 267, 267, 267, 219, 0, 219, 1, 219, 219, 219, 219, 219, 219, 3251153511336906794, 1, 219, 219, 219, 219, 219, 219, 1, 1, 219, 219, 3133744007747637254, 1, 219, 219, 1, 219, 1, 267, 1, 219, 219, 2408421389400977414, 2120621532281991174, 1, 2381229121485713414, 1, 1742460836120530950, 3137260898724589574, 2813762038330695686, 2678961388905394182, 1, 3134504555598831766, 1, 0, 17, 1, 17, 17, 267, 267, 267, 267, 267, 17, 17, 17, 267, 267, 267, 267, 1, 267, 17, 2926656894059200518] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.l suffix518 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.l ([0, 17, 17, 8099691180952418, 8134549303454514, 17, 17, 0, 219, 267, 219, 219, 267, 267, 219, 219, 267, 17, 267, 17, 8671427845691570, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_2_3_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l ([1157423255328146282] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_2_3_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r ([1400340988313735174] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_2_3_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l ([612486484924908938] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_2_3_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r ([2489906373697155078] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_2_3_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix545 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 8812036116387914, 219, 17, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_3_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix578 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_2_3_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix611 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l ([0, 219, 219, 17, 219, 219, 17, 219, 219, 219, 219, 219, 219, 219, 219, 17, 17, 219, 423335805817976450, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_3_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix634 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 2535153063434153990, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_2_3_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l ([1616789902309278726] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_3_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r ([1887006159812034638] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_3_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_2_3_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r ([2976250440493076486] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_3_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix669 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 17, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_2_3_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix701 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_2_3_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix734 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_3_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix752 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_2_3_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l suffix785 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.l ([1787838343828639750] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_2_3_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r suffix786 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.l T5_6.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_2_3_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_2_3_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.l T4_3.r.r T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_2_3_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l suffix787 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.l ([1193452011861782918] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_2_3_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r suffix788 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.l T5_6.r.r ([2921474715291086854] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_2_3_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l suffix789 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.l ([918731850996495238] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_3_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r suffix790 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.l.r T4_3.r.r T5_6.r.r ([2705701674499485702] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_2_3_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l suffix791 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_2_3_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r suffix792 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.l T5_6.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_3_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l suffix793 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_3_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.l T4_3.r.r T5_6.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_2_3_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.l ([2166149010605838342] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_2_3_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r suffix795 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.l T5_6.r.r ([2278630592274714630] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_2_3_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l suffix796 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.l ([1832961360879210950] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_2_3_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.r T3_2.l.r T4_3.r.r T5_6.r.r ([3074934623339614214] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.r suffix540 = some suffix798 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.l T4_3.r T5_6.r suffix541 = some suffix798
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_2_3_6_b11_b0
            · exact ok_root_2_3_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_2_3_6_b11_b2
            · exact ok_root_2_3_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_3_6_b11_b4
            · exact ok_root_2_3_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_2_3_6_b11_b6
            · exact ok_root_2_3_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_3_6_b11_b8
            · exact ok_root_2_3_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_2_3_6_b11_b10
            · exact ok_root_2_3_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
            · exact ok_root_2_3_6_b11_b12
            · exact ok_root_2_3_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_2_3_6_b11_b14
            · exact ok_root_2_3_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix791)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix786)
            · exact ok_root_2_3_6_b11_b16
            · exact ok_root_2_3_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix787)
            · exact ok_root_2_3_6_b11_b18
            · exact ok_root_2_3_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix788)
            · exact ok_root_2_3_6_b11_b20
            · exact ok_root_2_3_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_3_6_b11_b22
            · exact ok_root_2_3_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_3_6_b11_b24
            · exact ok_root_2_3_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
            · exact ok_root_2_3_6_b11_b26
            · exact ok_root_2_3_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
            · exact ok_root_2_3_6_b11_b28
            · exact ok_root_2_3_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
            · exact ok_root_2_3_6_b11_b30
            · exact ok_root_2_3_6_b11_b31

theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_6.l suffix798 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_6.l ([0, 7770511377321278, 70584244285336862, 7779028540837110, 7735472916810942, 763549093931879646, 9, 106480790554209742, 2652618965138102678, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 7985410740989238, 0, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 7647640767975134, 3236720038971467942, 7717520271969830, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 9, 584446707126643042, 9, 8715858770168498, 3039810176590857398, 8504345044200218, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 9, 9, 0, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_3_6_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix917 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 13, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_2_3_6_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r ([3177236757432632150] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_2_3_6_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix935 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l ([0, 267, 219, 219, 219, 267, 267, 219, 219, 219, 219, 219, 219, 267, 219, 219, 219, 267, 1848652403510982442, 267, 219, 267, 267, 267, 1533541064004069522, 267, 267, 219, 219, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_2_3_6_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix968 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r ([0, 219, 13, 219, 219, 13, 13, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 13, 13, 219, 219, 13, 219, 13, 3689868067098947590, 4041060040679215110, 219, 219, 267, 13, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_2_3_6_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.l ([1992099561205869074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_2_3_6_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_2_3_6_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.l ([1209080113269132082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_2_3_6_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r suffix1003 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.l.r T5_6.r.r ([0, 13, 219, 13, 13, 13, 267, 13, 219, 219, 13, 2297724211451742762, 13, 13, 13, 267, 219, 219, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_2_3_6_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l suffix1023 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_2_3_6_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r suffix1043 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.l T5_6.r.r ([0, 267, 4607304466816164318, 267, 4201866472955560994, 267, 4607602916090495534, 267, 4481089225229288374, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_3_6_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l suffix1056 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.l ([0, 219, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 267, 267, 219, 219, 267, 267, 219, 219, 267, 267, 219, 219, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_2_3_6_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r suffix1089 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.l.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 4149251487206305798, 219, 219, 267, 4445816856845176838, 219, 219, 267, 4266441379786096646, 219, 219, 267, 267, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_2_3_6_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l suffix1122 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_2_3_6_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r suffix1129 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.l T5_6.r.r ([4057751963089896730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_2_3_6_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l suffix1130 = some suffix1163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.l ([0, 267, 267, 219, 219, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1163
  | decide +kernel

theorem ok_root_2_3_6_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r suffix1163 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.l.r T5_6.r.r ([0, 267, 3904629154911569306, 219, 219, 267, 13, 219, 219, 267, 267, 219, 219, 267, 267, 219, 219, 267, 4607208365661368566, 219, 219, 267, 267, 4183870438162895582, 267, 267, 219, 219, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_2_3_6_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l suffix1195 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.l ([2371492026722268134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_2_3_6_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r suffix1196 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.l T5_6.r.r ([3573266671969103878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_2_3_6_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l suffix1197 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.l ([1786516381495538882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_2_3_6_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.l.r T5_6.r.r ([3245004971472113670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
