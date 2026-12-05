import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_3.v).add v.v) T1_11 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 7884136099323414, 0, 0, 0, 7673304644463766, 7778866467769598, 7924182231383638, 7629453170944978, 7585751693770030, 21, 7716864596532854, 7382887914777950, 0, 0, 21, 7128518116207630, 0, 1499694774021860202, 54038839083690658, 8705299646639262, 1264697863995443738, 8009717904165002, 340867401679368190, 7865161287069254] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_1.v).add v.v) T1_11 T2_3 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix26 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0, 0, 8116682339233654] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix29 = some suffix177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 21, 7769743840332950, 21, 8379602831773414, 8063785590180818, 0, 7761196352122238, 7515163504454774, 7752356064587526, 157622797023743974, 0, 7471900448440046, 511786470060572670, 7392366495932102, 412636450393305086, 0, 21, 21, 21, 7225532006739694, 21, 7067357001641510, 21, 7480585208224926, 7383905502960642, 7629732217752614, 7541959863303638, 21, 0, 21, 232001348823801238, 927, 21, 339894225389792982, 927, 927, 21, 151147662048705718, 927, 927, 927, 819, 927, 927, 21, 21, 21, 235, 21, 21, 6918124470074934, 21, 51918936405335478, 21, 21, 21, 7427159992995350, 7277828308774198, 0, 7093908631543558, 6918081260564110, 484255239698182142, 312898903652855806, 7331309014294078, 214180455418101758, 7173082419314070, 331027763765698310, 223424659277676542, 1060574962421829630, 7032412874772398, 943173895326093310, 7269375829343782, 1, 7119945327361430, 6759657339862966, 142280186225848318, 889420194036109310, 6961434769706886, 763020676571754494, 638892157077663742, 1669794456177848230, 0, 772660751413186558, 493244571453460478, 8028996069166654, 638141456831082494, 8678858781419786, 0, 807986733086412798, 927, 225177297667353126, 819, 927, 927, 1272418996811296766, 819, 927, 927, 573773250284728318, 8705126683585346, 8586404660809022, 21, 927, 1929337225601372158, 1821101584372240382, 2903124143773244974, 2120007956806892614, 2920848700709887214, 655943993944723454, 21, 241437456071741438, 2686485144070872294, 0, 1497054333276229478, 1587750006740324350, 2280802963337522990, 1425304276076556230, 2235441846629543646, 3163779549984111974, 3208525567245982918, 9, 1434547836835508222, 2073575318645706750, 1254096435077730302, 2019145472914411518, 3109665178786283054, 3289413339452186246, 3545688162203885158, 7742642789633678, 25844890408972286, 7514356730031374, 0, 178238112333574142, 6890572448362422, 699943460116369406, 638451421605769214, 1273243455818543102, 97909841634996222, 0, 1416471264912248830, 1254034210183041022, 1929046542919389182, 0, 1150682139031138302, 2587205921644522742, 817177195403948030, 2424608678317346814] ++ tail) = some tail from by
      intro tail
      rfl) suffix177
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix177 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 7796123480025426, 0, 0, 21, 21, 21, 0, 927, 927, 927, 679, 927, 927, 927, 927, 21, 927, 927, 7085061368769258, 21, 0, 348690317896699686, 7006042559864054, 447866267413556782, 33869353616395318, 546716760830979430, 0, 420879854080142830, 645795952398036678, 927, 942690402326458366, 927, 927, 564915877310340614, 927, 573887892201459150, 927, 927, 927, 927, 21, 447655160875036486, 816633559016419326, 21, 429834276852145710, 21, 438806291743264246, 927, 627640816194760646, 927, 645611234272776038, 852715243952443366, 348804667630300342, 1014580947915189878, 21, 6478319785590590, 6706562854211238, 663563587701796862, 6469257363353014, 528003003733323774, 86051436772719150, 0, 21336819194918846, 0, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 927, 0, 927, 2920514964571339626, 6969384621035246, 2749201287130938574, 0, 1352868918190321358, 2244071131712081510, 1280442386461920678, 2261712001210994118, 3262234833362287610, 3397017675979021382, 3288922574728821506, 1060019928136396798, 2009650468353617918, 762246456582909950, 1991029577369948158, 3451015383635459654, 3644314655863266814, 0, 21, 0, 21, 7302322693401918, 0, 1068982417465315326, 1901537105539682302, 0, 1324700401259417430, 2766272935100370046, 2774223341487628030] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix26 = some suffix287 := by
  have h12 : allH [] run_root_1 suffix287 = some suffix287 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix287 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([891162975387975054, 2084371332680735870, 873210150179764994, 0, 2246117543040572122, 0, 2894345617855134450, 3389398820608039818, 2578715413083855554, 2974768297191553778, 0, 8819042797476258, 0, 0, 3011289674409785754, 3627491724231531162, 3253446116396907154, 0, 0, 0, 2570272815512328314, 2192730471341070818, 1823338338715646418, 8968386989619698, 305748264810969698, 1238063292706208514] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix313 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 7663469598939138, 746943887624370098, 2489155666568099898, 0, 188725447161376766, 1174713864704176126, 2048209849100913838, 2435145582925573058, 0, 7856982915140594, 8309422341283406, 7822098729716578, 441163653524958686, 8142229125225106, 1598087380020784374, 8985729392295230, 0, 8379989111568890, 1418164426137138786, 2804675045148342186, 0, 0, 2273205111611034626, 1247334373388877190, 0, 0, 2769032653452277754, 2741523417986447050, 2192606510834063698, 1588755171993712546, 1525924233194347018, 422419179799280018, 1760005861095041618, 1444613149825235554, 692340488760851058, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add v.v) T1_11 T2_3 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix352 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0, 1750345024962305254, 0, 7338126910434558, 21, 7592981437369034, 2227041091704593090, 0, 1298710325471651154, 1426704306472385306, 1430769767979734698, 141478185528453458, 9, 0, 0, 7396173767468394, 0, 530868364488434558, 502222697857570418, 0, 710713949531664678, 2435139598053438554, 2749872447861721010, 3590558282545985794] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add v.v) T1_11 T2_3 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix377 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix377 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix377 = some suffix377 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix377
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix377 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([3055288044706864574] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_4_1_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.l suffix379 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.l ([0, 3406638874636836446] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_4_1_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.r suffix381 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_4.r ([0, 693006116977020926, 21, 1125131383683575806, 7975866867420686, 61125411560251390, 6937964715752546, 0, 582676994657374206, 475, 320272777798789218, 1388104373499219966, 475, 475, 475, 475, 4411029672754682610, 550993313919860734, 4509871249878629074, 475, 2901405078807636482, 0, 475, 475, 475, 475, 5952982782443150, 21, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 5513942218168050, 475, 21, 21, 475, 475, 6141416293502834, 21, 475, 475, 2102834127178498046, 486139480782852094, 2372891422917337086, 954363969036677118, 759372062132661926, 0, 7680333060144642, 583, 871676716665326226, 583, 583, 583, 583, 583, 583, 583, 1253945577857280674, 21, 790373823271750098, 0, 475, 475, 4519582247648500442, 844157830407221106, 4582491793349802698, 475, 3800356394289511998, 475, 4501778843589196498, 475, 3951855904450083578, 475, 4258346969271335570, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 191593117438545918, 475, 475, 475, 1983299606755789498, 6801054555000042, 475, 475, 2913490314881294294, 7693024680615398, 475, 475, 655490212130921918, 1587316945053461042, 475, 475, 6141806457797090, 6941156296887138, 2578249221926194214, 258649209806089358] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_4_1_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.l suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_4_1_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.r suffix500 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_4.r ([0, 1489605868975534078, 7984284701642582, 304988308250976254, 0, 475, 475, 475, 475, 475, 475, 475, 51, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 2495051376395930894, 0, 475, 51, 475, 475, 475, 475, 51, 51, 51, 51, 475, 2579687380991979334, 1318944046049193982, 1669942929715990526, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 51, 51, 475, 51, 51, 0, 475, 475, 51, 475, 51, 51, 51, 51, 475, 475, 475, 475, 51, 475, 51, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 5336526334155338, 1280385696937286546, 1937449447524047570] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_4_1_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.l suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.l ([2140082057840795126] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_4_1_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.r suffix642 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_4.r ([0, 807606773955267674, 6283292308687434, 0, 356472948305973066, 1083, 2738318637934109622, 3959602149147489922, 843393442192944602, 3968468576554288770, 1009415102372249510, 9, 3188915734405121050, 923921252749692926, 0, 1083, 21, 1083, 475, 1864559338869113446, 21, 1083, 1083, 307641373468814498, 256731051642917294, 475, 475, 2432249974112076502, 1594413901769970086, 1083, 1083, 1215979411203191726, 21, 208438727126908358, 21, 266404791164919674, 475, 9, 1495317031882486310, 2459148280545182574, 1720408923471712862, 1567770183817880478, 2738379970066851146, 1927697308035318742, 1398193510486301374, 0, 673321065212934746, 583, 9, 583, 583, 583, 9, 583, 9, 21, 9, 9, 0, 1267180055722437794, 4590347383946663738, 475, 9, 3644042784422806666, 9, 4608528813725939410, 9, 9, 9, 3743385266309908042, 4437330412293601034, 0, 808019898269670258, 583, 475, 475, 9, 583, 1083, 475, 583, 583, 475, 475, 9, 583, 3599121137358480374, 475, 668249739628825746, 186562770766351206, 475, 475, 9, 9, 2972813303855850462, 2306122718957445838, 9, 650829012973927010, 475, 475, 9, 9, 9, 9, 9, 3333303240587003250, 2630662989147259862, 21, 824578938523260514, 1415389932476057226, 2928374252201191474, 717556062971493518, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_4_1_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.l suffix755 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.l ([3116496370876238346] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_4_1_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.r suffix756 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_4.r ([0, 0, 1211571580029313022, 51, 2819277817981019094, 3941297436618925690, 475, 51, 3224830147855131698, 51, 3098860921726952858, 0, 475, 475, 475, 475, 1083, 1083, 1083, 475, 475, 475, 51, 475, 475, 475, 51, 475, 1549245577386169354, 475, 475, 1531231470884229854, 475, 475, 475, 475, 2567137845859369878, 475, 475, 475, 2783230621020358482, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 475, 475, 2846281514162144658, 2224785152124208226, 17, 2369259326617354130, 0, 475, 475, 51, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 3544602020799367058, 0, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 475, 475, 51, 51, 51, 475, 51, 475, 475, 51, 51, 475, 475, 51, 51, 3396001688570447234, 2801465386013762570, 3404727361258841522, 2909331788753650802, 1351095234128524906, 1855489449986791090, 2053648194477155642, 3099115085006620698, 941820786809667354, 2486142201540519610, 2567242823450100994, 2711173233334011226] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_4_1_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.l suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.l ([3011307269427756034] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_4_1_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.r suffix894 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_4.r ([0, 2076093626366943230, 2373111136188993438, 3664610690158640130, 738212910044010994, 3646288428284844954, 0, 3755364378422296086, 583, 475, 475, 583, 583, 475, 475, 583, 3989208511778520238, 475, 4546973169394842154, 583, 4492850809029327378, 475, 2886468717125582702, 475, 475, 4195525272827017810, 660684236341144370, 475, 475, 3619948526605901038, 4177519670452656546, 4321643654462052882, 4168424510259411354, 3601314004687804954, 2146510588134107858, 2515515486307601066, 3209219362264631778] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.l suffix931 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.r suffix931 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.l T4_1.r T5_4.r ([0, 13, 2570838511353032326, 2714575467555089822, 3591910981188512538, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 3555574320905816762, 0, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 13, 3583053315523717610, 3546760635689265594, 1366631388704034698, 2902174143277672962, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_4_1_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.l suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.l ([3361929132844784330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_4_1_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.r suffix1003 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.l T5_4.r ([0, 9, 0, 583, 583, 583, 9, 4203600387989035066, 0, 583, 583, 475, 475, 9, 583, 9, 583, 9, 583, 4609082803958118162, 583, 583, 9, 583, 9, 583, 4437471072472626826, 475, 9, 9, 9, 9, 9, 9, 4410546214551901658, 9, 9, 9, 9, 9, 3297608617793668086, 4158819392514004570, 9, 9, 1366707289923480266, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_4_1_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.l suffix1050 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_4_1_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.r suffix1050 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.l T2_3.r T3_4.r T4_1.r T5_4.r ([0, 4203186834178578450, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 4446232453569324274, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 9, 475, 475, 475, 4184763331444729850, 0, 51, 475, 51, 51, 51, 51, 51, 51, 475, 475, 475, 475, 475, 475, 51, 51, 475, 475, 475, 475, 475, 475, 51, 51, 475, 475, 475, 475, 475, 475, 475, 475, 3878378940281570746, 3378365444751606810, 3851014243350250954, 3432091912212038738, 4212528199069025898, 4194161879512884850, 3878704318414136394, 3869397996162368618, 1726313099047697570, 3216278743415129850, 3126119661815678234, 3206876540313175362, 3717070589980723018, 3716789114953983826, 9, 3653180993065510250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_4_1_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.l suffix1135 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_4_1_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.r suffix1135 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.l T5_4.r ([96476175331683066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_4_1_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.l suffix1136 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_4_1_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.r suffix1136 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.l T4_1.r T5_4.r ([1077437944005253794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_4_1_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.l suffix1137 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_4_1_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.r suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.l T5_4.r ([978360053577492722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_4_1_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.l suffix1138 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_4_1_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.r suffix1138 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.l T3_4.r T4_1.r T5_4.r ([1738579693150591114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_4_1_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.l suffix1139 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_4_1_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.r suffix1139 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.l T5_4.r ([1812848391599065538] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_4_1_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.l suffix1140 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_4_1_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.r suffix1140 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.l.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.l T4_1.r T5_4.r ([2271863709635307890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_4_1_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.l suffix1141 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_4_1_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.r suffix1141 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.l.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.l T5_4.r ([1452033820350184250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_4_1_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.l suffix1142 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.l.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_4_1_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.r suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_3.r.v).add T3_4.r.v).add T4_1.r.v).add T5_4.r.v) T1_11.r T2_3.r T3_4.r T4_1.r T5_4.r ([2005003936223186466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_4_1_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_3.v).add T3_4.v).add T4_1.v).add T5_4.v) T1_11 T2_3 T3_4 T4_1 T5_4 suffix378 = some suffix1143 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_3 T3_4 T4_1 T5_4 suffix379 = some suffix1143
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
            · exact ok_root_4_1_4_b0
            · exact ok_root_4_1_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_4_1_4_b2
            · exact ok_root_4_1_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_4_1_4_b4
            · exact ok_root_4_1_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix756)
            · exact ok_root_4_1_4_b6
            · exact ok_root_4_1_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
            · exact ok_root_4_1_4_b8
            · exact ok_root_4_1_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_4_1_4_b10
            · exact ok_root_4_1_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_4_1_4_b12
            · exact ok_root_4_1_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_4_1_4_b14
            · exact ok_root_4_1_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_4_1_4_b16
            · exact ok_root_4_1_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_4_1_4_b18
            · exact ok_root_4_1_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1137)
            · exact ok_root_4_1_4_b20
            · exact ok_root_4_1_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1138)
            · exact ok_root_4_1_4_b22
            · exact ok_root_4_1_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1139)
            · exact ok_root_4_1_4_b24
            · exact ok_root_4_1_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_4_1_4_b26
            · exact ok_root_4_1_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
            · exact ok_root_4_1_4_b28
            · exact ok_root_4_1_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_4_1_4_b30
            · exact ok_root_4_1_4_b31

theorem ok_root_4_1_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.l suffix1144 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.l ([0, 21, 21, 0, 475, 475, 475, 475, 475, 475, 21, 21, 8027687237250138, 21, 0, 583, 583, 583, 583, 583, 583, 583, 21, 0, 475, 583, 475, 475, 475, 583, 475, 475, 475, 583, 475, 475, 475, 583, 475, 475, 21, 475, 21, 475, 475, 21, 21, 475, 475, 583, 583, 475, 475, 0, 475, 583, 475, 21, 583, 475, 583, 21, 475, 21, 21, 21, 6528705559247130, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_4_1_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.r suffix1212 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.l T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_4_1_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.l suffix1213 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.l ([0, 7505714070129670, 21, 7452765487062198, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 6494619834824754, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 6221932386605106, 7420223857696466, 7664017874029582, 134357314595602430, 7690277044239526, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 6019081735493786, 5407581765802146, 7618904162688334, 21, 7503992237604470, 6035738109598042, 6318080103249962, 410739176556722522, 5895713221040162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_4_1_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.r suffix1393 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.l.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.l T4_1.r T5_5.r ([0, 21, 7418027950807874, 6644144817854426, 6459435420973018, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_4_1_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.l suffix1400 = some suffix1449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.l ([0, 21, 5355716256290010, 21, 986480677093823086, 7387025809835642, 21, 0, 583, 583, 475, 475, 583, 583, 475, 583, 583, 583, 475, 475, 583, 583, 475, 475, 21, 475, 475, 21, 21, 1540361789889565126, 21, 583, 583, 475, 475, 583, 583, 475, 583, 5703110399505302, 1478041187358949894, 1819989140388602446, 968853280907587830, 21, 21, 6322024249100878, 21, 1549755321452393366, 716642613624148614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1449
  | decide +kernel

theorem ok_root_4_1_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.r suffix1449 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.l T5_5.r ([6529410273670426] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_4_1_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.l suffix1450 = some suffix1576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.l.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.l ([0, 157695191564678210, 5443766995145962, 977288364312737018, 185059952367236242, 1468180861428290334, 553950648240910806, 1855490197227279366, 1170943474832937718, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 113186935027004142, 0, 51, 475, 51, 475, 51, 475, 51, 51, 475, 475, 51, 475, 51, 475, 51, 51, 475, 475, 475, 475, 475, 475, 51, 475, 475, 475, 475, 475, 475, 475, 51, 475, 0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 2107893906479776414, 1333319232074043734, 2341878639440737078, 1684353540555272678, 139645205132342586, 21, 977288055217657274, 1333072649285702698, 17, 5358474127690874, 77122498512024650, 580969981994843642, 590136842926421090, 1882704897090122710, 1139664173219271366, 2161734448179180610, 1522223704870253366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1576
  | decide +kernel

theorem ok_root_4_1_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.r suffix1576 = some suffix1577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.l.v).add T3_4.r.v).add T4_1.r.v).add T5_5.r.v) T1_11.l T2_3.l T3_4.r T4_1.r T5_5.r ([136452891605988550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1577
  | decide +kernel

theorem ok_root_4_1_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.l suffix1577 = some suffix1686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.l.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.l ([0, 423335002975899582, 918660292376702974, 0, 21, 395505765720755726, 21, 1219, 1219, 21, 0, 583, 583, 583, 583, 583, 583, 126098293181453618, 0, 583, 583, 475, 475, 583, 583, 475, 475, 583, 583, 475, 583, 583, 583, 475, 475, 8449381331581754, 583, 475, 475, 583, 583, 475, 475, 2976373584115408494, 234183537892845698, 576056140259253082, 63046223914625438, 583, 583, 475, 583, 0, 583, 583, 583, 583, 583, 475, 583, 583, 583, 583, 583, 583, 583, 583, 21, 21, 21, 583, 583, 583, 8963986731247558, 21, 583, 583, 583, 2561998438108867966, 1274514413707128406, 2894503950438090818, 0, 3854162095541648494, 583, 583, 583, 583, 583, 583, 3691874179424762902, 3273206539687611534, 4213407730105137314, 583, 0, 583, 1219, 583, 583, 583, 583, 734083023189706490, 583, 583, 368815788400430982, 21, 7195693566363994, 664412894845213154, 6695530968569802, 2641669052499478730, 1434563615606687434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1686
  | decide +kernel

theorem ok_root_4_1_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.r suffix1686 = some suffix1692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_3.r.v).add T3_4.l.v).add T4_1.l.v).add T5_5.r.v) T1_11.l T2_3.r T3_4.l T4_1.l T5_5.r ([0, 7699142464613178, 6872517229942458, 160266279448179182, 21, 213851661527667914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1692
  | decide +kernel

theorem ok_root_4_1_5_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l suffix1693 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.l ([0, 475, 475, 475, 475, 475, 475, 475, 475, 1219, 1219, 475, 1219, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_4_1_5_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r suffix1718 = some suffix1741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.l T5_5.l.r ([0, 1219, 1219, 1219, 475, 1219, 475, 1219, 1219, 1219, 1219, 1219, 1219, 475, 1219, 475, 21, 475, 21, 1219, 143348021024427654, 475, 1219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1741
  | decide +kernel

theorem ok_root_4_1_5_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l suffix1741 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.l ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 1219, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_4_1_5_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r suffix1763 = some suffix1787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.l T4_1.r.r T5_5.l.r ([0, 475, 1219, 1116107725011684774, 475, 475, 475, 475, 1219, 1219, 1219, 1219, 475, 1219, 475, 903, 475, 475, 475, 475, 475, 1219, 475, 1219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1787
  | decide +kernel

theorem ok_root_4_1_5_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l suffix1787 = some suffix1820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.l.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.l ([0, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix1820
  | decide +kernel

theorem ok_root_4_1_5_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r suffix1820 = some suffix1853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_3.r.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_5.l.r.v) T1_11.l.l T2_3.r.l T3_4.l.r T4_1.r.l T5_5.l.r ([0, 475, 1219, 475, 475, 475, 475, 475, 475, 475, 1219, 475, 475, 475, 583, 475, 475, 475, 21, 475, 475, 475, 475, 475, 475, 475, 8673874148247282, 475, 475, 475, 583, 475, 475] ++ tail) = some tail from by
      intro tail
      rfl) suffix1853
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_03
