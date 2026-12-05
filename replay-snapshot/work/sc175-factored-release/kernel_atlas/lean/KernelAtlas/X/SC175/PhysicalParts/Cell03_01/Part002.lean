import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_6_6 : run_root_1_6 T5_6 suffix2163 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_6 ([0, 2578480148423806982, 1272408778548965518, 0, 1434012299822534662, 1, 1245975380481414530, 1795759201016393734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6_7 : run_root_1_6 T5_7 suffix2171 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6_8 : run_root_1_6 T5_8 suffix2171 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6_9 : run_root_1_6 T5_9 suffix2171 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6_10 : run_root_1_6 T5_10 suffix2171 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6_11 : run_root_1_6 T5_11 suffix2171 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix45 = some suffix2171 := by
  have h12 : allH [] run_root_1_6 suffix2171 = some suffix2171 := rfl
  have h11 := prepend (f := run_root_1_6) ok_root_1_6_11 h12
  have h10 := prepend (f := run_root_1_6) ok_root_1_6_10 h11
  have h9 := prepend (f := run_root_1_6) ok_root_1_6_9 h10
  have h8 := prepend (f := run_root_1_6) ok_root_1_6_8 h9
  have h7 := prepend (f := run_root_1_6) ok_root_1_6_7 h8
  have h6 := prepend (f := run_root_1_6) ok_root_1_6_6 h7
  have h5 := prepend (f := run_root_1_6) ok_root_1_6_5 h6
  have h4 := prepend (f := run_root_1_6) ok_root_1_6_4 h5
  have h3 := prepend (f := run_root_1_6) ok_root_1_6_3 h4
  have h2 := prepend (f := run_root_1_6) ok_root_1_6_2 h3
  have h1 := prepend (f := run_root_1_6) ok_root_1_6_1 h2
  have h0 := prepend (f := run_root_1_6) ok_root_1_6_0 h1
  exact h0

theorem ok_root_1_7 : run_root_1 T4_7 suffix2171 = some suffix2245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([7354520101539486, 0, 9, 1931251380595910354, 0, 3539493165799490078, 3074729507948216326, 0, 9, 2751038205064709094, 9, 9, 2291635747031254938, 2562212828344320510, 9, 1016959929698104142, 2534909119947851466, 9, 0, 2966423661007609862, 1633236043446112262, 2750198179930202118, 1, 1498084040122978310, 1, 3039523573844402182, 1246775460679487782, 1957301179343106054, 9, 2831641256108285958, 3327453885981050642, 3737826501164244998, 2561596311558809330, 2661405707931693110, 3030419788946010134, 3183920254285946886, 4003429062270451718, 0, 2111729471196350162, 2337323457515675654, 990008245411006154, 593850623979999686, 2346004449541178866, 1161171359400617546, 2129920363577360390, 458725043367006518, 783080363222111610, 0, 2588077449777029126, 1417045592411222022, 1, 1, 2706090196430577670, 1, 900095269993607174, 1822210800063983622, 1661247295392575494, 1, 1354030322063396870, 2462772757547925510, 1, 791912036492079110, 1, 2552294968671338502, 3048380381535092742, 2021498951406757298, 1958554144997683206, 2579796030022197254, 0, 2641891637859221510, 1, 2290971412148453382, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2245
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix2245 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0, 1, 7134905479761854, 313739052856250358, 475754496097169406, 7531760164105342, 3353944496938975910, 3344470951548616710, 3771345123383304198, 2748911018177874810, 0, 1551806738085359198, 1686782785544597150, 1114711283852414830, 1370941559522185214, 1776933942703164710, 1911857213512158534] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix2262 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 4087133880092870002, 4608236482177131294, 3985692510221059586, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix2267 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([3807611369744632450, 3969266173465487802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix2269 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix2269 := by
  have h12 : allH [] run_root_1 suffix2269 = some suffix2269 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix2269 = some suffix2424 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([17, 0, 17, 0, 0, 0, 21, 6766689302763602, 0, 7576748173777346, 854543782894426290, 7479841602406554, 8012420898600898, 0, 0, 7181207589919058, 7005054333786434, 6618061011720330, 7198731291302114, 6811772349954010, 7093066652678418, 0, 6301719734081122, 0, 7471667202103514, 6996807598511938, 7375313981617706, 7436388659427434, 7049489881192186, 7735652937816026, 7348805762127330, 7374781715642498, 7744500511750082, 0, 6539514625094890, 6856517244326646, 6935063538710210, 7304868330673466, 791690960902051994, 224228681059398978, 0, 21, 6758738437576762, 7225051031197834, 6917256864110490, 21, 7136987164350650, 21, 21, 6996353082439522, 21, 21, 0, 6354161519449922, 6503935426156090, 5, 6793957169502106, 21, 6679771429107226, 6240104720561194, 21, 6899441650104170, 6547624185796074, 0, 7427515500197906, 7110968210757314, 7682782217484162, 7366295112136106, 7207570514368490, 6970187923658530, 7137425159001730, 7664915144915298, 7374696059492402, 9, 7682816543668082, 7409846201825234, 7163667610408594, 7638716113008434, 7392589098972530, 21, 21, 7163736246056546, 7603274051066114, 7374618947155954, 7647529369114418, 21, 7339571963762554, 0, 6706528815535314, 24131864633536982, 6961950260769510, 402750986994487302, 6671258501985802, 6838547310515458, 7014134054303378, 5, 7322331923428642, 6847627089908102, 7075904114554450, 6847163308463290, 6390016158593510, 7076187935019734, 366924405667598342, 6776717187642874, 6926422425228522, 7093213126293098, 6715101939356714, 7357413417530626, 6979431171969446, 6952492859668226, 5, 7119790207784506, 6838487407449202, 21, 7304164706293498, 7137142303454602, 7497004610558106, 7338443494635410, 8091238028154746, 0, 7269005726603298, 7638801827927834, 7234311132271626, 7295316889114594, 6969862001178122, 7612302173214442, 7286959050953754, 0, 6511989488522126, 961829667516051462, 187808356537200846, 0, 0, 1426725399151531114, 1543603580596424710, 1526121095683969630, 332887869850726886, 1142791975967608838, 2039038817380397062, 7744510280610318, 1107145558490011146, 513145886671368198, 1949573973259186182, 0, 1876332898629496838, 1525447960152018950, 2228027008090046470, 0, 61019302830878718, 21, 3011939180326159134, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2424
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix2424 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2161735227232890158, 1936555512403913822, 1774425779697372662, 0, 1270022665061043446, 1161936385664748950, 0, 0, 0, 17, 1360094323271691486, 887216242428161462, 626007953117785542, 436856786040262246, 4810160369815038, 4977114372042262, 17, 1540238316302576902, 968280992255675886, 0, 148661551361118206, 5275829372595830, 824165263123132270, 0, 0, 6653314077706706, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2451 = some suffix2473 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 5764848469085518, 0, 5628440760511806, 6089785142258674, 671044269682138982, 5100378743103086, 0, 6204511377427974, 43010520758886398, 7118248917585174, 1140574925337378702, 5825471731621758, 0, 0, 6678556564884354, 8994320412208574, 8205003813087722, 0, 0, 7889352905742266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2473
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2473 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1660397445691697602, 0, 0, 1669563356873229994, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2478 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 3081881627523599878, 0, 3225715804479687442, 3216264866384202090, 9, 9, 2964203595242638606, 2855519636796410778, 3018866344098802578, 2901408227028126306, 0, 0, 0, 2317773681044907642, 2290620412468835310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add v.v) T1_3 T2_1 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix2496 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix2496 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix2496 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix2496 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([0, 2532970326120209854, 0, 2315976105582173502, 2072456270515317074, 2191277460853626962, 1713738404346958590, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

noncomputable def run_root_7_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add T4_4.v).add v.v) T1_3 T2_1 T3_7 T4_4 v

theorem ok_root_7_4_0 : run_root_7_4 T5_0 suffix2504 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_7_4_1 : run_root_7_4 T5_1 suffix2504 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_7_4_2 : run_root_7_4 T5_2 suffix2504 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_7_4_3 : run_root_7_4 T5_3 suffix2504 = some suffix2504 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2504
  | decide +kernel

theorem ok_root_7_4_4 : run_root_7_4 T5_4 suffix2504 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_4 ([0, 3663321655671094446, 3208870260379934718, 0, 9, 2190521828345216534, 2820788254906269390, 2189866029328445438, 2685476835044061182, 2640137695599849470, 5, 1785136255000911790, 2514867914004914174, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 3235232700387896486, 9, 3154281551929814870, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 9, 2334847563318943486, 0, 5, 0, 543, 543, 1231, 543, 863, 543, 863, 863, 543, 543, 5, 0, 0, 543, 1231, 543, 543, 863, 863, 543, 543, 4183841404043191846, 2589549852203896838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.l suffix2579 = some suffix2580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.l ([2871282253580666394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2580
  | decide +kernel

theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.r suffix2580 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.l T5_5.r ([3126716396845704570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.l suffix2581 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.l ([3352617167360083810] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.r suffix2582 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.l T4_4.r T5_5.r ([3172271362113209286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.l suffix2583 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.l ([3344507661260599838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.r suffix2584 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.l T5_5.r ([2875763426189811718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.l suffix2585 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.l ([3299708609223974918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.r suffix2586 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_7.r T4_4.r T5_5.r ([2785963656991645702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.l suffix2587 = some suffix2672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.l ([0, 2450670676685885294, 13, 2775114026493685294, 2747819998954065302, 2154273129131269230, 2127084405717527274, 3308588813676721886, 2844053947643356546, 2153450521935220734, 2126156417119833926, 2585795707786735502, 2549459322390105854, 1766893192542199270, 1757710071536561206, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 543, 543, 543, 543, 543, 543, 47, 47, 47, 47, 47, 47, 47, 47, 2010421823724972642, 2018751628329717742, 1982533809934536422, 1632242600252185966, 1614052280037895106] ++ tail) = some tail from by
      intro tail
      rfl) suffix2672
  | decide +kernel

theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.r suffix2672 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.l T5_5.r ([0, 2711545194798509262, 2469190851358410842, 13, 13, 2486162911905582638, 2378199666444766310, 1739598916130065058, 13, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 47, 13, 47, 47, 47, 47, 47, 2063796516432185314, 13, 1595932328563518002, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.l suffix2709 = some suffix2850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.l ([0, 9, 9, 3207974041903975226, 3180680272062482786, 9, 9, 2928332548077669902, 2883050523192495494, 9, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 543, 47, 543, 543, 543, 47, 543, 543, 47, 47, 543, 47, 47, 47, 47, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 47, 47, 543, 47, 0, 543, 543, 543, 543, 543, 543, 543, 543, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 2451677829546961370, 9, 9, 2415037162536832430, 2390628034463852714, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 9, 0, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix2850
  | decide +kernel

theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.r suffix2850 = some suffix2921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.l T4_4.r T5_5.r ([0, 2955073293635701674, 3009530447071069962, 2820541990870418642, 3527536316150228458, 2837794908061232342, 2765588106859596762, 3099293472187345898, 0, 47, 47, 543, 3026769676629298662, 47, 47, 543, 3360097926648834642, 47, 47, 47, 47, 47, 47, 47, 47, 543, 13, 543, 2567570134325833318, 543, 13, 543, 543, 47, 47, 47, 47, 47, 47, 47, 47, 2604100927827289730, 3249051620225868482, 3369589546675320034, 2370560259998459906, 13, 9, 2351784706722401550, 9, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 47, 543, 543, 543, 543, 543, 543, 1965139536780576706, 2631548955009599746, 2478461932758689482] ++ tail) = some tail from by
      intro tail
      rfl) suffix2921
  | decide +kernel

theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.l suffix2921 = some suffix3021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.l ([0, 1912265965404428186, 1822062289235621282, 2380878078583821578, 3340012857017856774, 2183294607571304454, 1515949103832373474, 1344680728876881666, 0, 543, 543, 543, 543, 863, 863, 543, 543, 543, 543, 543, 543, 863, 863, 543, 543, 543, 543, 543, 5, 543, 543, 543, 543, 543, 1231, 543, 543, 543, 0, 543, 47, 543, 47, 863, 738115229174468918, 543, 1418025980924801030, 47, 47, 47, 47, 863, 47, 47, 47, 543, 543, 543, 543, 782772804041839794, 638772128509858742, 543, 543, 543, 47, 47, 47, 543, 458610559827317842, 543, 47, 5, 1256019960807821502, 1814738327732056070, 0, 863, 1274174422529994758, 863, 863, 1, 863, 863, 863, 863, 863, 1454317909383778310, 863, 863, 1202266405157089286, 1301195951558012934, 711383232733516214, 603472832415961214, 863, 1134668318570582022, 863, 1472314681355882502, 1723378921443366146, 1345208236491413602, 1210003748429370986, 1152753854454960142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3021
  | decide +kernel

theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.r suffix3021 = some suffix3068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.l T5_5.r ([0, 1794917546236752838, 2200399842232336550, 2155310734485798918, 2165038213269798918, 1326543185124406538, 13, 0, 47, 47, 47, 47, 738150387852480518, 13, 1516955497294520326, 1597905803855306758, 47, 47, 47, 47, 47, 47, 47, 47, 13, 543, 13, 13, 783247827861303302, 13, 47, 47, 47, 47, 47, 47, 47, 47, 1695961422545854470, 1372770279902482438, 1894958523701755910, 1930815736647557126, 1696234178452869934, 1200847015652545674, 13, 1345915747633590278, 1480733259017379846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3068
  | decide +kernel

theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.l suffix3068 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.l ([0, 3547688613368606806, 2948216801195491334, 3407486359771029510, 2480342602857676806, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 543, 47, 543, 543, 543, 543, 543, 543, 47, 47, 543, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 47, 543, 47, 543, 543, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 0, 863, 863, 863, 863, 863, 863, 863, 863, 543, 543, 0, 863, 863, 863, 863, 863, 863, 863, 543, 863, 863, 863, 863, 863, 1670358767164682246, 1724296366518329350, 543, 2057368863952617478, 543, 543, 543, 543, 863, 863, 863, 863, 4458561050766136002, 0, 863, 863, 1, 863, 863, 543, 543, 543, 863, 2191858835429159582, 0, 543, 543, 543, 543, 543, 543, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 3030315614805332974, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 1760818337392308230, 1823332067120762886, 2291424480596688902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.r suffix3273 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_7.r T4_4.r T5_5.r ([0, 2668799844199399430, 1, 3002056857698574342, 1, 0, 47, 47, 543, 2965931011867164678, 3600887006094770182, 1, 2489340404841873414, 1, 47, 47, 47, 47, 47, 47, 47, 47, 543, 1389839870210532318, 543, 2020440514785665030, 543, 1, 543, 1, 47, 47, 47, 47, 47, 47, 47, 47, 2299451752378032134, 0, 543, 1, 1, 1, 47, 47, 543, 4483202335576444934, 543, 47, 3254661099519975430, 1, 543, 2956950484099252230, 543, 1, 543, 47, 543, 543, 543, 543, 543, 1, 2731796770935373830, 0, 1, 1, 1, 1, 47, 47, 863, 47, 863, 1, 863, 1, 1, 1, 1, 1661228310813007878, 47, 543, 1, 1, 1, 1, 1, 1, 2543234246934454278, 1, 2119678096257220774, 2092533052686024710, 2614985561460408326, 0, 543, 13, 543, 543, 543, 13, 543, 1, 47, 47, 543, 47, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 1615222161668907022, 3043566915833380870, 2254618297794592774, 1868051335146340358, 1903890955918671878, 2246164243988471814, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.l suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.r suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.l suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.r suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.l suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.r suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.l suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.r suffix3400 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_7.r T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.l suffix3400 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.l ([1839856783528213574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.r suffix3401 = some suffix3402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.l T5_5.r ([1569368127406082146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3402
  | decide +kernel

theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.l suffix3402 = some suffix3403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.l ([1850047056749684778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3403
  | decide +kernel

theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.r suffix3403 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.l T4_4.r T5_5.r ([0, 1515210582600993314, 1965464991576271306, 1893407397840553994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.l suffix3407 = some suffix3407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3407
  | decide +kernel

theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.r suffix3407 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.l T5_5.r ([1237513529474372046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.l suffix3408 = some suffix3411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.l ([0, 1165161265824831138, 1669590811740751154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3411
  | decide +kernel

theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.r suffix3411 = some suffix3418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_3.r T2_1.r T3_7.r T4_4.r T5_5.r ([0, 1165029324522276066, 13, 1633412481375773486, 1606320515052306782, 1805097920523321350, 1858921119136612358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3418
  | decide +kernel

theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_3 T2_1 T3_7 T4_4 T5_5 suffix2578 = some suffix3418 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_1 T3_7 T4_4 T5_5 suffix2579 = some suffix3418
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2580)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2584)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2672)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3401)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3403)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3407)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3411)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix3418 = some suffix3427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_6 ([0, 2964657179336385206, 2929147351508115830, 2333981707891967114, 2577585105563091774, 2182129627007590406, 2371526800995500038, 2010817647476474906, 1948619693462323206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3427
  | decide +kernel

theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix3427 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_7 ([2830120241532207110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix3428 = some suffix3428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3428
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix2504 = some suffix3428 := by
  have h12 : allH [] run_root_7_4 suffix3428 = some suffix3428 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

theorem ok_root_7_5 : run_root_7 T4_5 suffix3428 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 0, 0, 9, 9, 0, 3743760813965563786, 9, 0, 4312611898919170054, 3691556556331589638, 0, 3492878100728856582, 1, 3029237055066038278, 2713897069091323910, 2543260841178980358, 1, 9, 2560484847036999314, 2895295157125489022, 0, 2272914831694651734, 2164713954396643334, 0, 2470816905538666502, 2344374290426577710, 2227869112299266054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix3456 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix3456 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix3456 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix3456 = some suffix3458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3458
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix3458 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix3460 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2496 = some suffix3460 := by
  have h12 : allH [] run_root_7 suffix3460 = some suffix3460 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add v.v) T1_3 T2_1 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix3460 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([6389204466158982, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix3462 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix3463 = some suffix3464 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3464
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix3464 = some suffix3481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0, 2516789532696113158, 2264064422372302854, 0, 2282408056117166086, 0, 1, 1, 1, 1, 1, 2156167232879353862, 0, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3481
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix3481 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 1, 2318142775840923654, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix3486 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix3486 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix3486 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix3486 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 2191848821929096586, 2344997296890611626, 1787223595105613034, 0, 2966643982775813226, 2470922149207957510, 2705729444922822662, 3029403567332368390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_8.v).add T4_10.v).add v.v) T1_3 T2_1 T3_8 T4_10 v

theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix3495 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix3495 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix3495 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_2 ([0, 1160093906725247098, 6257815374208078, 1016426662263220978, 0, 1741577159424043010, 9, 1778190462837802354, 926746521057245074, 1895275059487712906, 449645701093562834, 1161021409207388282, 0, 1133292365904366386, 7330663534631594, 7647228100377514, 6820142980517078, 7471264104715906, 0, 954585575652635658, 8231597375330090, 1184242459131516314, 8574378404804666, 7940700184008506, 594340633125057866, 8177885298604034, 0, 7277093334612426, 7488027617401466, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
