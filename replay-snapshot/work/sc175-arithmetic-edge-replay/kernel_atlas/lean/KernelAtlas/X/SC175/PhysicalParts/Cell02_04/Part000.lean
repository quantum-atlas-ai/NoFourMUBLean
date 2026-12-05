import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_4.v).add v.v) T1_2 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([6564688919694066, 6397219563555762, 8186450905220954, 17, 5, 17, 17, 21, 8441296555854506, 1634803952891640314, 3093328057222567978] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 328769811559968262, 0, 6406822556633938, 6063122521992114, 21, 8265383772129410, 8950856173807698, 17, 17, 3201722465150009350, 2093248718579964418, 0, 0, 17, 3426179394134598698, 0, 0, 2094169573200681514, 2903981739936147170, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add v.v) T1_2 T2_4 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_4 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix32 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([0, 8783051909770790, 2444482637247773902, 8292639741116030, 0, 8862715527946110, 1174968919481641946, 1044285365869305406, 8371108358614462, 8976935356681526, 8265547037720294, 8730696769011510, 8669621856447822, 621413193152793370, 576236459754974446, 1097718559724805758, 2102037619784432642, 2164446809907272886, 8169099276861350, 0, 707, 936471653537360826, 314580042753630206, 864229342115413574, 707, 707, 707, 1295, 707, 707, 707, 1417996174120270690, 707, 707, 707, 707, 707, 707, 1425874651304697406, 2146326841344924758, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 611093018107191198, 0, 791473750787759966, 1228379475511615030, 1453203640104787438, 224192064634855422, 341540042122092542, 503164656139976702, 791429753167945598, 818859781165948646, 1390851474346679550, 107555205897494526, 450144466934873846, 485488357816672198, 881892455039901374, 1668822955250949574, 2182100976599571598, 1803807927560052094, 2181995663833701542, 1097033177207152430, 1668805217178623446, 1389573716265934462, 1821760676209630606, 1669156717427957094, 2218551329331092474, 2218349409773558830, 707, 707, 1407877956600077838, 1867147949604084982, 936269816078016038, 2165277052839614882, 8678508629401262, 0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 539522963351805710, 1345754051450641678, 1151506355274653550, 972693964837493466] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix150 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([0, 1422240288409462914, 13, 1741600037158538066, 2785863427683358846, 13, 0, 2318302682569156546, 13, 13, 0, 1044681189172168970, 1279, 13, 1279, 495391971413068250, 1279, 342269498442763066, 1279, 13, 13, 13, 846672338973337818, 13, 783533983469275642, 13, 1508288068243736618, 1279, 1409112119698827722, 1279, 774614968139434250, 1279, 576456447498234610, 1279, 1823337732066338666, 13, 1769224168003045530, 13, 1256297595100588002, 2138580909684278546, 1202148846723852610, 2057428155649762906, 2795613874079638538, 1390904206983604906, 2552318339311765090, 2021311397629314802, 13, 1913128249737472162, 13, 3299458481330202202, 3970248535019995814, 3146089932595419498, 3816950226088355154, 0, 2219390616836237074, 3092715110567994278, 2129169091117771050, 1279, 619, 619, 619, 619, 2327433027352675978, 2975674296747410430, 2282291478239029242, 2912535941243315530, 707, 2759725814787900294, 707, 2696552274961982730, 1295, 4285350975757017430, 3127882440946333770, 619, 619, 619, 619, 619, 707, 3718284450516230774, 3047292155640895298, 3682106120217347082, 707, 707, 707, 3664162090351641398, 0, 1279, 1279, 1279, 1279, 619, 1279, 619, 1279, 13, 13, 1279, 1279, 3434988682013876470, 1279, 1279, 1279, 4402260268569427974, 1279, 1279, 1279, 619, 1279, 619, 619, 4204514880556277774, 4123283416410537990, 4141341340696846718, 1279, 4015337651139395590, 4006154907742322694, 1279, 1279, 0, 2029918504635235122, 1279, 1966648551123467398, 1279, 619, 619, 1327410160095731198, 1279, 2219153122810296698, 2831400779415750306, 2147012043407268586, 13, 1742061833244666394, 1279, 1669907499706645466, 1279, 2929539682985474610, 1279, 2722295274390166346, 1279, 619, 619, 2461077888779164666, 619, 2902948621333330170, 3519827180556191210, 2776716148069300810, 3326067092570707874, 2659859803161549130, 3519844764152448354, 2560587415140080322, 3281004750967682922, 0, 1279, 1279, 1279, 1279, 619, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 619, 619, 619, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 1279, 3011527172048029162, 13, 2777524709328176426, 3610338796612649390, 2714263208689215370, 3484070881479697358, 0, 13, 13, 13, 13, 4114144447278391302, 13, 4510284726256877574, 13, 3943385489900077062, 13, 0, 1183659459622214926, 13, 2497343471950535750, 3609494501284988714, 2624024142232009194, 3344344944014353898, 0, 4275939156072391374, 0, 2687527483470882106, 3344775952086860430, 2660351954304763634, 13, 3452668828875195094] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix365 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix367 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix367 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_0_11 : run_root_2_0 T5_11 suffix367 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix367 := by
  have h12 : allH [] run_root_2_0 suffix367 = some suffix367 := rfl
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

theorem ok_root_2_1 : run_root_2 T4_1 suffix367 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix369 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix369 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix369 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix369 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([94583296115682814, 5110226976353942] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix371 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix371 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix371 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix371 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([1994917106753684930, 1405120413489885854] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix373 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([8363823372364822, 0, 17, 8723895534488394, 0, 17, 2616587472870490558, 486386690251524234, 1896012875730031094, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

noncomputable def run_root_2_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_4.v).add T3_2.v).add T4_11.v).add v.v) T1_2 T2_4 T3_2 T4_11 v

theorem ok_root_2_11_0 : run_root_2_11 T5_0 suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_11_1 : run_root_2_11 T5_1 suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_11_2 : run_root_2_11 T5_2 suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_11_3 : run_root_2_11 T5_3 suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_11_4 : run_root_2_11 T5_4 suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_11_5 : run_root_2_11 T5_5 suffix383 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_11 T5_5 ([0, 288227972942371990, 8433667988524034, 8249087985118342] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_2_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.l suffix388 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.l ([531420871326247874] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_2_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.r suffix389 = some suffix390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.l T5_6.r ([2030450537684002770] ++ tail) = some tail from by
      intro tail
      rfl) suffix390
  | decide +kernel

theorem ok_root_2_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.l suffix390 = some suffix390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix390
  | decide +kernel

theorem ok_root_2_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.r suffix390 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.l T4_11.r T5_6.r ([1895157831076743698] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_2_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.l suffix391 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.l ([8468113677241298] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_2_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.r suffix392 = some suffix393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.l T5_6.r ([621493000818661626] ++ tail) = some tail from by
      intro tail
      rfl) suffix393
  | decide +kernel

theorem ok_root_2_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.l suffix393 = some suffix394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.l ([8283353235065966] ++ tail) = some tail from by
      intro tail
      rfl) suffix394
  | decide +kernel

theorem ok_root_2_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.r suffix394 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.l T3_2.r T4_11.r T5_6.r ([144111054256417786] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.l suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.r suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.l suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.r suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.l T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.l suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.r suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.l suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.r suffix395 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_4.r.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_4.r T3_2.r T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.l suffix395 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.l ([0, 17, 17, 17, 17, 17, 17, 549435725261212434] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_2_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.r suffix403 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.l T5_6.r ([0, 17, 17, 2291764869447959810, 17, 2219742460141913938, 2975881004643976314, 17, 2913543092784320590, 1535723236554336074, 2787081663772459838, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_2_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.l suffix416 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.l ([0, 189147514922134838, 369291637715230190] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_2_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.r suffix419 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.l T4_11.r T5_6.r ([0, 1071764359670901362, 2183511352858035954, 1017580427060173966, 2093316215255247058, 2273556957649443194, 2966684689652934250, 1499509567595399722, 2741746600708580794, 1589194644355292446, 2741487116399798330, 1607490405427366162, 2543684974027032018] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_2_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.l suffix432 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.l ([0, 17, 17, 17, 17, 21, 8415671874972530, 17, 17, 8503607420603470, 8899010666548082, 17, 8697455464786458, 8266481899023362, 8486238011427674, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_2_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.r suffix449 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.r T4_11.l T5_6.r ([0, 17, 17, 522414092626618650, 1616788046524609738, 17, 8872647654812186, 882702272708392490, 17, 17, 17, 1098875252423955866, 2436338174834462726, 0, 191, 191, 191, 191, 17, 191, 191, 191, 17, 17, 17, 17, 1223, 191, 191, 191, 1223, 191, 191, 191, 1223, 1223, 1223, 1223, 17, 17, 17, 1223, 0, 191, 191, 191, 191, 191, 191, 191, 191, 17, 191, 191, 17, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 1223, 17, 191, 191, 17, 191, 191, 191, 477379387675088602, 1778804832837038438, 0, 17, 191, 17, 191, 17, 9005103520053306, 8494982334581442, 8820265734887794, 17, 17, 17, 17, 17, 17, 17, 17, 259, 191, 259, 191, 8618444886079922, 288052598873536354, 259, 191, 17, 17, 259, 17, 17, 17, 259, 162127113463617610, 1409623660775052102, 17, 17, 2175119879763415742, 17, 387306648939358258, 1571752634047935254] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_2_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.l suffix564 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.l ([0, 8617355745496222, 8503015477906894, 8310058939206702, 8222063950859494, 8441682808908770, 8362913233694062, 8670321332088126, 8459275798585150, 8160920494435510, 8310273611861110, 8064198149238142, 8151952946245030, 8960094521199766, 8503418635045890, 8371477625031982] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_2_11_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix581 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l ([279219549941943082] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_2_11_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix582 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r ([1409525535245723434] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_2_11_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix583 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l ([63046639464934766] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_2_11_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix584 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r ([1292212042985335178] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_2_11_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix585 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l ([8661455950261098] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_2_11_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix586 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r ([576457270816147538] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_11_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l ([8503075130027158] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_11_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r ([279219472532179626] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_2_11_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_11_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r ([1724469646140655274] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_11_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_11_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r ([1670276917265238098] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_2_11_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l ([8942373034199762] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_2_11_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r ([945751873962247986] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_2_11_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l ([8784005065305110] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_2_11_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r ([738586068158679330] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_11_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l suffix596 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.l ([0, 191, 191, 54039560519503166, 191, 191, 191, 8696366072868022, 191, 17, 17, 17, 900715543476840986, 17, 17, 8959823905066070, 707, 191, 191, 36025127976861294, 191, 191, 191, 259, 191, 1223, 1223, 396312814749314254, 1223, 259, 191, 259, 621492821494139506] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_2_11_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r suffix629 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_2_11_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l suffix662 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.l ([0, 8880402194923262, 522413235329965342, 224719087710855166, 468238056000855894, 8564425004174830, 191, 8441297233477430, 8818838150471462, 225175960361475558, 909573200899427210, 927446862297398534, 707, 707, 8722312891989718, 707, 305757509929410542, 191, 5, 1471420095459761582, 259, 191, 314264100207239166, 593627383739719566, 252197446933946198, 1238098479537716170, 1354884327262920054, 8792724476870286, 707, 143619316070342654, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_2_11_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r suffix693 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.l T4_11.r.r T5_6.r.r ([0, 191, 191, 1535072172220644170, 2309330668172437538, 191, 191, 657441990678330542, 191, 1715295321667020994, 2336493003048183418, 1715172176649415178, 2318373051640129442, 707, 191, 707, 2003358572093368258, 191, 191, 2200949849028041522, 191, 191, 191, 191, 191, 2120346609531578482, 191, 2165197888245414418, 2786417559716775738, 191, 191, 707, 2561422296201226018] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_2_11_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l suffix726 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.l ([0, 8582514350648186, 191, 707, 191, 8398156847426426, 191, 707, 707, 17, 707, 707, 707, 707, 707, 707, 707, 259, 191, 259, 191, 259, 191, 259, 191, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_2_11_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r suffix759 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 707, 191, 707, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_2_11_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l suffix792 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.l ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 191, 707, 707, 259, 259, 259, 707, 259, 259, 707, 707, 259, 259, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_2_11_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r suffix825 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.l T3_2.r.r T4_11.r.r T5_6.r.r ([0, 191, 191, 707, 191, 191, 191, 707, 707, 707, 191, 707, 707, 707, 707, 707, 707, 191, 191, 191, 191, 191, 191, 707, 191, 191, 191, 707, 191, 707, 191, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_2_11_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.l ([837665586411342226] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_2_11_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r suffix859 = some suffix860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.l T5_6.r.r ([2138748035476645170] ++ tail) = some tail from by
      intro tail
      rfl) suffix860
  | decide +kernel

theorem ok_root_2_11_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l suffix860 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.l ([693550175663070270] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_2_11_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r suffix861 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.l T4_11.r.r T5_6.r.r ([2147482556228683626] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_2_11_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.l ([135104881280453186] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_2_11_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r suffix863 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.l T5_6.r.r ([0, 17, 17, 707, 707, 707, 17, 707, 707, 707, 17, 707, 707, 17, 2175084695240634950, 707, 707, 707, 1778917899104825966, 707, 707, 17, 17, 707, 707, 17, 17, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_2_11_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.l ([8889639986809966] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_2_11_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r suffix893 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_4.l.r T3_2.r.r T4_11.r.r T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_2_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_4.l.v).add T3_2.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.r suffix580 = some suffix926 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_4.l T3_2.r T4_11.r T5_6.r suffix581 = some suffix926
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_2_11_6_b23_b0
            · exact ok_root_2_11_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_2_11_6_b23_b2
            · exact ok_root_2_11_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix586)
            · exact ok_root_2_11_6_b23_b4
            · exact ok_root_2_11_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_2_11_6_b23_b6
            · exact ok_root_2_11_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_2_11_6_b23_b8
            · exact ok_root_2_11_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_11_6_b23_b10
            · exact ok_root_2_11_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
            · exact ok_root_2_11_6_b23_b12
            · exact ok_root_2_11_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_2_11_6_b23_b14
            · exact ok_root_2_11_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_11_6_b23_b16
            · exact ok_root_2_11_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_11_6_b23_b18
            · exact ok_root_2_11_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix759)
            · exact ok_root_2_11_6_b23_b20
            · exact ok_root_2_11_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix825)
            · exact ok_root_2_11_6_b23_b22
            · exact ok_root_2_11_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_2_11_6_b23_b24
            · exact ok_root_2_11_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_2_11_6_b23_b26
            · exact ok_root_2_11_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix863)
            · exact ok_root_2_11_6_b23_b28
            · exact ok_root_2_11_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_2_11_6_b23_b30
            · exact ok_root_2_11_6_b23_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_04
