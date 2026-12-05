import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_06.Part013

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1 : run_root_10 T4_1 suffix15287 = some suffix15291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([0, 0, 17, 4400023409550321306] ++ tail) = some tail from by
      intro tail
      rfl) suffix15291
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix15291 = some suffix15293 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([21, 4607339145137242158] ++ tail) = some tail from by
      intro tail
      rfl) suffix15293
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix15293 = some suffix15294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([3744279605979103238] ++ tail) = some tail from by
      intro tail
      rfl) suffix15294
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix15294 = some suffix15295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([4439170602984648710] ++ tail) = some tail from by
      intro tail
      rfl) suffix15295
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix15295 = some suffix15311 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0, 0, 1283524153537991654, 1363551948405478674, 0, 0, 1585264967686275494, 0, 4116285866485084526, 2125697948670136910, 0, 5, 4161016089955799734, 5, 5, 3827326878453077482] ++ tail) = some tail from by
      intro tail
      rfl) suffix15311
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix15311 = some suffix15364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 8877160191407650, 8739570628996034, 153120977361033274, 21, 0, 1705379826765929442, 5, 521223996419612534, 8045979460234462, 0, 0, 0, 1220471117037545090, 2760192007218316842, 711133341644483218, 0, 1986085513170576586, 17, 2814423483885295130, 1202459581009561658, 8705951844592354, 0, 2409423028669798298, 2913826126127359090, 261205065650727546, 17, 2858370656595090138, 3557839726973286106, 998704011301121278, 1805552031300151602, 5, 3521347119371785722, 1283523868153437130, 2211265116078532538, 5, 5, 2038742534829645238, 2688645766800628410, 5, 0, 3539825662792787026, 17, 4052867911046403506, 3039926648902354738, 711565199917100246, 0, 17, 2625015328832231698, 3328077608054167330, 945752685943905058, 1968069204147136874] ++ tail) = some tail from by
      intro tail
      rfl) suffix15364
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix15364 = some suffix15366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix15366
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix15366 = some suffix15366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15366
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix15366 = some suffix15366 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15366
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix15366 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 7992286578368414, 1273903094280507390, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_6.v).add T3_10.v).add T4_11.v).add v.v) T1_7 T2_6 T3_10 T4_11 v

theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix15370 = some suffix15370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix15370
  | decide +kernel

theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix15370 = some suffix15376 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_7 ([0, 0, 7620310913226806, 377638950867393354, 1507238641322359050, 754776331162700498] ++ tail) = some tail from by
      intro tail
      rfl) suffix15376
  | decide +kernel

theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.l suffix15377 = some suffix15440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.l ([0, 21, 21, 0, 407, 407, 407, 407, 407, 407, 407, 407, 21, 407, 407, 407, 407, 7734224050850634, 8242993775181674, 0, 407, 407, 407, 407, 21, 21, 21, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 21, 21, 7073384900529958, 21, 8204266075209618] ++ tail) = some tail from by
      intro tail
      rfl) suffix15440
  | decide +kernel

theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.r suffix15440 = some suffix15637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.l T4_11.l T5_8.r ([0, 7136639196388034, 7031008506567686, 0, 407, 407, 407, 407, 407, 407, 407, 407, 21, 21, 407, 407, 407, 407, 21, 21, 21, 6855744040548498, 407, 407, 407, 407, 407, 407, 407, 407, 0, 6759038565275842, 6442491154200554, 6354573173667850, 407, 6811677483104746, 407, 407, 407, 407, 6178479623583962, 6820585396328634, 6776630659086562, 407, 7304112197753586, 407, 6882046164384210, 407, 6776433031805450, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 0, 407, 196964769250217630, 1994475678788579326, 407, 407, 407, 407, 701600860771708406, 407, 2030574904538640382, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 0, 407, 407, 407, 407, 407, 159, 407, 159, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 6485729034222114, 6107411118283618, 6501543749275622, 1271563995838861310, 7180791409810002, 7084008327453578, 494830543803011070, 1318654654793494526, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 911, 407, 407, 407, 407, 1, 407, 407, 0, 407, 1, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 911, 911, 1, 407, 407, 407, 97655978448998398, 1182609617040052222] ++ tail) = some tail from by
      intro tail
      rfl) suffix15637
  | decide +kernel

theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.l suffix15637 = some suffix15782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.l ([0, 21, 0, 21, 407, 21, 21, 407, 407, 21, 407, 21, 21, 407, 21, 407, 21, 21, 21, 21, 407, 21, 407, 21, 407, 21, 21, 6205006364693938, 5668573740832210, 7567216846145762, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 21, 407, 407, 407, 407, 407, 519184219493319614, 0, 409897934541000854, 407, 1729390271158817126, 407, 407, 407, 9, 407, 9, 407, 9, 5260011097420470, 407, 1369102550094115206, 776997070317385646, 407, 3252230218137035670, 5330156423533550, 407, 1252008830883140230, 677741604467730678, 407, 9, 21, 5575914216945474, 21, 6405415291522378, 86657910157297258, 749051324440910318, 21, 6692674150239678, 5954683655691158, 8095114774162166, 0, 21, 407, 7251222579395402, 407, 407, 407, 12348228175403746, 407, 407, 21, 407, 21, 407, 7496753385716770, 407, 7646975259318930, 7207336053890558, 407, 309445048154463558, 21, 432140917632126926, 7479186436554506, 6662335332345538, 0, 6833902643845606, 6315083491941194, 707073860128936350, 336062408994855194, 407, 961178960325212258, 6164931423091866, 562958500204090078, 245743687777471102, 407, 839444975678151094, 29272890004216998, 380114144398940834, 615180010558331738, 5, 6560810952674766, 2299080406495927446, 492958320164871010, 21, 21, 7038943619931974, 248831030530206450] ++ tail) = some tail from by
      intro tail
      rfl) suffix15782
  | decide +kernel

theorem ok_root_10_11_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l suffix15783 = some suffix15816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l ([0, 407, 407, 5897391680705986, 5712742513882546, 407, 407, 407, 407, 21, 6099521204942626, 21, 5620340662949378, 407, 407, 407, 407, 6627131789842346, 6565593490061250, 6301831252186810, 6178737514690234, 407, 407, 407, 407, 21, 6495199043164146, 21, 6099529803282178, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix15816
  | decide +kernel

theorem ok_root_10_11_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r suffix15816 = some suffix15842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r ([0, 6046839094212330, 5897357094418162, 5506111721223586, 407, 407, 407, 407, 407, 407, 407, 17, 6486463004235738, 6389740332365818, 6029255514904258, 17, 407, 407, 407, 5549954579551946, 6398467789748234, 5923668122760970, 407, 6213681133615314, 407, 5382743055365946] ++ tail) = some tail from by
      intro tail
      rfl) suffix15842
  | decide +kernel

theorem ok_root_10_11_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l suffix15842 = some suffix15843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l ([4767146315396666] ++ tail) = some tail from by
      intro tail
      rfl) suffix15843
  | decide +kernel

theorem ok_root_10_11_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r suffix15843 = some suffix15844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r ([842181083426748266] ++ tail) = some tail from by
      intro tail
      rfl) suffix15844
  | decide +kernel

theorem ok_root_10_11_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l suffix15844 = some suffix15877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix15877
  | decide +kernel

theorem ok_root_10_11_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r suffix15877 = some suffix15910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix15910
  | decide +kernel

theorem ok_root_10_11_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l suffix15910 = some suffix15943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 1918541124686693118, 407, 407, 407, 407, 407, 407, 407, 1738397393036903022, 407, 407, 407, 407, 407, 407, 407, 1666339661534847830, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix15943
  | decide +kernel

theorem ok_root_10_11_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r suffix15943 = some suffix15974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 17, 407, 407, 407, 407, 407, 407, 407, 17, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix15974
  | decide +kernel

theorem ok_root_10_11_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l suffix15974 = some suffix15975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l ([5808679508220226] ++ tail) = some tail from by
      intro tail
      rfl) suffix15975
  | decide +kernel

theorem ok_root_10_11_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r suffix15975 = some suffix15976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r ([5038995775371898] ++ tail) = some tail from by
      intro tail
      rfl) suffix15976
  | decide +kernel

theorem ok_root_10_11_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l suffix15976 = some suffix15977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l ([4626022451828730] ++ tail) = some tail from by
      intro tail
      rfl) suffix15977
  | decide +kernel

theorem ok_root_10_11_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r suffix15977 = some suffix15978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r ([959274274419480770] ++ tail) = some tail from by
      intro tail
      rfl) suffix15978
  | decide +kernel

theorem ok_root_10_11_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l suffix15978 = some suffix15979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l ([235160617451700222] ++ tail) = some tail from by
      intro tail
      rfl) suffix15979
  | decide +kernel

theorem ok_root_10_11_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r suffix15979 = some suffix15980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r ([1774423741764546062] ++ tail) = some tail from by
      intro tail
      rfl) suffix15980
  | decide +kernel

theorem ok_root_10_11_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l suffix15980 = some suffix15981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l ([964414668428458914] ++ tail) = some tail from by
      intro tail
      rfl) suffix15981
  | decide +kernel

theorem ok_root_10_11_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r suffix15981 = some suffix15982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r ([2504007607272933850] ++ tail) = some tail from by
      intro tail
      rfl) suffix15982
  | decide +kernel

theorem ok_root_10_11_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l suffix15982 = some suffix16008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.l ([0, 21, 911, 6644723992688506, 6574389591496602, 407, 407, 911, 407, 21, 21, 6512782647678930, 21, 407, 6574286621227002, 6468750676473906, 7163469618264314, 21, 6899690154358850, 911, 911, 911, 911, 7286477355678194, 21, 6925975328938266] ++ tail) = some tail from by
      intro tail
      rfl) suffix16008
  | decide +kernel

theorem ok_root_10_11_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r suffix16008 = some suffix16032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.l T5_8.r.r ([0, 6855743981861018, 6820585329260754, 6477666919626682, 6380944247764954, 407, 911, 911, 911, 6398467798161394, 6881986181626258, 6829209556400634, 6336826461050994, 6169717873555642, 7172274217335090, 6864531501758586, 6820568157812914, 911, 911, 911, 911, 1, 6873190113778042, 6811608797215202] ++ tail) = some tail from by
      intro tail
      rfl) suffix16032
  | decide +kernel

theorem ok_root_10_11_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l suffix16032 = some suffix16053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.l ([0, 6266672708638330, 6117190700471930, 6064431498319410, 911, 5128112270259142, 148891465399743422, 6029195494364874, 6011577689446042, 5765338708391594, 5066419418674290, 31569176816374834, 6618344362293058, 6530417783445346, 6556788958058338, 911, 5827083284034954, 5506120503924098, 6512748422076346, 6380824215042034, 5418056586704410] ++ tail) = some tail from by
      intro tail
      rfl) suffix16053
  | decide +kernel

theorem ok_root_10_11_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r suffix16053 = some suffix16074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.l T4_11.r.r T5_8.r.r ([0, 5932532926936706, 17, 911, 911, 409836249448977406, 17, 5470738420766402, 5092583856166634, 544943997802091730, 17, 6416111515481986, 6284213069862826, 911, 911, 911, 22623549772412314, 6204928132839482, 5985060183873690, 4943170844169762, 175648922540938850] ++ tail) = some tail from by
      intro tail
      rfl) suffix16074
  | decide +kernel

theorem ok_root_10_11_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l suffix16074 = some suffix16107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 911, 407, 407, 407, 407, 407, 7655668197591898, 407, 249745835637415934, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16107
  | decide +kernel

theorem ok_root_10_11_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r suffix16107 = some suffix16140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.l T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 911, 407, 911, 407, 407, 407, 407, 407, 911, 407, 911, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16140
  | decide +kernel

theorem ok_root_10_11_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l suffix16140 = some suffix16173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.l ([0, 407, 407, 1315059311523562190, 911, 407, 407, 407, 407, 407, 407, 1224987138562352102, 1675346744733025458, 407, 407, 407, 407, 911, 911, 523670930782690298, 911, 407, 407, 911, 911, 6019902679150546, 911, 14438400056630894, 338042203886825470, 407, 407, 663593741524671686, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16173
  | decide +kernel

theorem ok_root_10_11_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r suffix16173 = some suffix16206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.l.r T4_11.r.r T5_8.r.r ([0, 407, 407, 911, 911, 407, 407, 407, 407, 407, 407, 1981591270202107226, 2197763863253378522, 407, 407, 407, 407, 911, 911, 911, 911, 407, 407, 407, 911, 911, 911, 999815875270586366, 1585274622173327198, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16206
  | decide +kernel

theorem ok_root_10_11_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l suffix16206 = some suffix16207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.l ([6485900832803322] ++ tail) = some tail from by
      intro tail
      rfl) suffix16207
  | decide +kernel

theorem ok_root_10_11_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r suffix16207 = some suffix16208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.l T5_8.r.r ([6046044608666442] ++ tail) = some tail from by
      intro tail
      rfl) suffix16208
  | decide +kernel

theorem ok_root_10_11_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l suffix16208 = some suffix16209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.l ([5619765556058418] ++ tail) = some tail from by
      intro tail
      rfl) suffix16209
  | decide +kernel

theorem ok_root_10_11_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r suffix16209 = some suffix16210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.l T4_11.r.r T5_8.r.r ([4546694040820418] ++ tail) = some tail from by
      intro tail
      rfl) suffix16210
  | decide +kernel

theorem ok_root_10_11_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l suffix16210 = some suffix16226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 21, 776253077221433342, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16226
  | decide +kernel

theorem ok_root_10_11_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r suffix16226 = some suffix16241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.l T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 1104778239304953854, 1, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16241
  | decide +kernel

theorem ok_root_10_11_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l suffix16241 = some suffix16242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.l ([320646525611782142] ++ tail) = some tail from by
      intro tail
      rfl) suffix16242
  | decide +kernel

theorem ok_root_10_11_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r suffix16242 = some suffix16243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.r.v).add T3_10.l.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.r T3_10.l.r T4_11.r.r T5_8.r.r ([1256941900562759678] ++ tail) = some tail from by
      intro tail
      rfl) suffix16243
  | decide +kernel

theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.r suffix15782 = some suffix16243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_6.l T3_10.l T4_11.r T5_8.r suffix15783 = some suffix16243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15982)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15974)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15844)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15816)
            · exact ok_root_10_11_8_b3_b0
            · exact ok_root_10_11_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15843)
            · exact ok_root_10_11_8_b3_b2
            · exact ok_root_10_11_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15877)
            · exact ok_root_10_11_8_b3_b4
            · exact ok_root_10_11_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15943)
            · exact ok_root_10_11_8_b3_b6
            · exact ok_root_10_11_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15975)
            · exact ok_root_10_11_8_b3_b8
            · exact ok_root_10_11_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15977)
            · exact ok_root_10_11_8_b3_b10
            · exact ok_root_10_11_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15979)
            · exact ok_root_10_11_8_b3_b12
            · exact ok_root_10_11_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15981)
            · exact ok_root_10_11_8_b3_b14
            · exact ok_root_10_11_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16074)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16008)
            · exact ok_root_10_11_8_b3_b16
            · exact ok_root_10_11_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16053)
            · exact ok_root_10_11_8_b3_b18
            · exact ok_root_10_11_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16107)
            · exact ok_root_10_11_8_b3_b20
            · exact ok_root_10_11_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16173)
            · exact ok_root_10_11_8_b3_b22
            · exact ok_root_10_11_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16210)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16207)
            · exact ok_root_10_11_8_b3_b24
            · exact ok_root_10_11_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16209)
            · exact ok_root_10_11_8_b3_b26
            · exact ok_root_10_11_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16226)
            · exact ok_root_10_11_8_b3_b28
            · exact ok_root_10_11_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16242)
            · exact ok_root_10_11_8_b3_b30
            · exact ok_root_10_11_8_b3_b31

theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.l suffix16243 = some suffix16283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.l ([0, 2750788982920871646, 0, 407, 407, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 4087641191641054090, 8079511770931014, 3727168503582243738, 0, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16283
  | decide +kernel

theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.r suffix16283 = some suffix16434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_6.l T3_10.r T4_11.l T5_8.r ([0, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 1664792551961681886, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 0, 407, 159, 407, 159, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 3781457989086289006, 13, 4060452467992214466, 4024265341198433258, 2849142497426640374, 822276607465639934, 1506124473733173246, 3772063762267085754, 13, 2895098036278419454, 3228117946300620798, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 1, 407, 407, 407, 3953716275238469534, 407, 407, 407, 407, 407, 407, 4141930677170003278, 4096709962850852174, 3029532772974452590, 3317437693634232054, 3835448408198921454, 3844306073805397222] ++ tail) = some tail from by
      intro tail
      rfl) suffix16434
  | decide +kernel

theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_8.l suffix16434 = some suffix16546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_6.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_6.l T3_10.r T4_11.r T5_8.l ([0, 706328142285387618, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 1268333035398116834, 0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 9, 407, 407, 9, 407, 407, 407, 407, 4195525702629464426, 4429571879434459706, 4474212524278945946, 2479320071190248098, 736713618565958502, 9, 0, 407, 407, 9, 407, 4114179004880485082, 4501101699871545802, 396279228569491886, 0, 407, 407, 407, 407, 407, 563, 407, 407, 192689266684337026, 407, 407, 407, 407, 407, 407, 407, 407, 5, 0, 5, 407, 5, 407, 5, 682966264678955414, 407, 4608634753229485858, 407, 9, 5, 5, 5, 5, 5, 5, 4096569784353692458, 5, 8040839913852782, 781684408645495622, 4123520541187382286, 4177168359504222866] ++ tail) = some tail from by
      intro tail
      rfl) suffix16546
  | decide +kernel

theorem ok_root_10_11_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l suffix16547 = some suffix16580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16580
  | decide +kernel

theorem ok_root_10_11_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r suffix16580 = some suffix16613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16613
  | decide +kernel

theorem ok_root_10_11_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.l suffix16613 = some suffix16645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16645
  | decide +kernel

theorem ok_root_10_11_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.r suffix16645 = some suffix16678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.l T4_11.r.r T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16678
  | decide +kernel

theorem ok_root_10_11_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.l suffix16678 = some suffix16679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.l ([4501453388327869138] ++ tail) = some tail from by
      intro tail
      rfl) suffix16679
  | decide +kernel

theorem ok_root_10_11_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.r suffix16679 = some suffix16680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.l T5_8.r.r ([4402189478425778978] ++ tail) = some tail from by
      intro tail
      rfl) suffix16680
  | decide +kernel

theorem ok_root_10_11_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.l suffix16680 = some suffix16681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.l ([4609109183529335106] ++ tail) = some tail from by
      intro tail
      rfl) suffix16681
  | decide +kernel

theorem ok_root_10_11_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.r suffix16681 = some suffix16682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.l.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.l T3_10.r.r T4_11.r.r T5_8.r.r ([4608880364784818634] ++ tail) = some tail from by
      intro tail
      rfl) suffix16682
  | decide +kernel

theorem ok_root_10_11_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.l suffix16682 = some suffix16715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16715
  | decide +kernel

theorem ok_root_10_11_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.r suffix16715 = some suffix16716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.l T5_8.r.r ([1631240059025866750] ++ tail) = some tail from by
      intro tail
      rfl) suffix16716
  | decide +kernel

theorem ok_root_10_11_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.l suffix16716 = some suffix16739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16739
  | decide +kernel

theorem ok_root_10_11_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.r suffix16739 = some suffix16740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.l.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.l T4_11.r.r T5_8.r.r ([2081183212806810566] ++ tail) = some tail from by
      intro tail
      rfl) suffix16740
  | decide +kernel

theorem ok_root_10_11_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.l suffix16740 = some suffix16741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.l ([4105022271893601058] ++ tail) = some tail from by
      intro tail
      rfl) suffix16741
  | decide +kernel

theorem ok_root_10_11_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.r suffix16741 = some suffix16742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.l T5_8.r.r ([4068835145083034458] ++ tail) = some tail from by
      intro tail
      rfl) suffix16742
  | decide +kernel

theorem ok_root_10_11_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.l suffix16742 = some suffix16743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.l.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.l ([4581972824423586402] ++ tail) = some tail from by
      intro tail
      rfl) suffix16743
  | decide +kernel

theorem ok_root_10_11_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.r suffix16743 = some suffix16744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_6.l.r.v).add T3_10.r.r.v).add T4_11.r.r.v).add T5_8.r.r.v) T1_7.l.l T2_6.l.r T3_10.r.r T4_11.r.r T5_8.r.r ([4482700118415882938] ++ tail) = some tail from by
      intro tail
      rfl) suffix16744
  | decide +kernel

theorem ok_root_10_11_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l suffix16744 = some suffix16777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.l.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.l ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16777
  | decide +kernel

theorem ok_root_10_11_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r suffix16777 = some suffix16810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_6.l.l.v).add T3_10.r.l.v).add T4_11.r.l.v).add T5_8.r.r.v) T1_7.l.r T2_6.l.l T3_10.r.l T4_11.r.l T5_8.r.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix16810
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_06
