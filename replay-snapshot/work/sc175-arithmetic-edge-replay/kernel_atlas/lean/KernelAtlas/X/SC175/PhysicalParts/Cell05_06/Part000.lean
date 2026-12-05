import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_6.v).add v.v) T1_5 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 1750466514621823562, 1219406985775020250, 1687081852087990930, 1534084108945191686, 1623433847494407842, 0, 530769857281521410, 8660585256105170, 1210078523880323474, 620630340657453074, 899516650099830990, 988980703364379810, 0, 0, 0, 1749982713700489898, 1362066215978924298, 13, 13, 2840583900555401362, 1885593102819266566, 0, 2443581037531591858, 2344608266513289222, 2627922075557295274, 2704650207956873222, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add v.v) T1_5 T2_6 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_0.v).add v.v) T1_5 T2_6 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix31 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.l suffix33 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.r suffix34 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_2.r ([0, 1328056695435294674, 1116457984977794866, 1246551548285155738, 1044004026074527994, 1958763626835416818, 1733882729868367330, 4312139984006952914, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 5, 1143312908105545058, 1264324552620505074, 1052791829969237834, 1976796012668212306, 1751827266574217998, 0, 423, 423, 423, 423, 5, 423, 891, 423, 423, 423, 5, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 891, 891, 423, 423, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 5, 1364508319225475966, 423, 423, 2067149661050253918, 2013106491375497774, 423, 423, 1490344242608862970, 2175235094094747050, 1535222459123365074, 2247293207916220998] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.l suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.r suffix132 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.l T4_0.r T5_2.r ([0, 1408034596833598146, 1201018547639884394, 13, 0, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1776590894681906302, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1200693118035294722, 989191173077727594, 1362250933215091538, 1150722488300976906, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 4607657439707777414, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1552778705292171466, 4520030734143121042, 0, 423, 1435694091546392314, 1507157769360996610, 4608977385272616326, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.l suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.r suffix306 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.l T5_2.r ([0, 9, 2823033779774825898, 0, 423, 423, 0, 423, 423, 423, 423, 1323, 423, 423, 423, 423, 423, 423, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 9, 423, 423, 4105720759086626474, 9, 2958150994185814830, 0, 891, 423, 423, 891, 423, 891, 0, 423, 423, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 423, 423, 423, 423, 891, 423, 423, 891, 891, 423, 423, 891, 423, 423, 9, 4609851951466337290, 3120376684959180130, 3345574756730061390, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.l ([3743226404070735398] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.r suffix386 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_2.r ([0, 0, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 4185721698999342754, 423, 423, 4265892817240333250, 0, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 4203639357782890090, 423, 423, 423, 423, 423, 891, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 3601810981248388002, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 4609930764325999614, 0, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.r suffix570 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_2.r ([0, 5, 5, 1097586419217462658, 5, 1832567103027146918, 0, 5, 5, 891, 891, 5, 0, 891, 891, 5, 926726499770299954, 891, 891, 891, 423, 5, 5, 5, 5, 891, 891, 891, 891, 5, 5, 5, 5, 5, 891, 1805940582216839654, 423, 5, 5, 5, 5, 1733883203061543086, 5, 5, 1768245699784208582, 5, 2363886074297307142, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.l suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.l ([4040314765430486546] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.r suffix619 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_2.r ([0, 5, 1015879060699477946, 970130143307627034, 0, 5, 5, 3621511520422196822, 423, 5, 5, 0, 423, 423, 423, 423, 423, 423, 423, 423, 5, 5, 5, 574103921996331418, 2991025727781991694, 891, 3283306318558918098, 423, 423, 423, 423, 423, 423, 423, 423, 423, 5, 5, 5, 5, 5, 3000609041018778430, 3621546688042235058, 423, 4179345563046532970, 0, 423, 423, 423, 423, 423, 423, 423, 510226402918792178, 420277607204912042, 17, 17, 423, 423, 423, 423, 423, 423, 423, 423, 423, 5, 423, 627671811013737210, 423, 423, 423, 5, 1014682913100265618, 1856619385892894050, 0, 5, 5, 5, 2383031549290345414, 17, 2616778569153508462, 5, 5, 5, 5, 5, 2982040493422015358, 17, 1549244048034658282, 1498503160916866250, 1407850111312066370, 4149171020239991870, 0, 423, 423, 423, 423, 423, 423, 5, 5, 5, 5, 423, 423, 0, 423, 423, 423, 423, 423, 5, 423, 423, 423, 423, 2308694972594655238, 2118434854340129438] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.l ([3590823359337558974] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.r suffix739 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_2.r ([0, 3129024146343575982, 3120237068541558790, 4184554879659799670, 0, 891, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 4465314628914549326, 3406695170466373638, 2865010274052600310, 4320838801582891246, 3372253676736962566, 3173598331757182982] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.l ([3431749661087856386] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.r suffix777 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.l T2_6.r T3_1.r T4_0.r T5_2.r ([0, 0, 891, 423, 3035618032840864566, 0, 423, 423, 423, 423, 423, 423, 423, 423, 891, 891, 3719979933862868562, 423, 891, 891, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 3959304199618950086, 423, 423, 423, 891, 891, 4607369521453765986, 423, 4607263024065071190, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 17, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 891, 423, 423, 423, 891, 891, 891, 891, 423, 423, 891, 423, 0, 423, 423, 423, 423, 423, 423, 423, 3368700117387117510, 3679449226257506350, 3566857680233600558, 4409543002663154542, 17, 3952439273838358534, 0, 423, 423, 423, 423, 423, 423, 2967439505829380102, 4607909854160249750, 423, 3962225919377514502, 423, 423, 423, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 4609491260926734750, 0, 423, 423, 4220614425125581178, 3734151351432314886, 4446965893721907206, 4607718944219656742] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.l suffix906 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.r suffix906 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.l suffix906 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.l T4_0.r T5_2.r ([4610155542155207762] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.l suffix907 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_0_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.r suffix907 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_0_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.l suffix907 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_0_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.r suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.l T3_1.r T4_0.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_1_0_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.l suffix908 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_1_0_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.l T5_2.r ([2957257711415250950] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_1_0_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.l suffix909 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_1_0_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.r suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.l T4_0.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_1_0_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.l suffix910 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_1_0_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.r suffix910 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.l T5_2.r ([3484153088647667718] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_1_0_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.l suffix911 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_1_0_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.r suffix911 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_6.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_5.r T2_6.r T3_1.r T4_0.r T5_2.r ([0, 3700685797799501830] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_1_0_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_1.v).add T4_0.v).add T5_2.v) T1_5 T2_6 T3_1 T4_0 T5_2 suffix32 = some suffix913 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_6 T3_1 T4_0 T5_2 suffix33 = some suffix913
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
            · exact ok_root_1_0_2_b0
            · exact ok_root_1_0_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
            · exact ok_root_1_0_2_b2
            · exact ok_root_1_0_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_1_0_2_b4
            · exact ok_root_1_0_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
            · exact ok_root_1_0_2_b6
            · exact ok_root_1_0_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_1_0_2_b8
            · exact ok_root_1_0_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_1_0_2_b10
            · exact ok_root_1_0_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_1_0_2_b12
            · exact ok_root_1_0_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_0_2_b14
            · exact ok_root_1_0_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_2_b16
            · exact ok_root_1_0_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_1_0_2_b18
            · exact ok_root_1_0_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
            · exact ok_root_1_0_2_b20
            · exact ok_root_1_0_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
            · exact ok_root_1_0_2_b22
            · exact ok_root_1_0_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_1_0_2_b24
            · exact ok_root_1_0_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
            · exact ok_root_1_0_2_b26
            · exact ok_root_1_0_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_1_0_2_b28
            · exact ok_root_1_0_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
            · exact ok_root_1_0_2_b30
            · exact ok_root_1_0_2_b31

theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.l suffix914 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.l ([0, 864309285734053522, 603153404415440362, 791899315835500634, 539785826691708850, 1508702912127915250, 1292530310822056966, 0, 423, 739, 423, 423, 423, 739, 423, 423, 423, 739, 423, 423, 423, 423, 423, 423, 423, 847, 423, 423, 423, 847, 423, 423, 423, 847, 423, 423, 423, 1823955049470481230, 423, 423, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 423, 739, 847, 847, 847, 847, 847, 847, 739, 739, 847, 847, 847, 847, 847, 847, 423, 739, 900180212791112890, 639024340062434314, 809703132249454234, 539584049279137250, 1490689011943928302, 1238487613652660462, 0, 423, 1459, 423, 423, 423, 739, 423, 423, 1459, 1459, 423, 423, 891, 891, 423, 423, 423, 1459, 423, 423, 423, 1459, 423, 423, 1292441963533955934, 1459, 423, 423, 1941048914609721854, 1459, 423, 423, 0, 739, 739, 739, 739, 739, 739, 423, 739, 1459, 1459, 847, 739, 1459, 739, 739, 739, 847, 847, 847, 847, 847, 847, 423, 739, 1459, 1459, 847, 847, 1459, 1459, 847, 847, 1274250737202755138, 1053653640792765818, 2175235974638228318, 2013106517262537334, 2022112904684819642, 1859983503143637966, 1328136161561932818, 1107539073733489470, 2238286816232362118, 2085041404302979078, 2076156628611895646, 1887005650810687582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.r suffix1071 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.l T4_0.l T5_3.r ([0, 360038335630013714, 287698734408529642, 1134904556165436158, 0, 739, 847, 739, 847, 739, 847, 739, 739, 739, 847, 739, 739, 739, 739, 739, 739, 847, 847, 847, 847, 847, 739, 847, 847, 847, 847, 847, 847, 739, 847, 0, 847, 17, 847, 1161926050892542590, 847, 847, 847, 287488178082805002, 1071819466821201926, 0, 847, 847, 739, 847, 739, 847, 739, 739, 1459, 847, 847, 1459, 1459, 739, 739, 847, 847, 847, 847, 847, 739, 847, 847, 847, 847, 847, 847, 342245602255155206, 837586540870759562, 1742890145108177606, 1733883238229721502, 1778734782754410502, 1796503140102569990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_1_0_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l ([953461305757153802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_1_0_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r ([647374860946602386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_1_0_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix1153 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l ([1191633116821150490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_1_0_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix1154 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r ([962055089075780314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_1_0_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix1155 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_1_0_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix1188 = some suffix1221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r ([0, 423, 739, 423, 739, 423, 739, 423, 739, 423, 739, 423, 739, 423, 739, 423, 423, 423, 847, 423, 847, 423, 739, 423, 739, 423, 739, 423, 847, 423, 739, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1221
  | decide +kernel

theorem ok_root_1_0_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix1221 = some suffix1251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1251
  | decide +kernel

theorem ok_root_1_0_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix1251 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 739, 423, 847, 423, 739, 423, 847, 423, 739, 423, 847, 423, 423, 423, 423, 423, 847, 423, 847, 423, 423, 423, 847, 423, 423, 423, 847, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_1_0_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix1284 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l ([737139247936436418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_1_0_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix1285 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r ([467055349304653834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_1_0_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix1286 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l ([871640049026652858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_1_0_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix1287 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r ([538523210367253074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_1_0_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix1288 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_1_0_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix1321 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r ([0, 423, 739, 423, 739, 423, 739, 423, 423, 423, 739, 423, 739, 423, 739, 423, 423, 423, 847, 423, 423, 423, 423, 423, 423, 423, 847, 423, 847, 423, 739, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_1_0_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix1354 = some suffix1387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1387
  | decide +kernel

theorem ok_root_1_0_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix1387 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 423, 423, 847, 423, 423, 423, 423, 423, 847, 423, 847, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

theorem ok_root_1_0_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l suffix1420 = some suffix1421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.l ([1336764252970309690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1421
  | decide +kernel

theorem ok_root_1_0_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r suffix1421 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.l T5_3.l.r ([1098240598646560658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_1_0_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l suffix1422 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_1_0_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r suffix1423 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.l T4_0.r.r T5_3.l.r ([1327330443681831218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_1_0_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l suffix1424 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1481680400227964122, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_1_0_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r suffix1452 = some suffix1485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.l T5_3.l.r ([0, 847, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 423, 847, 847, 847, 847, 847, 847, 423, 847, 847, 847, 423, 847, 423, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix1485
  | decide +kernel

theorem ok_root_1_0_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l suffix1485 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_1_0_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r suffix1501 = some suffix1530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.l T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 847, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 423, 423, 423, 847, 847, 423, 847, 423, 847, 423, 847, 847, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1530
  | decide +kernel

theorem ok_root_1_0_3_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l suffix1530 = some suffix1531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.l ([1228651774391350850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1531
  | decide +kernel

theorem ok_root_1_0_3_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r suffix1531 = some suffix1532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.l T5_3.l.r ([1008089879491376498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1532
  | decide +kernel

theorem ok_root_1_0_3_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l suffix1532 = some suffix1533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.l ([1291143317030738042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1533
  | decide +kernel

theorem ok_root_1_0_3_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r suffix1533 = some suffix1534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.l T4_0.r.r T5_3.l.r ([1034614060282157010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1534
  | decide +kernel

theorem ok_root_1_0_3_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l suffix1534 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_1_0_3_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r suffix1567 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.l T5_3.l.r ([0, 423, 847, 423, 847, 423, 847, 423, 423, 423, 847, 423, 847, 423, 847, 423, 423, 847, 847, 423, 847, 423, 847, 423, 423, 1436644936630923910, 847, 423, 847, 423, 847, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_1_0_3_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l suffix1600 = some suffix1632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1632
  | decide +kernel

theorem ok_root_1_0_3_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r suffix1632 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.l.r T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 847, 423, 847, 423, 423, 423, 423, 423, 847, 423, 847, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
