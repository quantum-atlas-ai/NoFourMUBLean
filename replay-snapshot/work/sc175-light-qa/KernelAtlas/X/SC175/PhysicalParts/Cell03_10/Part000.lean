import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_10.v).add v.v) T1_3 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1181941116859239274, 1150714978039848150, 2866586590149352106, 0, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1875338194396912750, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([5329821271362998, 5800850191617238, 6380971600346118] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix12 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([881310356725570482, 1142475463784929850, 1624351681758107954, 5, 0, 0, 2973802949395880858, 0, 6494890919431082, 7075604924279370, 6749767457090354, 7234192438778474, 7770805769697706] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix25 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([422449648276347530, 1161172237152164042, 0, 2111139997791820130, 2291209482224539818, 5, 1841415906010339706, 2534530572546480426, 3128807029800442354, 1499694878015252570, 3021620688172817034, 0, 3466249996595886602, 3452582375131716042, 3493671816253335562, 3754996219118622730, 0, 2820761130507935750, 0, 0, 3398602083551679850, 3647281273745125382, 0, 0, 1844344997978908142, 5, 3637230174535162010, 5, 0, 1087, 1087, 3510717299608786754, 0, 3072201431671904946, 0, 3452180052182045850, 3055899053453324654, 3273990277913206790, 0, 3909121927134327566, 5, 3337103940441604102, 4025812627610407262, 0, 2705975830867017734, 3372526944964784134, 1, 1, 0, 5, 0, 3528565126200301194, 3327076927281304970, 3246488071998640134, 3676357862449555022, 0, 0, 7295481278786066, 7876778543745290] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix84 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2183356980093609682, 3003284310121740090, 2283174327987738386, 2760600593868264994, 2975910221936859114, 17, 2696713167425247322, 3074781486621137322, 2733320536040938026, 3485783047139140450, 4611041723014157526, 3351029964649996342, 3036845720014782470, 3001361872732839942, 0, 0, 3082004745894821894, 3235373045839380486, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix103 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2769078845824508862, 3063546294911287302, 1, 3063502357743632390, 3081925160482324486, 3190468510155505670, 3526624691985162246, 0, 2569093554520838150, 1, 0, 1658531388514628762, 5, 2308642402379165702, 2305850029382990266, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix119 = some suffix170 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2750579725896239034, 0, 0, 3128262897749436498, 3529549354436101794, 4610291009179582862, 0, 945753010506282410, 0, 0, 0, 0, 0, 0, 3761506188146319366, 3940937844434477062, 3662461880043757574, 4058101562896744454, 3779752901353545734, 1, 3680494351548850182, 3527859786553483270, 1, 3752644132681031686, 3600084171292819462, 2947386603275186182, 2768501818156470278, 0, 0, 17, 3688648158125166598, 17, 3850909282328743942, 17, 3904812573549879302, 3563356660337303558, 4039920424873385990, 3707568270403903494, 3760512460763164942, 0, 3334520772691857414, 5, 467090138614880898, 2074788017054151582, 2390635284371583750, 0, 0, 5, 5, 2287835921832451198, 2386915173873359594] ++ tail) = some tail from by
      intro tail
      rfl) suffix170
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add v.v) T1_3 T2_10 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix170 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([0, 0, 1393318696846608458, 1973016437579352818, 555626608987422070, 707073883360799862, 1623612536859749590, 789194258235158310, 0, 1103390693878771070, 6617739910728942] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_8.v).add T4_1.v).add v.v) T1_3 T2_10 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([2102913041505802562] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix182 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([0, 2642199060859619722, 2948852432939485394, 0, 9, 1814121446271060842, 1444993119126481998, 9, 719817440572275538, 2616121535562189354, 2669708704347866954, 1183617747548199226, 1904659073403803658] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.l suffix196 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.l ([0, 9, 9, 0, 9, 9, 1039, 1039, 9, 1039, 1039, 1039, 9, 0, 9, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 6873679366977594, 9, 91, 0, 9, 9, 1103, 91, 1103, 1103, 91, 91, 9, 1103, 1103, 1103, 9, 0, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 9, 1039, 1039, 1039, 1103, 91, 1039, 91, 9, 1039, 1039, 91, 91, 91, 91, 9, 9, 9, 0, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 9, 367566243252123842, 9, 2159783467975586922, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.r suffix293 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.l T5_2.r ([0, 1766901988138542698, 3190408906042188750, 0, 420246535527830890, 77999352177153538, 91, 91, 91, 91, 91, 91, 6117602648397242, 91, 96066527278331298, 1936653391177204802, 0, 91, 1765490217717067902, 91, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 1039, 1039, 91, 1039, 91, 91, 6979558389094514, 1039, 1039, 91, 91, 91, 91, 0, 1039, 2278829562784481534, 91, 3278628714428047478, 91, 91, 3188556301267484942, 1039, 1040876870225564214, 91, 2632709352093018666, 1173015934309796682, 1703231469564266554, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 0, 91, 91, 91, 91, 91, 91, 91, 0, 1039, 1039, 1039, 1039, 1039, 6873705161971706, 1039, 1039, 1039, 1039, 1892453023665516598, 1218755325967706362, 1541906725264328026] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.l suffix401 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.l ([0, 9, 4006922801743733798, 3665628169074239826, 4611357814555457210, 0, 9, 1039, 9, 1039, 9, 1039, 9, 1039, 9, 9, 9, 9, 9, 9, 1039, 9, 1039, 9, 1039, 9, 1039, 9, 9, 9, 1039, 0, 1039, 1039, 1039, 1039, 91, 91, 1039, 1039, 1039, 91, 1039, 1039, 91, 91, 1039, 91, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 91, 1039, 1039, 3719969843363342858, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 9, 9, 0, 9, 91, 1039, 1039, 91, 91, 91, 91, 91, 91, 91, 9, 91, 1039, 1039, 1039, 91, 91, 1039, 91, 91, 9, 91, 9, 3647525929892985770, 9, 2777822179468043810, 3953938388668302418, 2228514442338298106, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 3039671921594640434, 4035223466576572662, 9, 2174216512299182618, 9, 2931260581901593010] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.r suffix553 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_3.l T2_10.l T3_8.l T4_1.r T5_2.r ([0, 4609824451852345982, 4455365322120282118, 4610175282690397094, 0, 1039, 1039, 1039, 1039, 91, 91, 91, 1039, 91, 91, 1039, 1039, 91, 91, 91, 91, 1039, 1039, 1039, 1039, 91, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 91, 91, 91, 91, 4360962180297875738, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 4609040785643262302, 3772682565388540346, 0, 91, 91, 1039, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 1039, 1039, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 0, 1039, 91, 91, 91, 1039, 91, 91, 91, 1039, 91, 1039, 91, 91, 4611003046074414278, 4573592658630415874, 3407715645715226630, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 3190439693415952706, 0, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 3690579475174301702, 0, 1039, 91, 91, 1039, 1039, 91, 91, 1039, 91, 1039, 1039, 1039, 1039, 0, 1039, 1039, 91, 1039, 3827653302054524594, 4610062105914691806] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_8_1_2_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l ([998421034076842874] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_8_1_2_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix730 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 1103, 1103, 91, 91, 91, 1103, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_8_1_2_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix757 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_8_1_2_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix789 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_8_1_2_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix822 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l ([340886726747765902] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_8_1_2_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix823 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r ([0, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 91, 91, 91, 1103, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_8_1_2_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix848 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 635, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_8_1_2_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix874 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 91, 91, 1103, 1103, 635, 91, 91, 91, 91, 91, 1103, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_8_1_2_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_8_1_2_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r ([1043193473977093190] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_8_1_2_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l ([1804877096101825558] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_8_1_2_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix910 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_8_1_2_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l ([989563230964247702] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_8_1_2_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r ([484720822098578750] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_1_2_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix944 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l ([1498746541801024710] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_8_1_2_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix945 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_8_1_2_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix978 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l ([340948664471255698] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_8_1_2_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix979 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r ([7049497812678962] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_8_1_2_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix980 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l ([1034788334648412706] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_8_1_2_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix981 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1039, 1039, 1103, 1103, 1103, 1039, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 6838340673853402, 1103, 1039, 1103, 1103, 1103, 1103, 9, 9, 1039, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_8_1_2_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1012 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l ([7479943704656570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_8_1_2_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1013 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r ([6811746181683578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_8_1_2_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1014 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l ([242233956478876434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_8_1_2_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1015 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_8_1_2_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1048 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_8_1_2_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r ([376766578595748674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_8_1_2_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_8_1_2_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r ([1034555564600535810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_1_2_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1051 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_1_2_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r ([7365873517034354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_8_1_2_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l ([899715461479631834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_8_1_2_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r ([386081276033960922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.l suffix728 = some suffix1054 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_10.l T3_8.r T4_1.l T5_2.l suffix729 = some suffix1054
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix907)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_8_1_2_b4_b0
            · exact ok_root_8_1_2_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
            · exact ok_root_8_1_2_b4_b2
            · exact ok_root_8_1_2_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
            · exact ok_root_8_1_2_b4_b4
            · exact ok_root_8_1_2_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_8_1_2_b4_b6
            · exact ok_root_8_1_2_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_8_1_2_b4_b8
            · exact ok_root_8_1_2_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_8_1_2_b4_b10
            · exact ok_root_8_1_2_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_1_2_b4_b12
            · exact ok_root_8_1_2_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_1_2_b4_b14
            · exact ok_root_8_1_2_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
            · exact ok_root_8_1_2_b4_b16
            · exact ok_root_8_1_2_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_8_1_2_b4_b18
            · exact ok_root_8_1_2_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
            · exact ok_root_8_1_2_b4_b20
            · exact ok_root_8_1_2_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_8_1_2_b4_b22
            · exact ok_root_8_1_2_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_8_1_2_b4_b24
            · exact ok_root_8_1_2_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
            · exact ok_root_8_1_2_b4_b26
            · exact ok_root_8_1_2_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_8_1_2_b4_b28
            · exact ok_root_8_1_2_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
            · exact ok_root_8_1_2_b4_b30
            · exact ok_root_8_1_2_b4_b31

theorem ok_root_8_1_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix1055 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l ([0, 91, 599559290905752558, 91, 91, 91, 17, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 392639998525682574, 6099864601065058, 91, 91, 91, 91, 6662582055622682, 6020802851460682, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_8_1_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r ([1630311636355827106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_8_1_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix1084 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_8_1_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix1117 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r ([0, 91, 2540038023486775694, 91, 3062455292758679814, 91, 17, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1360095736816455822, 91, 2458973359169175566, 91, 1882512838525808950, 91, 2386915696378208430, 91, 1576268467390361854, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_8_1_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix1149 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l ([0, 1103, 17, 91, 91, 1103, 1583, 91, 1583, 91, 91, 91, 91, 1583, 1583, 91, 91, 1103, 91, 284368889666319366, 1103, 1103, 6609796999796778, 5950425601193586, 91, 91, 6539419757918266, 5862447583336090, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_8_1_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix1179 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r ([1441160168680990450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_8_1_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix1180 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_8_1_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix1213 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r ([0, 91, 17, 91, 91, 91, 1583, 91, 1583, 91, 91, 91, 91, 91, 91, 91, 91, 91, 17, 91, 2323865241431916878, 1583, 17, 91, 1583, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_8_1_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l suffix1246 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_8_1_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.r.r ([1279655610356795642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_8_1_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l suffix1271 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel

theorem ok_root_8_1_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r suffix1304 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_8_1_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l suffix1335 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.l ([828992180930400046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_8_1_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r suffix1336 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.r.r ([878544972761557482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_8_1_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l suffix1337 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.l ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_8_1_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r suffix1370 = some suffix1403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.r.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1403
  | decide +kernel

theorem ok_root_8_1_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l suffix1403 = some suffix1404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.l ([6038497764497098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1404
  | decide +kernel

theorem ok_root_8_1_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r suffix1404 = some suffix1405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.r.r ([716723249793643634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1405
  | decide +kernel

theorem ok_root_8_1_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l suffix1405 = some suffix1436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.l ([0, 6205417650402706, 257672747167920894, 1039, 1039, 1103, 176546381266047822, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 6337195836904954, 1039, 1039, 1103, 5721744841004038, 1039, 1039, 6803199259817938, 1039, 1039, 6767989210167258, 6275649014216218, 1039, 1039] ++ tail) = some tail from by
      intro tail
      rfl) suffix1436
  | decide +kernel

theorem ok_root_8_1_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r suffix1436 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.r.r ([0, 1039, 671370594926522726, 1039, 1747466508314144774, 410751154066805534, 91, 1039, 91, 833464997156376966, 91, 91, 1039, 1039, 1039, 707513741163163846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_8_1_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.l ([5923805351876554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_8_1_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r suffix1453 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.r.r ([383201790863570330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_8_1_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l suffix1454 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.l.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.l ([0, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 5704101140452442, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 6258031108650562, 1103, 91, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_8_1_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r suffix1487 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.r.r.v) T1_3.l.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.r.r ([0, 599242632165388742, 1179951674462621950, 1031332972684103774, 1666340142378725494, 527097077247570470, 1161937207208440214, 986296881904292126, 1612296878097215774, 91, 761354626581279206, 91, 91, 91, 698225067002835518, 91, 91, 239341689729110646, 473273784011305214, 1040436894602366982, 185254513752314574, 374141815659417974, 923246598840692822, 5660223754548282, 113548763074556710, 608408161073566014, 5651376147018898, 311364099403190998, 23432790087209862, 518292188061045174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
