import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_8.v).add v.v) T1_9 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1696797136160070138, 2038802427514386738, 1088674848080246874, 7671145590700026, 782016658333633018, 2362269953817537074, 701013437901548130, 2398360323646589690, 2956675037211401366, 21, 3862532609623988802, 5, 2327531685823912794] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2489633967011706914, 2625040215986665106, 1697202606943761206, 8704870991262086, 0, 0, 2371769733757749354, 13, 2803869007560206930, 2732828954778934050, 3557752832775953998] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 4124127386483958234, 0, 0, 0, 3227491453064190586] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 3701611456082796838, 2966821028763616874, 0, 0, 3502174721603017298, 13, 0, 4024784310954589002, 3493273170062874946, 13, 4096868293506243306] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4608137721588950098, 3415672461161916922, 0, 3511347564821555066, 13, 0, 0, 0, 0, 3317393713346726122, 13, 2849177681849813706, 2444940032613559686, 4453154038511476202, 2669175463411585022, 0, 2587872146581711714, 1669595219275607718, 2758753845380197638, 2011447015906258942, 1687117045023412222, 13, 3953091771981896426, 0, 674044881385213950, 13, 13, 0, 4249806332133120546, 21, 665100366799925246, 2290669755471024062, 2956956209944128498, 3601006141256149706, 4033027349933988258, 3145878695497273046, 3451921160597744750] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 21, 21, 4608541661207743926, 0, 2533802562958552010, 1885778208718770174, 863547643402235774, 21, 21, 2327041600360808110, 3038196925155658746, 3735938207352332262] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 21, 0, 0, 4609067446237997042, 0, 0, 4608034181095696434, 3806516696626240362, 3796709225267207058, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add v.v) T1_9 T2_8 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_8 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix110 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_8_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.l suffix112 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.r suffix112 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_4.r ([0, 21, 3706470055354907026, 3724484196648073994] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_8_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.l suffix116 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_8_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.r suffix116 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_8_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.l suffix116 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.l ([0, 21, 3888490742719811590, 4607611942578335878, 4536656576264364038, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_0_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l ([4607295207168426838] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_8_0_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r suffix124 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r ([0, 4111793995805804226, 3760513319510645034, 4165837139853485594, 3859592451200198730, 1471, 1471, 1471, 1471, 3859592601088272322, 3607391073654065554, 3697462993237502162, 363, 1471, 4084772500869457458, 1471, 4138815319211669474, 3814556266387683842, 21, 3886613851781388570, 4418038298703754970, 3949664126535817682, 4463074312107230698, 4048743309672839330, 21, 3661434050558188090, 3733491618809723258, 4030729091070109714, 3715477211785550394, 4102786650765248306, 3814556360621480250] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_8_0_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_8_0_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r suffix155 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r ([3976685887019050802] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_8_0_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l suffix156 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l ([0, 363, 363, 4104241613208899590, 4572040019525353478, 363, 363, 3771502731394797574, 363, 363, 363, 21, 4607444920677679486, 363, 363, 3996181807605567494, 363, 4419414053406646278, 363, 21, 4607998122027860358, 363, 363, 4005592863406505990, 363, 363, 363, 21, 4607418189488374542, 363, 363, 4320229608825774086, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_8_0_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r suffix189 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r ([0, 363, 363, 1471, 1471, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 4607505781658920010, 1471, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_8_0_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l suffix222 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l ([4446000622389338118] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_8_0_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r suffix223 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r ([4544139105211737122] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_8_0_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l suffix224 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l ([3922642905384036114] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_8_0_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r suffix225 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r ([3553347796395575770] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_8_0_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l suffix226 = some suffix226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix226
  | decide +kernel

theorem ok_root_8_0_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r suffix226 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_8_0_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l suffix227 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l ([0, 363, 363, 17, 363, 363, 4346719961095860230, 363, 363, 363, 363, 363, 21, 363, 21, 363, 363, 21, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_8_0_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r suffix250 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r ([0, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 17, 17, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 363, 17, 363, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_8_0_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l suffix283 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l ([4336973882115949422] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_8_0_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r suffix284 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.l T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r ([3814556437336278898] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_0_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l suffix285 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.l ([4607189148205360738] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_8_0_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.l T5_4.r.r ([3958671119816481434] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_8_0_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l suffix287 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_8_0_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r suffix287 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.l T4_0.l.r T5_4.r.r ([3967678396221724946] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_8_0_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l suffix288 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.l ([0, 21, 4608024072877917134, 21, 4365889050518282246, 363, 21, 4608538257681023310, 1147, 363, 21, 363, 363, 21, 363, 21, 21, 4518562511742673954, 21, 1147, 1147, 363, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_8_0_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r suffix311 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.l T5_4.r.r ([0, 363, 363, 4607496685479548402, 4319020310973126946, 363, 363, 363, 363, 363, 363, 4373002208108377946, 3994700002684598738, 363, 363, 363, 363, 4229501836807182546, 3572196545338022594, 21, 3923160725761038834, 363, 363, 4365005237498009170, 3959532089639991626, 1147, 3562873081653369682, 21, 3886815681483643546, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_8_0_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.l ([4607936206144037454] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_8_0_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.l T3_8.r.r T4_0.l.r T5_4.r.r ([4526124183574968098] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_8_0_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.l T5_4.r.r ([3598383475478559522] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_8_0_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_8_0_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.l T4_0.l.r T5_4.r.r ([3634412272455891450] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_8_0_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l suffix349 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.l ([0, 1147, 363, 21, 363, 363, 21, 363, 1147, 1147, 363, 363, 1147, 1147, 363, 21, 1147, 1147, 363, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_8_0_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r suffix369 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.l T5_4.r.r ([0, 363, 363, 4021721780330625122, 363, 363, 363, 363, 363, 363, 363, 21, 3616398062782216818, 363, 363, 363, 363, 1147, 363, 21, 3805548895602334474, 363, 363, 363, 363, 1147, 1147, 21, 3652426696927591194, 363, 363, 363, 363] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_8_0_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.l ([4264915859394020842] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_8_0_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_9.l.r T2_8.l.r T3_8.r.r T4_0.l.r T5_4.r.r ([3823563276500826418] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_8_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.r suffix122 = some suffix404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_8.l T3_8.r T4_0.l T5_4.r suffix123 = some suffix404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix124)
            · exact ok_root_8_0_4_b5_b0
            · exact ok_root_8_0_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
            · exact ok_root_8_0_4_b5_b2
            · exact ok_root_8_0_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix189)
            · exact ok_root_8_0_4_b5_b4
            · exact ok_root_8_0_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix223)
            · exact ok_root_8_0_4_b5_b6
            · exact ok_root_8_0_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix225)
            · exact ok_root_8_0_4_b5_b8
            · exact ok_root_8_0_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix226)
            · exact ok_root_8_0_4_b5_b10
            · exact ok_root_8_0_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_8_0_4_b5_b12
            · exact ok_root_8_0_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix284)
            · exact ok_root_8_0_4_b5_b14
            · exact ok_root_8_0_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_8_0_4_b5_b16
            · exact ok_root_8_0_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_8_0_4_b5_b18
            · exact ok_root_8_0_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
            · exact ok_root_8_0_4_b5_b20
            · exact ok_root_8_0_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
            · exact ok_root_8_0_4_b5_b22
            · exact ok_root_8_0_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_4_b5_b24
            · exact ok_root_8_0_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_8_0_4_b5_b26
            · exact ok_root_8_0_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
            · exact ok_root_8_0_4_b5_b28
            · exact ok_root_8_0_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_8_0_4_b5_b30
            · exact ok_root_8_0_4_b5_b31

theorem ok_root_8_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.l suffix404 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_8_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.r suffix404 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.l T3_8.r T4_0.r T5_4.r ([0, 4517117533276267270, 4499102774563333474] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.l suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.r suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.l suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.r suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.l suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.l ([3499304016073435562] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_8_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.r suffix408 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.l T5_4.r ([0, 3634412781889251402, 3314657251663989402, 17, 3422743235687979874, 3652426730365807042, 3395721637798001578, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.l suffix417 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.r suffix417 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.l T2_8.r T3_8.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.l suffix417 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_8_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.r suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.l T5_4.r ([3607390434596273302] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_8_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.l suffix418 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_8_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.r suffix418 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_8_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.l suffix418 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.l ([4607328532746201130] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_8_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.r suffix419 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.l T5_4.r ([0, 3625896993659820938, 4589947453771994970, 3707313003926919954, 4283175768202156466, 3643428027758550118, 4219879357055244842, 3634649183467609182, 3841577409195612906, 3387417147759139982] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.l suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.r suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.l T3_8.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.l suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.r suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.l suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.r suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.l suffix429 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.r suffix429 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.l T5_4.r ([0, 21, 3472282539983682758, 17, 3404983349066865990] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_8_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.l suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_8_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.r suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_8.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_9.r T2_8.r T3_8.r T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_8_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_8.v).add T3_8.v).add T4_0.v).add T5_4.v) T1_9 T2_8 T3_8 T4_0 T5_4 suffix111 = some suffix434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_8 T3_8 T4_0 T5_4 suffix112 = some suffix434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix112)
            · exact ok_root_8_0_4_b0
            · exact ok_root_8_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix116)
            · exact ok_root_8_0_4_b2
            · exact ok_root_8_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix122)
            · exact ok_root_8_0_4_b4
            · exact ok_root_8_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_8_0_4_b6
            · exact ok_root_8_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_0_4_b8
            · exact ok_root_8_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_8_0_4_b10
            · exact ok_root_8_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_8_0_4_b12
            · exact ok_root_8_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_0_4_b14
            · exact ok_root_8_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_8_0_4_b16
            · exact ok_root_8_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_8_0_4_b18
            · exact ok_root_8_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
            · exact ok_root_8_0_4_b20
            · exact ok_root_8_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b22
            · exact ok_root_8_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b24
            · exact ok_root_8_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b26
            · exact ok_root_8_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_8_0_4_b28
            · exact ok_root_8_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_8_0_4_b30
            · exact ok_root_8_0_4_b31

theorem ok_root_8_0_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.l suffix435 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.l ([0, 3422743373570866122, 3098800782527437958, 3341959737649404974, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_8_0_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.r suffix440 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.l.v).add T5_5.r.v) T1_9.l T2_8.l T3_8.l T4_0.l T5_5.r ([2955002064914095158] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

theorem ok_root_8_0_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.l suffix441 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_8.l.v).add T3_8.l.v).add T4_0.r.v).add T5_5.l.v) T1_9.l T2_8.l T3_8.l T4_0.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_08
