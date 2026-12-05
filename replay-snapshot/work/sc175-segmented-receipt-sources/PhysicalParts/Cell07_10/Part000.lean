import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_10.v).add v.v) T1_7 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7066512638134770, 1657331004370443218, 2092097955722840754, 1362145380350434034, 5, 2011217880484419962, 1200657908681316762, 747594285688899410, 1598774344645093066, 17, 2147731006457649242, 1516572831566011050, 7207915141069910, 52305965495663630, 21, 6987687111363170] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2540037613111962498, 2810658565951278262, 0, 0, 2485993825582852738, 2440957975027849874, 2476987003530844602, 0, 2648121312735149078, 0, 2918338011244149402, 2747501069335525418, 0, 0, 2892938992062297178, 3038056188047102534, 0, 5, 2876040950867526698, 2713727205178167302, 0, 0, 302941409979330558, 0, 7076223062646422, 0, 1531231610272771582, 1954834252455202814, 0, 1965490632245792126, 6697042413439762, 6627064908897194] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([17, 2972752899444682214, 0, 0, 17, 0, 0, 2540036995542862226, 0, 3553346224666858502, 3600118535075491846, 0, 3243117532252467814, 3199360844105707526, 3098483882416935030, 0, 0, 1, 0, 2649624489914014942, 0, 0, 3242600327044071334, 0, 3036969592595176934, 1596758041611476054] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 2821323483762647046, 1, 2848239648636133382, 3028533064266432518, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3054701986720006150, 3360731076994359302, 3324280444968886278, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3224585319858931386, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3422744277432985850, 3288594464431412818, 2729189241699625066, 2910072236398352402, 0, 2658072829773224306, 2379256627503212830, 0, 0, 2383764474853366058, 0, 2783511421989447346, 3305964691416999090, 2621101541056775706, 3009646642737849586, 2189143323235681706, 0, 4013100948982055326, 4283994895172247558, 3152526743737566242, 3994700492480340214, 3761994904336069118, 2972902269807624942, 4608839888102519270, 1599395380931832802, 0, 0, 2540037297100465690, 2062656269736854762, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add v.v) T1_7 T2_10 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([2874716517111597722, 3054772395247716674] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([2938795509317691426] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix124 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([2287836994140928442, 2676812454935140514, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix127 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([2172110247164909986, 2443239961709779458, 2741267214149163762] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix130 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0, 2866294880108636210, 3433810006051227418, 2993002599526967570, 2704490749090670650, 3416332169559197474, 0, 4609566554983085138, 3682713049121204618, 4007558540095920482, 1524241102588009226, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add v.v) T1_7 T2_10 T3_7 T4_8 v

theorem ok_root_7_8_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.l suffix143 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.l ([2005003936223186466] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_7_8_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.r suffix144 = some suffix229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_0.r ([0, 3653180993065510250, 3869397996162368618, 3206876540313175362, 3432091912212038738, 3716789114953983826, 4194161879512884850, 3216278743415129850, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 523, 871, 523, 871, 523, 871, 523, 871, 871, 871, 871, 871, 871, 871, 871, 871, 523, 871, 523, 871, 871, 871, 523, 9, 3878704318414136394, 3126119661815678234, 3378365444751606810, 3717070589980723018, 4212528199069025898, 1726313099047697570, 0, 523, 523, 523, 523, 871, 523, 871, 523, 523, 523, 523, 523, 735, 523, 523, 523, 871, 523, 1187, 523, 871, 523, 871, 523, 9, 523, 523, 523, 871, 523, 4410326320816305802, 523, 3851014243350250954, 4184763331444729850, 3878378940281570746, 4203186834178578450] ++ tail) = some tail from by
      intro tail
      rfl) suffix229
  | decide +kernel

theorem ok_root_7_8_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.l suffix229 = some suffix230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.l ([1738579693150591114] ++ tail) = some tail from by
      intro tail
      rfl) suffix230
  | decide +kernel

theorem ok_root_7_8_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.r suffix230 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.l T4_8.r T5_0.r ([0, 2711173233334011226, 2909331788753650802, 17, 2486142201540519610, 0, 871, 871, 1187, 135, 871, 871, 1187, 135, 871, 523, 1187, 135, 871, 523, 1187, 135, 3490586059658527906, 3571686088862827594, 135, 3715994125265126898, 871, 3134660917248476498, 135, 1187, 523, 1187, 135, 871, 871, 1187, 135, 1855489449986791090, 0, 135, 135, 1187, 135, 135, 1187, 135, 135, 135, 135, 1187, 135, 135, 2567242823450100994, 2801465386013762570, 2053648194477155642, 2224785152124208226, 941820786809667354, 0, 1187, 523, 1187, 523, 871, 523, 1187, 523, 523, 523, 1187, 523, 735, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 1351095234128524906, 0, 1187, 1187, 135, 1187, 135, 1187, 135, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 135, 135, 1187, 135, 135, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 3404727361258841522, 3544602020799367058, 2783230621020358482, 3396001688570447234, 2846281514162144658, 3099115085006620698, 2369259326617354130, 0, 1187, 135, 135, 1187, 1187, 1187, 1187, 1187, 1187] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_7_8_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.l suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.l ([2271863709635307890] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_7_8_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.r suffix368 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.l T5_0.r ([0, 13, 3546760635689265594, 2902174143277672962, 0, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 871, 2714575467555089822, 13, 3583053315523717610, 1366631388704034698, 0, 871, 523, 871, 523, 871, 871, 871, 735, 735, 523, 735, 523, 735, 735, 735, 735, 871, 871, 871, 523, 871, 871, 871, 871, 523, 871, 523, 871, 871, 871, 13, 2570838511353032326, 3555574320905816762, 3591910981188512538, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_7_8_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.l suffix439 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.l ([1077437944005253794] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_7_8_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.r suffix440 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.l T3_7.r T4_8.r T5_0.r ([0, 1937449447524047570, 0, 871, 871, 1549244271641081682, 135, 871, 871, 871, 871, 871, 1187, 871, 871, 871, 278155646173544446, 871, 871, 871, 135, 871, 2063660907944992766, 871, 871, 1187, 135, 871, 871, 871, 0, 135, 135, 1187, 135, 135, 1014270019459293182, 135, 135, 135, 135, 135, 1669942929715990526, 304988308250976254, 1280385696937286546, 0, 871, 523, 1187, 871, 871, 735, 816678576524460030, 871, 735, 523, 735, 523, 735, 735, 735, 735, 871, 523, 1187, 871, 871, 871, 2111374755278548990, 871, 1187, 523, 1187, 523, 3102201694848491150, 735, 1187, 871, 5336526334155338, 0, 1187, 1187, 135, 7250610264226706, 1187, 7092761642981938, 1187, 735, 1187, 1187, 1187, 735, 1187, 1187, 135, 135, 1187, 135, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1318944046049193982, 7984284701642582, 0, 4266861587350936090, 135, 871, 4212369791455939090, 871, 3372026246493933078, 2495051376395930894, 0, 4194988711299848762, 871, 1187, 1187, 871, 3354209759984991878, 4231175837951089250, 523, 1187, 523, 871, 1187, 4528598131188996762, 1187, 0, 135, 135, 1187, 1187, 1187, 1187, 1187, 1187, 2579687380991979334, 1489605868975534078] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_7_8_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.l suffix581 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.l ([1452033820350184250] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_7_8_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.r suffix582 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.l T5_0.r ([0, 9, 9, 3297608617793668086, 9, 4158819392514004570, 1366707289923480266, 0, 9, 523, 523, 523, 735, 523, 735, 523, 9, 523, 9, 523, 735, 523, 735, 523, 9, 523, 9, 523, 9, 523, 4437471072472626826, 523, 9, 523, 523, 9, 523, 9, 9, 0, 9, 735, 735, 9, 9, 4203600387989035066, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_7_8_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.l suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.l ([978360053577492722] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_8_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.r suffix630 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.l T4_8.r T5_0.r ([0, 9, 2630662989147259862, 1927697308035318742, 717556062971493518, 0, 1187, 523, 1187, 523, 735, 523, 735, 523, 9, 523, 9, 523, 735, 523, 735, 523, 1187, 523, 1187, 523, 1187, 523, 1187, 523, 9, 523, 9, 523, 9, 523, 1187, 523, 824578938523260514, 0, 1187, 1187, 1187, 1187, 735, 1187, 1187, 1495317031882486310, 1187, 21, 1187, 735, 1187, 1187, 1187, 1187, 1187, 523, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 9, 1567770183817880478, 1415389932476057226, 0, 9, 9, 735, 735, 735, 735, 9, 9, 9, 523, 9, 673321065212934746, 21, 6283292308687434, 3333303240587003250, 2738379970066851146, 2928374252201191474, 0, 523, 523, 4437330412293601034, 523, 1187, 523, 523, 523, 523, 9, 523, 1187, 0, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1398193510486301374, 807606773955267674] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_8_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.l suffix743 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.l ([1812848391599065538] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_7_8_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.r suffix744 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.l T5_0.r ([0, 3209219362264631778, 3601314004687804954, 2515515486307601066, 0, 735, 523, 735, 523, 735, 735, 735, 735, 735, 735, 735, 523, 735, 735, 735, 4321643654462052882, 523, 4186412520456149562, 523, 871, 3610985307749080422, 735, 4546973169394842154, 4195525272827017810, 523, 735, 2373111136188993438, 2146510588134107858, 738212910044010994, 2076093626366943230, 3646288428284844954, 3664610690158640130] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_7_8_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.l suffix781 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.l ([96476175331683066] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_7_8_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.r suffix782 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.l T2_10.r T3_7.r T4_8.r T5_0.r ([0, 258649209806089358, 0, 735, 523, 735, 523, 735, 735, 735, 735, 735, 523, 735, 523, 735, 735, 735, 735, 799156464455356274, 523, 1187, 523, 735, 523, 655072422488866814, 735, 735, 523, 1983299606755789498, 523, 735, 735, 735, 735, 6141806457797090, 0, 735, 735, 1187, 1187, 735, 735, 735, 735, 735, 735, 735, 735, 735, 1187, 1187, 1187, 1187, 1187, 735, 1187, 1187, 735, 1187, 21, 735, 1187, 954363969036677118, 7975866867420686, 6941156296887138, 0, 735, 735, 735, 735, 735, 735, 735, 735, 1253945577857280674, 735, 735, 735, 735, 6937964715752546, 486139480782852094, 21, 2578249221926194214, 0, 4258346969271335570, 523, 1187, 523, 3773202855180459494, 1187, 523, 3951855904450083578, 523, 3800356394289511998, 858099418112352254, 1187, 4519582247648500442, 0, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 1187, 2372891422917337086, 1125131383683575806, 759372062132661926, 61125411560251390, 2102834127178498046, 693006116977020926] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_8_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.l suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_8_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.r suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_8_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.l suffix900 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7_8_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.r suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.l T4_8.r T5_0.r ([3116496370876238346] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_8_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.l suffix901 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_8_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.r suffix901 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_8_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.l suffix901 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_7_8_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.l.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.l T3_7.r T4_8.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_7_8_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.l suffix902 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_7_8_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.r suffix902 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.l T5_0.r ([3361929132844784330] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_7_8_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.l suffix903 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_7_8_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.r suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.l.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.l T4_8.r T5_0.r ([2140082057840795126] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_7_8_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.l suffix904 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_7_8_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.r suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.l.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.l T5_0.r ([3011307269427756034] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_7_8_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.l suffix905 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.l.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_7_8_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.r suffix905 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_10.r.v).add T3_7.r.v).add T4_8.r.v).add T5_0.r.v) T1_7.r T2_10.r T3_7.r T4_8.r T5_0.r ([0, 3406638874636836446] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_7_8_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_10.v).add T3_7.v).add T4_8.v).add T5_0.v) T1_7 T2_10 T3_7 T4_8 T5_0 suffix142 = some suffix907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_10 T3_7 T4_8 T5_0 suffix143 = some suffix907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
            · exact ok_root_7_8_0_b0
            · exact ok_root_7_8_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix230)
            · exact ok_root_7_8_0_b2
            · exact ok_root_7_8_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_7_8_0_b4
            · exact ok_root_7_8_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_7_8_0_b6
            · exact ok_root_7_8_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_7_8_0_b8
            · exact ok_root_7_8_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_7_8_0_b10
            · exact ok_root_7_8_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix781)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix744)
            · exact ok_root_7_8_0_b12
            · exact ok_root_7_8_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_7_8_0_b14
            · exact ok_root_7_8_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_8_0_b16
            · exact ok_root_7_8_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_7_8_0_b18
            · exact ok_root_7_8_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_7_8_0_b20
            · exact ok_root_7_8_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
            · exact ok_root_7_8_0_b22
            · exact ok_root_7_8_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_7_8_0_b24
            · exact ok_root_7_8_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix903)
            · exact ok_root_7_8_0_b26
            · exact ok_root_7_8_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix904)
            · exact ok_root_7_8_0_b28
            · exact ok_root_7_8_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_7_8_0_b30
            · exact ok_root_7_8_0_b31

theorem ok_root_7_8_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.l suffix908 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.l.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.l ([0, 4112636652858000174, 4400937732761084334, 3679834138470302486, 3986140795020067222, 4608616516883268922, 4608916287959020650, 0, 523, 523, 523, 523, 871, 871, 871, 523, 523, 523, 523, 523, 523, 523, 523, 523, 871, 871, 871, 523, 871, 871, 871, 871, 523, 523, 523, 523, 523, 523, 523, 523, 0, 871, 963, 523, 963, 871, 871, 871, 871, 523, 523, 523, 523, 523, 523, 523, 523, 871, 963, 963, 963, 871, 1255, 871, 963, 523, 523, 523, 523, 523, 523, 523, 523, 4148977797078237958, 4455319689539621246, 3662145289891603158, 3995499958254403910, 4609012504260752698, 4609268299166364778, 0, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 0, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 4103260052055966922, 4391543505413243798, 4608941774429018026, 4609144676938225394, 4608198711071278890, 4608546817683805802, 4148656765452559546, 4463988230622868350, 4609293798470940618, 4609470312726247194, 4608678269888755530, 4608986806984382082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_7_8_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.r suffix1065 = some suffix1137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_10.l.v).add T3_7.l.v).add T4_8.l.v).add T5_1.r.v) T1_7.l T2_10.l T3_7.l T4_8.l T5_1.r ([0, 4608297190309404790, 4310532235936219142, 4609207121241420734, 0, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 963, 4609137679719477846, 4256911381645967366, 4609515164902126534, 0, 523, 963, 523, 963, 523, 963, 523, 963, 523, 523, 523, 523, 963, 523, 523, 523, 523, 963, 523, 963, 523, 963, 523, 523, 523, 523, 523, 4609472137512866334, 4607901348943381118, 4608881622832985530, 4609216320620590418, 4609268831305651666, 4465417963691840906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1137
  | decide +kernel

theorem ok_root_7_8_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix1138 = some suffix1139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l ([3143519201321780038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1139
  | decide +kernel

theorem ok_root_7_8_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix1139 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r ([3449764268065743294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_7_8_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix1140 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l ([2576065974372148258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_7_8_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix1141 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r ([2783231789150937846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_7_8_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix1142 = some suffix1175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 135, 135, 523, 523, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 135, 135, 523, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1175
  | decide +kernel

theorem ok_root_7_8_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix1175 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r ([0, 963, 963, 135, 135, 871, 963, 135, 135, 523, 523, 135, 523, 523, 523, 135, 135, 963, 963, 135, 135, 135, 963, 135, 135, 523, 523, 135, 135, 523, 523, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_7_8_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix1208 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_7_8_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix1238 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_7_8_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l ([3080724013570589390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_7_8_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r suffix1272 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.r ([3414043480381473078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_7_8_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l suffix1273 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.l ([2431950975501296446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_7_8_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r suffix1274 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.l T4_8.r.r T5_1.l.r ([2702167245217923526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_7_8_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l suffix1275 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.l ([0, 523, 523, 523, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 135, 135, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_7_8_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r suffix1308 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.l T5_1.l.r ([0, 523, 523, 523, 523, 523, 523, 135, 523, 523, 523, 523, 523, 523, 507, 523, 523, 523, 523, 135, 523, 523, 523, 135, 135, 523, 523, 523, 523, 523, 523, 523, 523] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_7_8_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l suffix1341 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 1187, 135, 523, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 523, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_7_8_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r suffix1374 = some suffix1407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_10.l.r.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.l T2_10.l.r T3_7.l.r T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 523, 523, 135, 523, 135, 523, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 523, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1407
  | decide +kernel

theorem ok_root_7_8_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l suffix1407 = some suffix1408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.l ([3652425546947617978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1408
  | decide +kernel

theorem ok_root_7_8_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r suffix1408 = some suffix1409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.l T5_1.l.r ([3958679384014734206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1409
  | decide +kernel

theorem ok_root_7_8_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l suffix1409 = some suffix1410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1410
  | decide +kernel

theorem ok_root_7_8_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r suffix1410 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.l.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.l T4_8.r.r T5_1.l.r ([3278627378810799194] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_7_8_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l suffix1411 = some suffix1439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.l ([0, 4013196907141203154, 1315, 135, 135, 1315, 135, 135, 135, 523, 523, 135, 135, 523, 523, 135, 135, 1315, 135, 1315, 135, 4454822108988482890, 17, 135, 4608493586093979530, 4608555304690087754, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1439
  | decide +kernel

theorem ok_root_7_8_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r suffix1439 = some suffix1472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.l.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.l T5_1.l.r ([0, 1315, 963, 135, 135, 1315, 963, 135, 135, 523, 523, 135, 135, 523, 523, 135, 135, 1315, 1315, 135, 1315, 1315, 1315, 135, 135, 1315, 1315, 135, 1315, 523, 1315, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1472
  | decide +kernel

theorem ok_root_7_8_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l suffix1472 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.l ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_7_8_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r suffix1488 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.l.v).add T3_7.l.r.v).add T4_8.r.r.v).add T5_1.l.r.v) T1_7.l.r T2_10.l.l T3_7.l.r T4_8.r.r T5_1.l.r ([0, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135, 135] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_7_8_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l suffix1517 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_10.l.r.v).add T3_7.l.l.v).add T4_8.r.l.v).add T5_1.l.l.v) T1_7.l.r T2_10.l.r T3_7.l.l T4_8.r.l T5_1.l.l ([3661767083661345930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
