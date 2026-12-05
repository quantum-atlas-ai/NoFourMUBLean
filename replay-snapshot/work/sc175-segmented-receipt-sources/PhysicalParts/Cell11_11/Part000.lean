import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_11.v).add v.v) T1_11 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 3897425679365423062, 1, 3361287170271064062, 4330533112729624558] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([4220968168808357886, 4609101011265326150, 3270032121407246334, 0, 3869547953647525526, 1, 0, 4608582133056192334, 4607935547440131734, 4607997365180620510, 4608556430585064550, 3528034559680811006, 3492446248657849702, 1, 0, 0, 3491646219598437526, 1, 0, 0, 3617162360684289654, 3036589649641348694, 4059425645906095486, 0, 0, 1, 1, 3182379288109940706, 1921024962115133438, 0, 763706354804781054, 9, 1, 9, 0, 9, 9, 9, 9, 9, 4142315559782589038, 0, 0, 0, 1619475152683138490] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add v.v) T1_11 T2_11 T3_2 v L5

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

theorem ok_root_2_2 : run_root_2 T4_2 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix50 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 3976798982402744142, 3396678320623542270, 3616396199018209206, 0, 4517116518983171678, 4607831011229739762, 3769519504943885226, 4291937335582804122, 0, 3333690104437808822, 4112179443299278846, 3725054783162162614, 4490094956115401958, 2595992043617824766, 3252787364715634686, 3968547013801205758, 4608427641520991394, 0, 4409030437768231458, 4607522011975273266, 0, 4607444147616540266, 4608147009829901738, 3242765875994071038, 2937669188504464398, 0, 9, 3334952941830219882] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_11 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix79 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([0, 3617109472998071566, 17, 3279593874678357990, 2784625144704802214, 3616396517285535606, 3252115593410649518] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.l suffix87 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.l ([4265284711150001630] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.r suffix88 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.l T5_2.r ([0, 21, 21, 4201865816301853674, 4237895663253228114, 21, 4129808136624921178, 21, 4472081569935252518, 3734520904792402050, 3940657243451858710, 4352630045158050758, 4436052670441253282, 21, 4608156741531712658, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 3161535438512508558, 3463276081981123586, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.l suffix127 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.l ([0, 3000521390739692838, 3342451915014282326, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.r suffix131 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.l T4_7.r T5_2.r ([0, 3742639675299339686, 3243022650076482782, 3895621170841820130, 3787535555556264610, 3206580523540381038, 2891978439206748158, 3731428429553024386, 2108945934879678462, 1244994226070941246, 3688482062026677710, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 2928007112376196646, 0, 411, 9, 411, 411, 2036357103699553550, 411, 411, 1011, 411, 411, 1011, 1011, 411, 411, 3215578308767927654, 2657818418100980650, 2153573812847881526] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.l suffix186 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.l ([3895620475275590702] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.r suffix187 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.l T5_2.r ([0, 21, 21, 21, 21, 4138815224328133018, 4354988550637348538, 4084772037490550882, 21, 3598383805059541618, 3625405985677879538] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.l suffix198 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.l ([3769801392886127694] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.r suffix199 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.l T3_2.r T4_7.r T5_2.r ([0, 3877606695140694674, 3886614352934488306, 3688455699853138914, 3535333865450203882, 3643419964843731346, 3886613842905955154, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 3481465987339918526, 0, 411, 411, 5, 2666289305853873230, 3535333548176190026, 3449765558212020578, 3296642931117292426, 3125506591140793082, 411, 411, 1011, 1011, 411, 411, 3170542244646689902, 1011, 411, 411, 2576067780047511030, 411, 411, 411, 3008412906649820222, 2729322108300299178, 3913635372043311570, 4003707741693159338, 3715477168936221506, 3643420007768164818, 3458772319857634178, 3332672190337395330, 3287635688795307174, 2972384477870541902, 3535333736274962698, 3323664682729458282] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.l suffix267 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.l ([0, 1, 3464720621023866878, 1, 2703490188302098286, 3369648816381762830, 4287898365290373118, 3081669283458063542, 0, 411, 411, 411, 411, 411, 411, 411, 411, 1, 411, 1, 411, 907, 411, 907, 411, 411, 411, 411, 1, 411, 1, 411, 411, 907, 411, 907, 411, 1, 2771680493465190398, 1, 2856796435242819310, 0, 3734856411644248062, 907, 3311720713469054974, 907, 907, 907, 1, 907, 907, 907, 1, 907, 907, 1, 907, 907, 1, 0, 907, 411, 1, 411, 907, 411, 907, 411, 907, 907, 1, 907, 907, 907, 907, 1, 1, 907, 907, 907, 411, 1, 907, 907, 907, 2837671278613196798, 1, 3368700065048710670, 3161534658551177054, 1, 1, 1, 2504668539740745726, 1, 2072701268032344062] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.r suffix362 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.l T4_7.l T5_2.r ([0, 4379214866290733054, 4226633743557086150, 3415827846563995646, 3731568037466033438, 4608247811893599466, 4608828525442157026, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 3317020238257954814, 3533602197246614742, 2655233591568289790, 3043079587302211134, 0, 4436605119031468030, 411, 411, 411, 4374156327714086378, 411, 411, 411, 13, 3389130248253369990, 13, 907, 411, 411, 411, 411, 411, 1, 3519299500997689342, 907, 4009659426099396578, 4122935868479830922, 0, 411, 411, 411, 411, 411, 411, 411, 411, 2785525122824577022, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 1, 411, 1, 411, 907, 411, 411, 411, 0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 2514072064636636430, 2009823069927009886, 9, 3350686339193695406, 9, 2918341092851936950, 2361332367482505794, 1713314990421363926, 1200098331631062478, 9, 2289160123587480670, 9, 1739853168141348358, 1776515043340307042] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.l suffix541 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.l ([0, 1, 1, 2847482394628332926, 2496456882122661238, 1, 1, 1911445820545179614, 1, 2819516276915871742, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_2_7_2_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix553 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_2_7_2_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r ([3123894782864355074] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_2_7_2_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l ([988525774444044286] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_7_2_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r ([502647568915099086] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_7_2_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix572 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_7_2_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix605 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_2_7_2_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix638 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l ([0, 411, 411, 1011, 411, 411, 1, 1011, 1, 411, 1011, 411, 411, 1, 1011, 411, 411, 411, 1829173594732036094, 411, 411, 411, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_2_7_2_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix661 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r ([0, 411, 411, 1011, 1011, 411, 411, 411, 411, 411, 411, 1011, 1011, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 1011, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_2_7_2_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l ([2132939670044438526] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_2_7_2_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r ([2426394701115043838] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_2_7_2_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_2_7_2_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r ([7735085875498366] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_2_7_2_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix696 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 1, 411, 1, 411, 411, 411, 781816498766716926, 411, 411, 411, 411, 411, 411, 411, 411, 411, 1, 411, 411, 411, 411, 1, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_7_2_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix728 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_2_7_2_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix761 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l ([0, 411, 1011, 1, 411, 1, 1011, 1, 1, 1011, 1011, 411, 1, 411, 1, 1, 411, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_2_7_2_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix779 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r ([0, 411, 411, 1011, 1011, 411, 411, 411, 411, 1011, 411, 1011, 1011, 411, 411, 1011, 1011, 411, 411, 1011, 1011, 411, 411, 411, 411, 411, 411, 1011, 1011, 411, 411, 1011, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_2_7_2_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.l ([1388537702460026846] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_2_7_2_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_7_2_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l suffix814 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_7_2_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r suffix814 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.l T4_7.r.r T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_7_2_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.l ([2315201885219688446] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_2_7_2_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.l T5_2.r.r ([1911122092945468274] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_2_7_2_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.l ([1793338328138936318] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_2_7_2_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r suffix817 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.l.r T4_7.r.r T5_2.r.r ([1406895036928830646] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_2_7_2_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_2_7_2_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r suffix819 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_2_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l suffix820 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_2_7_2_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r suffix820 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.l T4_7.r.r T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_2_7_2_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l suffix821 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.l ([1050987460951101438] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_2_7_2_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r suffix822 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.l T5_2.r.r ([2825777821494779730] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_7_2_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l suffix823 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.l ([673010496648744958] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_2_7_2_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r suffix824 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.r T3_2.l.r T4_7.r.r T5_2.r.r ([826581295234239622] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.r suffix552 = some suffix825 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_2.l T4_7.r T5_2.r suffix553 = some suffix825
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_2_7_2_b11_b0
            · exact ok_root_2_7_2_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
            · exact ok_root_2_7_2_b11_b2
            · exact ok_root_2_7_2_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
            · exact ok_root_2_7_2_b11_b4
            · exact ok_root_2_7_2_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_2_7_2_b11_b6
            · exact ok_root_2_7_2_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_2_7_2_b11_b8
            · exact ok_root_2_7_2_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_7_2_b11_b10
            · exact ok_root_2_7_2_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_7_2_b11_b12
            · exact ok_root_2_7_2_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_2_7_2_b11_b14
            · exact ok_root_2_7_2_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_2_7_2_b11_b16
            · exact ok_root_2_7_2_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_2_7_2_b11_b18
            · exact ok_root_2_7_2_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
            · exact ok_root_2_7_2_b11_b20
            · exact ok_root_2_7_2_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
            · exact ok_root_2_7_2_b11_b22
            · exact ok_root_2_7_2_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix821)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_7_2_b11_b24
            · exact ok_root_2_7_2_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
            · exact ok_root_2_7_2_b11_b26
            · exact ok_root_2_7_2_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix822)
            · exact ok_root_2_7_2_b11_b28
            · exact ok_root_2_7_2_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix824)
            · exact ok_root_2_7_2_b11_b30
            · exact ok_root_2_7_2_b11_b31

theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_2.l suffix825 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_11.r T3_2.r T4_7.l T5_2.l ([0, 3715986303465036886, 4318958505723001682, 3396582685236272150, 3859925741395254310, 4246901109161785682, 17, 4138814804280466082, 3441749892937031038, 4174902831400873846, 3045754475080850686, 0, 907, 907, 907, 411, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 4085061072778697758, 4296439020405975842, 3527160334248844266, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 17, 3458771980974242998, 17, 3260613176672501638, 3296642316241391062, 2999747497737330526, 3040283255885647870, 17, 17, 3463275443146214402] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_2_7_2_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix909 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_2_7_2_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix926 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r ([4607787778148856718] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_7_2_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix927 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_2_7_2_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix960 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_2_7_2_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l suffix992 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.l ([4589174834828437002] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_2_7_2_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_7_2_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.l ([4345980558280665090] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_2_7_2_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.l T3_2.r.r T4_7.l.r T5_2.r.r ([4607339281435337726] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_2_7_2_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l suffix996 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.l ([0, 907, 4608354379893793078, 411, 411, 907, 411, 907, 907, 907, 907, 907, 411, 411, 907, 411, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_2_7_2_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r suffix1016 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.l T5_2.r.r ([4608568323598829846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_2_7_2_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l suffix1017 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.l ([0, 411, 411, 411, 411, 411, 411, 411, 411, 907, 411, 411, 411, 907, 411, 907, 411, 411, 411, 411, 411, 411, 411, 411, 411, 907, 411, 411, 411, 907, 411, 907, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_2_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r suffix1050 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.l T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_2_7_2_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.l ([4607627353314719986] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_2_7_2_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.l T5_2.r.r ([4608433561249009670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_2_7_2_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l suffix1085 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.l ([0, 907, 411, 907, 411, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 411, 907, 411, 907, 907, 907, 907, 907, 907, 907, 411, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel

theorem ok_root_2_7_2_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r suffix1118 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_11.r.r T3_2.r.r T4_7.l.r T5_2.r.r ([0, 411, 411, 411, 411, 4608130226129100950, 21, 411, 411, 907, 411, 411, 411, 907, 3798524483484356614, 907, 3906514108928069638, 411, 411, 411, 411, 21, 411, 411, 411, 411, 411, 411, 907, 3888025665303056390, 907, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_2_7_2_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l suffix1150 = some suffix1151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.l ([3625405487993997850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1151
  | decide +kernel

theorem ok_root_2_7_2_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r suffix1151 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.l T5_2.r.r ([3481774461813979058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_2_7_2_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l suffix1152 = some suffix1153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.l ([3422743633812204402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1153
  | decide +kernel

theorem ok_root_2_7_2_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r suffix1153 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_11.r.l T3_2.r.l T4_7.l.r T5_2.r.r ([3162019085838887226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
