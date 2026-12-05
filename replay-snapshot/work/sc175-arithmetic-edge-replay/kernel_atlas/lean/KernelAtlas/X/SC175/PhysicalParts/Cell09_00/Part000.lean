import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_0.v).add v.v) T1_9 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 305119268576030718, 1615455266933894510, 5293108005105510, 0, 764213459023081470, 7363895830425038, 1318459583876500434, 323938122203803022] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1768252199141379350, 0, 1930285028292971606, 0, 7813106049067730, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1604658051722014222, 1703416187017735358, 1094383433807277526, 1927548755471870922, 3065262503545472746, 0, 0, 0, 21, 0, 0, 21, 6811755109887422, 0, 5584829569388534, 313664276080827950, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 1500639854580899354, 1344047012413698006, 2009822984027484006, 1864982711443779582, 2947266181257161822, 2044642233694899574, 2711174763939843050, 0, 3452906322875421342, 3191697544873747038, 3335874838260424710, 0, 0, 0, 0, 7374222184143426, 8641512225621014, 7277777800412082, 0, 6239931939089782, 0, 5852350693051646, 4854779660922862, 139619617741778870, 1446863640375541758, 1461967162229923150, 0, 0, 1022501443927551998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2053808278312124414, 2387399288966688766, 2377908623001792430, 3315668272382414142, 3635274518502452510, 0, 3431749936401000466, 3350685186242521010, 2893758220249137654, 0, 4845657494597318, 1594281871601676062, 1981591319807913286] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4607972581203806514, 4607453938292353378, 4607594350793671662, 4291937971690972298, 3771362664197390342, 3923799231250964486, 2830454578873819142, 2559597095571636918, 3064448065011826694, 2605186772164920650] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([4609217340429755214, 4608725124393403214, 0, 0, 0, 3643420112211460286, 3698263511460118534, 3071462684590490526, 3697463136268304446, 1, 3036436624904069126, 4085247507760889862, 3733491456042910326, 3481826678993887238, 0, 3644892937669378054, 3788554929860067334, 1, 3235205954498863110, 3887928815839723526, 4202410788660699142, 1, 3536727029504663558, 0, 2657131265393952218, 3161534183552230350, 2684151927308478138, 2666182862430674950, 1855490248967914570, 3269620179027789194, 0, 3941166173829210494, 3378575155120285314, 3189729844869300230, 2757167419740807894, 4255907372836905734, 3725081644142157830, 13, 2983805287110033414, 3145469599066324998, 2901606783886329178, 0, 2308534621469027042, 3209316249238698474, 3307870839044407302, 3519030641606164486, 3099993564741780842, 2576146866189515138, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add v.v) T1_9 T2_0 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix138 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix138 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix138 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix138 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_0.v).add T3_7.v).add T4_5.v).add v.v) T1_9 T2_0 T3_7 T4_5 v

theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_5 : run_root_7_5 T5_5 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_6 : run_root_7_5 T5_6 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_7 : run_root_7_5 T5_7 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_8 : run_root_7_5 T5_8 suffix141 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_7_5_9 : run_root_7_5 T5_9 suffix141 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_9 ([0, 2485994818449442490, 1891731742472407986] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_7_5_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.l suffix145 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.l ([0, 3440837174061154310, 3706558820321419270, 3742499449866125662] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_7_5_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.r suffix149 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_5.l T5_10.r ([4406099331050115614] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_5_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.l suffix150 = some suffix283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.l ([0, 17, 3233592297532760342, 17, 3008412140011938422, 2756211080192803478, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 2467980489301238750, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 2711315821726490630, 2458973419248099614, 2378111674351091718, 1306052584094683798, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 3215577705548538414, 17, 3665987267859777318, 17, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 879, 2783232549309710534, 2549045179657609790, 2495002842522976510, 0, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix283
  | decide +kernel

theorem ok_root_7_5_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l suffix284 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l ([3706575704324587526] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_7_5_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r suffix285 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r ([4049279975249346566] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_7_5_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l ([3517318760742371662] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_7_5_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r suffix287 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r ([3950050992285294870] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_7_5_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l suffix288 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l ([4108303204294108394] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_7_5_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r ([4609094407034463338] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_7_5_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l suffix290 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 435, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_7_5_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r suffix323 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 435, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_7_5_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l suffix356 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l ([3108010520186347526] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_7_5_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r suffix357 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r ([3464155242732298246] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_7_5_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l ([2981505153609531398] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_7_5_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r ([3450310132496261126] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_7_5_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l suffix360 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_7_5_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r suffix387 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r ([4136538662777999554] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_7_5_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l suffix388 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 879, 879, 879, 879, 587, 587, 879, 435, 879, 435, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_7_5_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r suffix421 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r ([0, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 879, 879, 879, 879, 587, 587, 435, 879, 435, 435, 879, 879, 435, 879, 879, 879, 435, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_7_5_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l suffix454 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.l ([3688455580749332726] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_7_5_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r suffix455 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.l T5_10.r.r ([4220073619064733702] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_7_5_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l suffix456 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.l ([3458771759185035894] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_7_5_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r suffix457 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.l T4_5.r.r T5_10.r.r ([4021835761410859398] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_7_5_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l suffix458 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.l ([0, 879, 879, 435, 435, 879, 879, 879, 879, 879, 879, 435, 435, 879, 879, 879, 435, 21, 435, 435, 21, 879, 435, 435, 435, 435, 879, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_7_5_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r suffix487 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.l T5_10.r.r ([0, 879, 435, 879, 879, 879, 879, 967, 435, 435, 879, 967, 435, 879, 435, 435, 435, 435, 435, 21, 21, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_7_5_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l suffix510 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.l ([0, 435, 435, 435, 435, 879, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_7_5_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r suffix543 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.l.r T4_5.r.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_7_5_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l suffix575 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.l ([3233803420769230854] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_7_5_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r suffix576 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.l T5_10.r.r ([3590000885505187846] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_7_5_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l suffix577 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.l ([3035433815094231294] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_7_5_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.l T4_5.r.r T5_10.r.r ([3607584189926440966] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_7_5_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l suffix579 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.l ([0, 879, 879, 435, 435, 879, 879, 879, 435, 879, 435, 879, 879, 879, 435, 435, 435, 879, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_7_5_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r suffix601 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.l T5_10.r.r ([0, 879, 967, 435, 435, 879, 967, 435, 435, 967, 967, 435, 435, 879, 967, 435, 879, 435, 21, 435, 435, 4265408682274594822, 4608270956296692174, 435, 435, 3143977405428080646, 3626029364981768198, 435, 435, 3207265650684944390, 4148746083030827014, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_7_5_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l suffix634 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.l ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 879, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_7_5_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r suffix667 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.r.v).add T3_7.l.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.r T3_7.l.r T4_5.r.r T5_10.r.r ([0, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_7_5_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.l.v).add T4_5.r.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.r suffix283 = some suffix700 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_0.l T3_7.l T4_5.r T5_10.r suffix284 = some suffix700
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_7_5_10_b3_b0
            · exact ok_root_7_5_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_7_5_10_b3_b2
            · exact ok_root_7_5_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix289)
            · exact ok_root_7_5_10_b3_b4
            · exact ok_root_7_5_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
            · exact ok_root_7_5_10_b3_b6
            · exact ok_root_7_5_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_7_5_10_b3_b8
            · exact ok_root_7_5_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix359)
            · exact ok_root_7_5_10_b3_b10
            · exact ok_root_7_5_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_7_5_10_b3_b12
            · exact ok_root_7_5_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_7_5_10_b3_b14
            · exact ok_root_7_5_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_7_5_10_b3_b16
            · exact ok_root_7_5_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix457)
            · exact ok_root_7_5_10_b3_b18
            · exact ok_root_7_5_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
            · exact ok_root_7_5_10_b3_b20
            · exact ok_root_7_5_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
            · exact ok_root_7_5_10_b3_b22
            · exact ok_root_7_5_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_7_5_10_b3_b24
            · exact ok_root_7_5_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_7_5_10_b3_b26
            · exact ok_root_7_5_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_7_5_10_b3_b28
            · exact ok_root_7_5_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_7_5_10_b3_b30
            · exact ok_root_7_5_10_b3_b31

theorem ok_root_7_5_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.l suffix700 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.l ([3879107805106464754] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_7_5_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.r suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.l.v).add T5_10.r.v) T1_9.l T2_0.l T3_7.r T4_5.l T5_10.r ([4609429696596235778] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_7_5_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_10.l suffix702 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_0.l.v).add T3_7.r.v).add T4_5.r.v).add T5_10.l.v) T1_9.l T2_0.l T3_7.r T4_5.r T5_10.l ([0, 2360581093928732018, 3333622496280704250, 1950705148529203982, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 2426203179857267718, 1766519358467931290, 2041524808692993374, 1632163435798390186, 267300069881165650, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 1600647034272410134, 3662103793003611922, 2053649983007918210, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 2399040363568966678, 2648727905308368722, 1650274590278788994, 0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 1960402840289381146] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_7_5_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l ([3428998531909040126] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_7_5_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r ([4222197727565452954] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_7_5_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l suffix810 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_7_5_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r suffix843 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r ([0, 879, 879, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_7_5_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l suffix874 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l ([3228279045254847686] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_7_5_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r suffix875 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r ([3475765369661037434] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_7_5_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l suffix876 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_7_5_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.r suffix897 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.r ([3354370120385305838] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_7_5_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.l suffix898 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_7_5_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.r suffix913 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.l T5_10.r.r ([4195467555537687542] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_7_5_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.l suffix914 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.l ([0, 879, 587, 587, 587, 879, 587, 587, 587, 879, 587, 587, 587, 879, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_7_5_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.r suffix947 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.l T4_5.r.r T5_10.r.r ([0, 587, 879, 587, 587, 587, 879, 587, 587, 587, 879, 587, 587, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 587, 879, 879, 879, 587, 879, 879, 879, 587, 587] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_7_5_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.l suffix980 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.l ([2111210561836804962] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_7_5_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.r suffix981 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.l T5_10.r.r ([2904204512728685506] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_7_5_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.l suffix982 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.l ([0, 879, 879, 587, 587, 879, 587, 879, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_7_5_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.r suffix1006 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_0.l.r.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.l T2_0.l.r T3_7.r.r T4_5.r.r T5_10.r.r ([0, 879, 879, 587, 587, 587, 587, 879, 587, 587, 587, 587, 879, 879, 879, 879, 879, 879, 879, 879, 879, 587, 587, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_7_5_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l suffix1032 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.l ([4351440408229488962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_7_5_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.l T5_10.r.r ([4609063581014108190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_7_5_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l suffix1034 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 879, 879, 879, 879, 879, 879, 435, 879, 879, 879, 879, 879, 435, 435, 435, 879, 879, 879, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_7_5_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r suffix1067 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.l.v).add T4_5.r.r.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.l T4_5.r.r T5_10.r.r ([0, 879, 879, 879, 879, 879, 879, 879, 879, 435, 879, 435, 435, 879, 879, 879, 879, 435, 879, 435, 435, 879, 4322172234819967986, 879, 879, 435, 435, 435, 435, 879, 879, 435, 435] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_7_5_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l suffix1100 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.l ([2912745166866472086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_7_5_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.l.v).add T5_10.r.r.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.l T5_10.r.r ([3620249778006375774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_7_5_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l suffix1102 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_0.l.l.v).add T3_7.r.r.v).add T4_5.r.r.v).add T5_10.r.l.v) T1_9.l.r T2_0.l.l T3_7.r.r T4_5.r.r T5_10.r.l ([0, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 1742274924105305446, 879] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_00
