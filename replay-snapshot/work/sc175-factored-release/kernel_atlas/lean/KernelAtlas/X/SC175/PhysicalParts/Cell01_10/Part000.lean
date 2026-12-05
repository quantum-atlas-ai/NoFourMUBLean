import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_10.v).add v.v) T1_1 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([817748848494518054, 4012713404263152886, 3680771418842209438, 4057749881220668702, 0, 3850584676084055198, 4608495542842115374, 4608631895173059746, 0, 0, 4608848146045912702, 0, 4610306872661250958, 4609778557810677114, 4087792395503015898, 4608740687277565618, 4609541328546928898, 0, 4609135597570070578, 3933058653955766946, 4060383228974864762, 4005837785050127290, 4607741519671404986, 4608731337099541362, 2972407064373464534, 0, 0, 3637406044411402714, 4240545019989072842, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add v.v) T1_1 T2_10 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([7373671418228030, 6934235966614982] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix33 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([7100683188882378] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix34 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([4247209383513038462, 3796541257234762490, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix37 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([4309951889162865418, 4084772011126064946, 4139448783327707142] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix40 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([4608227789489620178, 0, 0, 3862217165702463494, 4122871490110382086, 3253862020736688134, 3997026095800066054, 4491269466640154630, 0, 4436728519873126766, 2856454667484692486, 1711374837160006922] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add v.v) T1_1 T2_10 T3_1 T4_8 v

theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix52 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix52 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_1_8_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.l suffix54 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.l ([4608857560991977938] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_1_8_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.r suffix55 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_6.r ([0, 4609497280725832454, 4609277103723738086, 4609893061546505442, 4609699290011727266, 4429213082187907078, 4590972992792731654, 4609858349629575654, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 187, 187, 187, 31, 31, 31, 187, 31, 31, 31, 31, 31, 31, 31, 31, 21, 4608951613930845210, 4609664320103044370, 4609417754855437794, 4482930813684858886, 4608538781985251406, 4608835158183010934, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 4609189520733516850, 4608864666897944654, 4608784883300111458, 4608314936871018654] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_1_8_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.l suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.l ([4610760377284867090] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_1_8_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.r suffix141 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.l T4_8.r T5_6.r ([0, 4493168932449949378, 4511042344547522402, 5, 4610430026276549794, 0, 187, 187, 187, 187, 31, 187, 187, 187, 31, 31, 187, 187, 31, 31, 31, 31, 187, 187, 187, 187, 187, 187, 187, 31, 31, 187, 187, 31, 31, 187, 187, 4304497503740368714, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 4610139282835945210, 4609936706626598834, 4421331205765470362, 4430223824042072378, 4609328417266471950, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 4610856549831686098, 0, 4475417801955220050, 187, 4313521225633635194, 187, 187, 4169916442138909726, 187, 4547541263468993210, 1071, 4376659598325586850, 1071, 31, 31, 4206156241950481654, 1071, 187, 187, 187, 187, 187, 187, 4610050931063601426, 187, 187, 31, 31, 4430597562877090450, 187, 4555594899763762682, 4609489077237175046, 4285775192405317122, 4609312588302652970, 4438668400339720146, 4609418854106993406, 4608237831910142774, 0, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_1_8_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.l suffix278 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.l ([3727426179273924614] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_1_8_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.r suffix279 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.l T5_6.r ([0, 1, 3199308832717307910, 3573864142498062342, 0, 31, 31, 31, 31, 1, 1415, 1415, 31, 31, 31, 31, 31, 31, 31, 31, 1, 187, 187, 1, 31, 31, 31, 31, 31, 31, 31, 1650317920178302982, 1, 3225961046148005894, 4010055118364672006, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 1, 1514858336610537478, 3208219549834919942, 3216760659272540166, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_1_8_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.l suffix350 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.l ([4610972058427281510] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_1_8_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.r suffix351 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.l T3_1.r T4_8.r T5_6.r ([0, 4214426645140656134, 0, 187, 187, 187, 187, 1415, 1415, 187, 31, 31, 31, 31, 31, 31, 1415, 187, 187, 187, 187, 187, 187, 31, 31, 187, 187, 31, 31, 187, 0, 187, 1415, 187, 187, 187, 187, 1183776626977245994, 187, 187, 187, 187, 880845150550708478, 539473177134114050, 4349358917647818758, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3971847843945895466, 0, 3391199137751472978, 31, 187, 1174611450235652498, 187, 1192669451252976466, 31, 31, 2832427319926295654, 1071, 31, 31, 1071, 187, 187, 187, 187, 187, 31, 31, 3683827560414100330, 187, 31, 31, 187, 853498097017770622, 674224743522596522, 0, 187, 187, 187, 187, 187, 187, 4223095809513672710, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 0, 187, 187, 187, 31, 187, 31, 187, 187, 1577785792258084870, 1218201706063499926] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_1_8_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.l suffix492 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.l ([4608553296403801154] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_1_8_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.r suffix493 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.l T5_6.r ([0, 21, 21, 4609136241148810818, 21, 4608138542522851534, 4608548778018739238, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 21, 21, 0, 31, 31, 31, 31, 21, 4607734437681611038, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_1_8_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.l suffix540 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.l ([4610219528525141282] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_1_8_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.r suffix541 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.l T4_8.r T5_6.r ([0, 21, 4609699156121352242, 4610279697606130162, 4608870320140785086, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 4610742191542106290, 0, 1071, 31, 1071, 31, 31, 1071, 1071, 1071, 1071, 1071, 31, 31, 1071, 4610033295827310930, 1071, 1071, 31, 31, 4520801397725207378, 1071, 21, 1071, 1071, 31, 31, 1071, 21, 4610130103560002226, 4609875819879327378, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 9, 4577085014572354170, 4608925542971414154, 4609514837700163658, 4609023055531783030, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 0, 187, 4609778286699075882, 4441978594268919278, 31, 187, 21, 31, 1071, 187, 4608252934496277682, 4607946232791139930, 4608135790622722130] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_1_8_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.l suffix654 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.l ([3979390349366927366] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_1_8_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.r suffix655 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.l T5_6.r ([0, 3424339323139768326, 3279630459279622150, 3681396559723077638, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 1388344431135682566, 3897384666489405446, 4607734906900620010, 1442128244722569374, 3252239837967212550, 3368779386104659974] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_1_8_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.l ([4610483968840237638] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_1_8_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.r suffix693 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.l T2_10.r T3_1.r T4_8.r T5_6.r ([0, 4610378849666703446, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3462298859594008514, 0, 31, 31, 1071, 1071, 31, 31, 1071, 31, 31, 1071, 31, 31, 1071, 31, 31, 3300705027228588954, 187, 31, 31, 1071, 31, 31, 1071, 31, 31, 31, 880238219465741286, 998149312971102218, 4096589937789543366, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3645152728535177258, 997182275759928610, 9, 3879185915500765190, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 0, 31, 31, 187, 31, 187, 31, 1071, 31, 1071, 187, 187, 31, 31, 1469237803693428918, 1190810672052900898, 4607599860263637878, 4229750859072054514, 1513983528645890558, 1253588387549951378] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_1_8_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.l suffix811 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_1_8_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.r suffix811 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_1_8_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.l suffix811 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_1_8_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.r suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.l T4_8.r T5_6.r ([4501297811270144958] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_1_8_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.l suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_1_8_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.r suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_1_8_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.l suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_1_8_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.r suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.l T3_1.r T4_8.r T5_6.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_1_8_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.l suffix813 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_1_8_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.r suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.l T5_6.r ([4237894614060622574] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_1_8_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.l suffix814 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_1_8_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.r suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.l.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.l T4_8.r T5_6.r ([4607859157315118378] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_1_8_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.l suffix815 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_1_8_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.r suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.l.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.l T5_6.r ([3599149061747851270] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_1_8_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.l suffix816 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.l.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_1_8_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.r suffix816 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_1.r.v).add T4_8.r.v).add T5_6.r.v) T1_1.r T2_10.r T3_1.r T4_8.r T5_6.r ([0, 4049008296090877958] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_1_8_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_1.v).add T4_8.v).add T5_6.v) T1_1 T2_10 T3_1 T4_8 T5_6 suffix53 = some suffix818 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_10 T3_1 T4_8 T5_6 suffix54 = some suffix818
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_1_8_6_b0
            · exact ok_root_1_8_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix141)
            · exact ok_root_1_8_6_b2
            · exact ok_root_1_8_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix279)
            · exact ok_root_1_8_6_b4
            · exact ok_root_1_8_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix351)
            · exact ok_root_1_8_6_b6
            · exact ok_root_1_8_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_1_8_6_b8
            · exact ok_root_1_8_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
            · exact ok_root_1_8_6_b10
            · exact ok_root_1_8_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_1_8_6_b12
            · exact ok_root_1_8_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_1_8_6_b14
            · exact ok_root_1_8_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_8_6_b16
            · exact ok_root_1_8_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_8_6_b18
            · exact ok_root_1_8_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_1_8_6_b20
            · exact ok_root_1_8_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_1_8_6_b22
            · exact ok_root_1_8_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
            · exact ok_root_1_8_6_b24
            · exact ok_root_1_8_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_1_8_6_b26
            · exact ok_root_1_8_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
            · exact ok_root_1_8_6_b28
            · exact ok_root_1_8_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_1_8_6_b30
            · exact ok_root_1_8_6_b31

theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.l suffix819 = some suffix976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.l ([0, 4609030474043233530, 4608757383111185970, 4609487844707505818, 4609241142071293882, 4518466463389212982, 4022784408017216454, 0, 4609030628569683234, 715, 187, 187, 31, 715, 187, 187, 31, 715, 31, 187, 31, 31, 31, 31, 187, 4608590957431805002, 187, 187, 187, 4166856139613766206, 187, 187, 31, 4608458998907024450, 31, 187, 31, 4130695401199583846, 31, 187, 0, 715, 715, 715, 567, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 4608529268875269290, 4608458771357594890, 4608854620944037338, 4608784132016297522, 4076731284608926430, 715, 187, 567, 715, 715, 187, 715, 715, 715, 187, 715, 4608643403034428746, 4608313128924604058, 4609144728343688946, 4608836435901642794, 4499919901252256206, 4004242243926729826, 0, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 31, 715, 31, 715, 715, 715, 715, 715, 715, 715, 187, 715, 715, 715, 715, 715, 31, 715, 31, 715, 4608925363299865882, 4608625965693113906, 4166733363678871678, 3806181313130259110, 4536323064799850814, 4013610632750523302, 4608459153232098658, 4608093776362935954, 4094156834512699686, 3760626390318220110, 4481642186887479774, 3976966134990218322] ++ tail) = some tail from by
      intro tail
      rfl) suffix976
  | decide +kernel

theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.r suffix976 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_10.l T3_1.l T4_8.l T5_7.r ([0, 4464377977430333314, 4536901643862038762, 3563170770737481170, 0, 715, 715, 715, 715, 715, 715, 567, 567, 715, 715, 715, 715, 715, 715, 715, 715, 9, 4608704838413997698, 9, 715, 9, 567, 3905567689582929234, 715, 715, 715, 715, 715, 715, 715, 3036284412160100658, 4455414638054365538, 3580675004441896570, 0, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 3143781404855273970, 4464211410008291186, 3544980995828098474, 3089888623376262986, 3535384484111033938, 3089475266999838698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_1_8_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l ([4528898091478161466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_1_8_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r ([4555734550667336010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_1_8_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l ([4186950210934544746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_1_8_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r ([4177837136633928258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_1_8_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix1053 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_1_8_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix1086 = some suffix1119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r ([0, 567, 567, 187, 567, 187, 567, 187, 567, 187, 715, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 187, 187, 715, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1119
  | decide +kernel

theorem ok_root_1_8_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix1119 = some suffix1149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l ([0, 187, 187, 5, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1149
  | decide +kernel

theorem ok_root_1_8_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix1149 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r ([0, 567, 567, 567, 567, 187, 567, 567, 567, 187, 567, 4268458540600925238, 4268484774269557918, 187, 567, 187, 567, 187, 567, 187, 567, 187, 187, 187, 567, 187, 187, 187, 4394079986634464034, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_1_8_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix1182 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l ([4609716465258707114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_1_8_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix1183 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r ([4609452144691804626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_1_8_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l ([4430091569307064858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_1_8_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix1185 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r ([4447938438573857578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_1_8_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l suffix1186 = some suffix1219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.l ([0, 31, 31, 31, 187, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 187, 187, 187, 31, 31, 31, 187, 31, 31, 31, 187, 31, 31, 31, 31] ++ tail) = some tail from by
      intro tail
      rfl) suffix1219
  | decide +kernel

theorem ok_root_1_8_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r suffix1219 = some suffix1252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.l T5_7.l.r ([0, 715, 715, 187, 715, 187, 715, 187, 715, 715, 715, 715, 715, 31, 715, 187, 715, 187, 715, 187, 187, 187, 187, 187, 187, 187, 715, 187, 715, 31, 715, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1252
  | decide +kernel

theorem ok_root_1_8_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l suffix1252 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 1071, 1071, 31, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 31, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_1_8_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r suffix1285 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_10.l.r.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_10.l.r T3_1.l.r T4_8.r.r T5_7.l.r ([0, 187, 1419, 4313564776652348590, 1419, 187, 567, 187, 1419, 1071, 1419, 1071, 1419, 187, 715, 187, 1071, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 1419, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_1_8_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l suffix1318 = some suffix1319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.l ([4582405125238167226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1319
  | decide +kernel

theorem ok_root_1_8_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r suffix1319 = some suffix1320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.l T5_7.l.r ([4609171297287550898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1320
  | decide +kernel

theorem ok_root_1_8_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l suffix1320 = some suffix1321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1321
  | decide +kernel

theorem ok_root_1_8_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r suffix1321 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.l T4_8.r.r T5_7.l.r ([4195332948368562410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_1_8_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l suffix1322 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_1_8_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r suffix1350 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.l T5_7.l.r ([0, 187, 4608740323349763634, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 4608353557535118610, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_1_8_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l suffix1383 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.l ([0, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_1_8_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r suffix1399 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.l.v).add T3_1.l.r.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.l T3_1.l.r T4_8.r.r T5_7.l.r ([0, 187, 187, 5, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_1_8_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l suffix1428 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.l ([4609030847285483274] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_1_8_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r suffix1429 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.l T5_7.l.r ([4608705052843284514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_1_8_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l suffix1430 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.l ([4465487439082821778] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_1_8_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r suffix1431 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_10.l.r.v).add T3_1.l.l.v).add T4_8.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_10.l.r T3_1.l.l T4_8.r.r T5_7.l.r ([4483255225133570434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
