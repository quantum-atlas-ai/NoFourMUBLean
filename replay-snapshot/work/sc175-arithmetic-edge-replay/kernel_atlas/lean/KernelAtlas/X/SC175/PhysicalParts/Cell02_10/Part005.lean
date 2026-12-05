import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_10.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_4 : run_root_10 T4_4 suffix5081 = some suffix5081 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5081
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix5081 = some suffix5081 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5081
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix5081 = some suffix5109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 3055551616436735870, 3172751120356278270, 4078581618774646382, 2497494090627685790, 5, 0, 13, 3308122631326689546, 2794879400051084294, 2885259255845481526, 13, 2651525074407483522, 0, 3183143344037829766, 2733390312428816050, 0, 5, 1300693542850534018, 0, 5, 5, 0, 0, 3163699580480597150, 2560332447581495294, 2911735495851371402] ++ tail) = some tail from by
      intro tail
      rfl) suffix5109
  | decide +kernel

noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_10.v).add T4_7.v).add v.v) T1_2 T2_10 T3_10 T4_7 v

theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.l suffix5110 = some suffix5117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.l ([0, 3519123310315760546, 3744250514773928954, 3109049823087284222, 3181134303226040318, 1, 3171670174791127038] ++ tail) = some tail from by
      intro tail
      rfl) suffix5117
  | decide +kernel

theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.r suffix5117 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.l T5_0.r ([0, 3334292428484349950, 3306778644132589566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.l suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.l ([3608588861219164158] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.r suffix5121 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.l T4_7.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.l suffix5121 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.l ([0, 1938397229199450110, 1938468078753177598, 2046114759221051390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.r suffix5125 = some suffix5126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.l T5_0.r ([3654224740073136126] ++ tail) = some tail from by
      intro tail
      rfl) suffix5126
  | decide +kernel

theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.l suffix5126 = some suffix5127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.l ([2163260645306204158] ++ tail) = some tail from by
      intro tail
      rfl) suffix5127
  | decide +kernel

theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.r suffix5127 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.l T3_10.r T4_7.r T5_0.r ([2442748773278482430] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.l suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.r suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.l suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.r suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.l T4_7.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.l suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.r suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.l suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.r suffix5128 = some suffix5128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_10.r T4_7.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5128
  | decide +kernel

theorem ok_root_10_7_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.l suffix5128 = some suffix5255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.l ([0, 13, 3451947548031027690, 3451613296404048626, 3645232895673461546, 2884502791519079830, 3722941980129435634, 3000971867321462782, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 2965919428196888078, 2929380457632075494, 3055507806823084030, 13, 3281101033596209226, 13, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 2677803401925921474, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 2677381189117127870, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 13, 2723103280763611962, 13, 2731785024132123974] ++ tail) = some tail from by
      intro tail
      rfl) suffix5255
  | decide +kernel

theorem ok_root_10_7_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.r suffix5255 = some suffix5460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.l T5_0.r ([0, 3681675109198522802, 3969448087863303018, 4518825668904393674, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 3988642236224274430, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 615, 3181679505758285822, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 4611532843708716702, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 1391, 1391, 615, 1391, 615, 1391, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 1391, 615, 1391, 1515, 615, 1391, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 3443169046901369298, 2831585495871965994, 2930216086150123070, 3435204269439283198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5460
  | decide +kernel

theorem ok_root_10_7_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.l suffix5460 = some suffix5507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.l ([0, 3635847464343419958, 3932953097788513526, 1, 2955532482464018430, 2947008694696783870, 3352560492889467578, 3528165693641022194, 3761842700168920366, 2667784651110084534, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 1, 2541324599445434366, 3388817987999812386, 2650218853352959686, 2704306200658579454, 2541781648423661566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5507
  | decide +kernel

theorem ok_root_10_7_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.r suffix5507 = some suffix5607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.l T4_7.r T5_0.r ([0, 4437167147713175062, 3108664180696453118, 3207875854657081102, 3073136374499676158, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 4257317824151345594, 1391, 615, 615, 615, 615, 615, 615, 615, 615, 615, 4392777655778950034, 4113009318590856702, 9, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 2667443521751306238, 2802719151400283830, 3636533559188069250, 2912585141309407230, 3046756899696406526, 2667909336799719422, 2803105827305819918] ++ tail) = some tail from by
      intro tail
      rfl) suffix5607
  | decide +kernel

theorem ok_root_10_7_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.l suffix5607 = some suffix5678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.l ([0, 1515630267136794622, 1479751613374537558, 1605201148192358398, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 5, 925537292502703854, 5, 1, 1704676232622899198, 917521806645010270, 2002769985784519922, 1042875374272946174, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 836195062638451706, 385509627237768942, 538702653736099262, 1246438794064830046, 1317805593809649662, 1151357735250796542, 727967865130458630] ++ tail) = some tail from by
      intro tail
      rfl) suffix5678
  | decide +kernel

theorem ok_root_10_7_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.r suffix5678 = some suffix5819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.l T5_0.r ([0, 0, 615, 615, 615, 615, 615, 615, 615, 5, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 3807875030189088290, 1132764619643821574, 5, 5, 1758799099475623934, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 5, 615, 615, 615, 615, 615, 615, 0, 615, 1515, 615, 5, 615, 1515, 615, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 5, 763926804388912310, 1016172509864664002, 5, 5, 1165036303859851118, 1444286375556816278, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5819
  | decide +kernel

theorem ok_root_10_7_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.l suffix5819 = some suffix5856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.l ([0, 1, 1694913170228015102, 1, 1172952375297748990, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 1, 1235686865925173246, 304066751950544894, 178072004958650366, 1, 1, 1245405922085208062, 385457112177713142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5856
  | decide +kernel

theorem ok_root_10_7_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.r suffix5856 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_10.r T4_7.r T5_0.r ([0, 1803017582581657598, 1983179618966691838, 970213155164790782, 1163903406713085862, 1857447428279435262, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 35, 35, 35, 615, 35, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 0, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 359, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 615, 1334784083293900798, 1514937327830593534, 430335379862724350, 745622692559855102, 465950837383290878, 745200599842578270, 2335641287523164158, 3016138202890424318, 1416209159968428030, 1587372750225330174, 637694090237976302, 916943818429832710, 1, 727476317783744510] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_10_7_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.l suffix5941 = some suffix5942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.l ([2803956967588826302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5942
  | decide +kernel

theorem ok_root_10_7_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.r suffix5942 = some suffix5943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.l T5_0.r ([3146731915849420286] ++ tail) = some tail from by
      intro tail
      rfl) suffix5943
  | decide +kernel

theorem ok_root_10_7_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.l suffix5943 = some suffix5944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.l ([2524821751085469286] ++ tail) = some tail from by
      intro tail
      rfl) suffix5944
  | decide +kernel

theorem ok_root_10_7_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.r suffix5944 = some suffix5945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.l T4_7.r T5_0.r ([2903582090540781566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5945
  | decide +kernel

theorem ok_root_10_7_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.l suffix5945 = some suffix5946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.l ([1777515515632517118] ++ tail) = some tail from by
      intro tail
      rfl) suffix5946
  | decide +kernel

theorem ok_root_10_7_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.r suffix5946 = some suffix5947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.l T5_0.r ([1984858012002557494] ++ tail) = some tail from by
      intro tail
      rfl) suffix5947
  | decide +kernel

theorem ok_root_10_7_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.l suffix5947 = some suffix5948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.l ([1246047246861787134] ++ tail) = some tail from by
      intro tail
      rfl) suffix5948
  | decide +kernel

theorem ok_root_10_7_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.r suffix5948 = some suffix5949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_10.r T4_7.r T5_0.r ([2547337021136678910] ++ tail) = some tail from by
      intro tail
      rfl) suffix5949
  | decide +kernel

theorem ok_root_10_7_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_10.v).add T4_7.v).add T5_0.v) T1_2 T2_10 T3_10 T4_7 T5_0 suffix5109 = some suffix5949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_10 T4_7 T5_0 suffix5110 = some suffix5949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_10_7_0_b0
            · exact ok_root_10_7_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_10_7_0_b2
            · exact ok_root_10_7_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_10_7_0_b4
            · exact ok_root_10_7_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5127)
            · exact ok_root_10_7_0_b6
            · exact ok_root_10_7_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b8
            · exact ok_root_10_7_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b10
            · exact ok_root_10_7_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b12
            · exact ok_root_10_7_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5128)
            · exact ok_root_10_7_0_b14
            · exact ok_root_10_7_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5255)
            · exact ok_root_10_7_0_b16
            · exact ok_root_10_7_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
            · exact ok_root_10_7_0_b18
            · exact ok_root_10_7_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
            · exact ok_root_10_7_0_b20
            · exact ok_root_10_7_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5856)
            · exact ok_root_10_7_0_b22
            · exact ok_root_10_7_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5945)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5942)
            · exact ok_root_10_7_0_b24
            · exact ok_root_10_7_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5944)
            · exact ok_root_10_7_0_b26
            · exact ok_root_10_7_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5946)
            · exact ok_root_10_7_0_b28
            · exact ok_root_10_7_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5948)
            · exact ok_root_10_7_0_b30
            · exact ok_root_10_7_0_b31

theorem ok_root_10_7_1 : run_root_10_7 T5_1 suffix5949 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_1 ([0, 0, 4591692503777228666, 4611265495017137758, 0, 1515, 4610324960672868902, 1391, 1391, 1391, 359, 359, 1391, 0, 9, 0, 2910221074717372294, 9, 1391, 1391, 359, 359, 359, 359, 615, 1391, 9, 0, 2028902140344278518, 5, 0, 1515, 4231829477673409274, 5, 1391, 359, 359, 1515, 359, 359, 615, 5, 1804522698487896434, 5, 1687507534346198018, 0, 0, 359, 1991646030056542206, 1199747502975696454, 1343502050831081342, 359, 359, 359, 359, 359, 359, 359, 359, 615, 615, 615, 615, 1902977547147664430, 1749142589695643614, 9, 1051920363853716734, 1362712718506810322, 1141552551230438966, 1570009915324375014, 1812588370670313470, 5, 2363022007798864386, 1940126935166230158] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix6023 = some suffix6023 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6023
  | decide +kernel

theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix6023 = some suffix6024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_10 ([1903281023175429494] ++ tail) = some tail from by
      intro tail
      rfl) suffix6024
  | decide +kernel

theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix6024 = some suffix6033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_11 ([0, 3136405303656828198, 2262769669918719998, 2695465956597115966, 2443079659301498198, 1560762045753516030, 1141690142110830590, 1849334979764248574, 1317945751519743998] ++ tail) = some tail from by
      intro tail
      rfl) suffix6033
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix5109 = some suffix6033 := by
  have h12 : allH [] run_root_10_7 suffix6033 = some suffix6033 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

theorem ok_root_10_8 : run_root_10 T4_8 suffix6033 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 2424608678317346814, 2587205921644522742, 817177195403948030, 1150682139031138302, 0, 1993066512719072350, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix6041 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix6041 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix6041 = some suffix6041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6041
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix5077 = some suffix6041 := by
  have h12 : allH [] run_root_10 suffix6041 = some suffix6041 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix6041 = some suffix6059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2857517453087349894, 2992652529709357962, 0, 0, 0, 1115224304473087398, 1489137748894817226, 241482331221663726, 854077832588959198, 5, 5, 710207934843330414, 1165080748147875262, 0, 1453171198073510926, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6059
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_10.v) T1_2 T2_10 L3 L4 L5 suffix0 = some suffix6059 := by
  have h12 : allH [] run_root suffix6059 = some suffix6059 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
