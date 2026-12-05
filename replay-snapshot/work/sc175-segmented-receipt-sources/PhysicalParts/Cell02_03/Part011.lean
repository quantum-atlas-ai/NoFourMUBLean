import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_03.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix12064 = some suffix12070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_8 ([0, 2335345111203576274, 3062454576695540546, 4338181364214920126, 3878097183773292106, 3171420147827078546] ++ tail) = some tail from by
      intro tail
      rfl) suffix12070
  | decide +kernel

theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix12070 = some suffix12070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12070
  | decide +kernel

theorem ok_root_3_0_10 : run_root_3_0 T5_10 suffix12070 = some suffix12070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12070
  | decide +kernel

theorem ok_root_3_0_11 : run_root_3_0 T5_11 suffix12070 = some suffix12070 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12070
  | decide +kernel

theorem ok_root_3_0 : run_root_3 T4_0 suffix9877 = some suffix12070 := by
  have h12 : allH [] run_root_3_0 suffix12070 = some suffix12070 := rfl
  have h11 := prepend (f := run_root_3_0) ok_root_3_0_11 h12
  have h10 := prepend (f := run_root_3_0) ok_root_3_0_10 h11
  have h9 := prepend (f := run_root_3_0) ok_root_3_0_9 h10
  have h8 := prepend (f := run_root_3_0) ok_root_3_0_8 h9
  have h7 := prepend (f := run_root_3_0) ok_root_3_0_7 h8
  have h6 := prepend (f := run_root_3_0) ok_root_3_0_6 h7
  have h5 := prepend (f := run_root_3_0) ok_root_3_0_5 h6
  have h4 := prepend (f := run_root_3_0) ok_root_3_0_4 h5
  have h3 := prepend (f := run_root_3_0) ok_root_3_0_3 h4
  have h2 := prepend (f := run_root_3_0) ok_root_3_0_2 h3
  have h1 := prepend (f := run_root_3_0) ok_root_3_0_1 h2
  have h0 := prepend (f := run_root_3_0) ok_root_3_0_0 h1
  exact h0

theorem ok_root_3_1 : run_root_3 T4_1 suffix12070 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 0, 7539323375808198, 916895946929217038, 88278574749973638, 17, 0, 1819459372077997602, 252208247773519502, 0, 0, 3458769820449757194, 2999729097061430850] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix12083 = some suffix12083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12083
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix12083 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([35262308572392550, 0, 845707759560911562] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add v.v) T1_2 T2_3 T3_3 T4_11 v

theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix12086 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix12086 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix12086 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix12086 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_3_11_4 : run_root_3_11 T5_4 suffix12086 = some suffix12086 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12086
  | decide +kernel

theorem ok_root_3_11_5 : run_root_3_11 T5_5 suffix12086 = some suffix12089 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_5 ([0, 8205355207494734, 8055753472543782] ++ tail) = some tail from by
      intro tail
      rfl) suffix12089
  | decide +kernel

theorem ok_root_3_11_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.l suffix12090 = some suffix12091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.l ([305275726967057638] ++ tail) = some tail from by
      intro tail
      rfl) suffix12091
  | decide +kernel

theorem ok_root_3_11_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.r suffix12091 = some suffix12092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_6.r ([899473672000736342] ++ tail) = some tail from by
      intro tail
      rfl) suffix12092
  | decide +kernel

theorem ok_root_3_11_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.l suffix12092 = some suffix12093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.l ([8073250402331934] ++ tail) = some tail from by
      intro tail
      rfl) suffix12093
  | decide +kernel

theorem ok_root_3_11_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.r suffix12093 = some suffix12094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_6.r ([296154015294320054] ++ tail) = some tail from by
      intro tail
      rfl) suffix12094
  | decide +kernel

theorem ok_root_3_11_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.l suffix12094 = some suffix12094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12094
  | decide +kernel

theorem ok_root_3_11_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.r suffix12094 = some suffix12094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12094
  | decide +kernel

theorem ok_root_3_11_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.l suffix12094 = some suffix12094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12094
  | decide +kernel

theorem ok_root_3_11_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.r suffix12094 = some suffix12094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12094
  | decide +kernel

theorem ok_root_3_11_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.l suffix12094 = some suffix12095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.l ([8108426243230910] ++ tail) = some tail from by
      intro tail
      rfl) suffix12095
  | decide +kernel

theorem ok_root_3_11_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.r suffix12095 = some suffix12096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_6.r ([206381029780270238] ++ tail) = some tail from by
      intro tail
      rfl) suffix12096
  | decide +kernel

theorem ok_root_3_11_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.l suffix12096 = some suffix12097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.l ([7993905805462646] ++ tail) = some tail from by
      intro tail
      rfl) suffix12097
  | decide +kernel

theorem ok_root_3_11_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.r suffix12097 = some suffix12111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_6.r ([0, 21, 8099140993723574, 8064351439891582, 8196240951987270, 7993871336721614, 8090542217587910, 21, 8029192669965470, 8152046426008598, 8389343134575498, 21, 8274865445071910, 8116896254405678] ++ tail) = some tail from by
      intro tail
      rfl) suffix12111
  | decide +kernel

theorem ok_root_3_11_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.l suffix12111 = some suffix12111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12111
  | decide +kernel

theorem ok_root_3_11_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.r suffix12111 = some suffix12111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12111
  | decide +kernel

theorem ok_root_3_11_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.l suffix12111 = some suffix12111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12111
  | decide +kernel

theorem ok_root_3_11_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.r suffix12111 = some suffix12112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_6.r ([7941266250386582] ++ tail) = some tail from by
      intro tail
      rfl) suffix12112
  | decide +kernel

theorem ok_root_3_11_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.l suffix12112 = some suffix12113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.l ([863532981940775938] ++ tail) = some tail from by
      intro tail
      rfl) suffix12113
  | decide +kernel

theorem ok_root_3_11_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.r suffix12113 = some suffix12114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_6.r ([1525183826444856090] ++ tail) = some tail from by
      intro tail
      rfl) suffix12114
  | decide +kernel

theorem ok_root_3_11_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.l suffix12114 = some suffix12115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.l ([233147953163300230] ++ tail) = some tail from by
      intro tail
      rfl) suffix12115
  | decide +kernel

theorem ok_root_3_11_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.r suffix12115 = some suffix12126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_6.r ([0, 853796072037510374, 232958914473004246, 782134117502184370, 7743757531803094, 385817444782714174, 457954160708283518, 790930481107110974, 9, 412487632617393710, 1159636509887433878] ++ tail) = some tail from by
      intro tail
      rfl) suffix12126
  | decide +kernel

theorem ok_root_3_11_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.l suffix12126 = some suffix12126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12126
  | decide +kernel

theorem ok_root_3_11_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.r suffix12126 = some suffix12126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12126
  | decide +kernel

theorem ok_root_3_11_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.l suffix12126 = some suffix12126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12126
  | decide +kernel

theorem ok_root_3_11_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.r suffix12126 = some suffix12126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12126
  | decide +kernel

theorem ok_root_3_11_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.l suffix12126 = some suffix12127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.l ([116370979250924662] ++ tail) = some tail from by
      intro tail
      rfl) suffix12127
  | decide +kernel

theorem ok_root_3_11_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.r suffix12127 = some suffix12138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_6.r ([0, 215203871858838474, 800500187934087714, 8301922950810474, 386727290655373674, 737274137578203874, 9, 773632633466927402, 287375849465871026, 1124842906808874938, 386244046704569090] ++ tail) = some tail from by
      intro tail
      rfl) suffix12138
  | decide +kernel

theorem ok_root_3_11_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.l suffix12138 = some suffix12152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.l ([0, 7985384196156590, 7897363454905606, 21, 8055547117349966, 21, 21, 7884546660338982, 7717395533753814, 7985384581672094, 8003019465919646, 7875442130259278, 7967955109850214, 7884323833556166] ++ tail) = some tail from by
      intro tail
      rfl) suffix12152
  | decide +kernel

theorem ok_root_3_11_6_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix12153 = some suffix12154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l ([8029424447130790] ++ tail) = some tail from by
      intro tail
      rfl) suffix12154
  | decide +kernel

theorem ok_root_3_11_6_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix12154 = some suffix12155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r ([350232592763632538] ++ tail) = some tail from by
      intro tail
      rfl) suffix12155
  | decide +kernel

theorem ok_root_3_11_6_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix12155 = some suffix12156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l ([7906176467930422] ++ tail) = some tail from by
      intro tail
      rfl) suffix12156
  | decide +kernel

theorem ok_root_3_11_6_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix12156 = some suffix12157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r ([7958986941574438] ++ tail) = some tail from by
      intro tail
      rfl) suffix12157
  | decide +kernel

theorem ok_root_3_11_6_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix12157 = some suffix12158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l ([8003156251094158] ++ tail) = some tail from by
      intro tail
      rfl) suffix12158
  | decide +kernel

theorem ok_root_3_11_6_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix12158 = some suffix12159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r ([422180338717944730] ++ tail) = some tail from by
      intro tail
      rfl) suffix12159
  | decide +kernel

theorem ok_root_3_11_6_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix12159 = some suffix12160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l ([7915075397119182] ++ tail) = some tail from by
      intro tail
      rfl) suffix12160
  | decide +kernel

theorem ok_root_3_11_6_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix12160 = some suffix12161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r ([7941557746339022] ++ tail) = some tail from by
      intro tail
      rfl) suffix12161
  | decide +kernel

theorem ok_root_3_11_6_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix12161 = some suffix12162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l ([8169835945692174] ++ tail) = some tail from by
      intro tail
      rfl) suffix12162
  | decide +kernel

theorem ok_root_3_11_6_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix12162 = some suffix12163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r ([8477569916787458] ++ tail) = some tail from by
      intro tail
      rfl) suffix12163
  | decide +kernel

theorem ok_root_3_11_6_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix12163 = some suffix12164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l ([8064188717313190] ++ tail) = some tail from by
      intro tail
      rfl) suffix12164
  | decide +kernel

theorem ok_root_3_11_6_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix12164 = some suffix12197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r ([0, 1295, 619, 619, 619, 1295, 1295, 1295, 619, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 8345319988014002, 619, 619, 619, 619, 1295, 619, 619, 619, 1295, 1295, 1295, 619, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12197
  | decide +kernel

theorem ok_root_3_11_6_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix12197 = some suffix12198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l ([8064514514488350] ++ tail) = some tail from by
      intro tail
      rfl) suffix12198
  | decide +kernel

theorem ok_root_3_11_6_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix12198 = some suffix12199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r ([8231657034357642] ++ tail) = some tail from by
      intro tail
      rfl) suffix12199
  | decide +kernel

theorem ok_root_3_11_6_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix12199 = some suffix12200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l ([7994034428103790] ++ tail) = some tail from by
      intro tail
      rfl) suffix12200
  | decide +kernel

theorem ok_root_3_11_6_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix12200 = some suffix12201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r ([8099552874564630] ++ tail) = some tail from by
      intro tail
      rfl) suffix12201
  | decide +kernel

theorem ok_root_3_11_6_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l suffix12201 = some suffix12202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.l ([313953489345293438] ++ tail) = some tail from by
      intro tail
      rfl) suffix12202
  | decide +kernel

theorem ok_root_3_11_6_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r suffix12202 = some suffix12203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_6.r.r ([1088229487431101034] ++ tail) = some tail from by
      intro tail
      rfl) suffix12203
  | decide +kernel

theorem ok_root_3_11_6_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l suffix12203 = some suffix12204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.l ([7585681302179398] ++ tail) = some tail from by
      intro tail
      rfl) suffix12204
  | decide +kernel

theorem ok_root_3_11_6_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r suffix12204 = some suffix12237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_6.r.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 191, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12237
  | decide +kernel

theorem ok_root_3_11_6_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l suffix12237 = some suffix12238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.l ([386019832231693326] ++ tail) = some tail from by
      intro tail
      rfl) suffix12238
  | decide +kernel

theorem ok_root_3_11_6_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r suffix12238 = some suffix12239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_6.r.r ([962207854111967914] ++ tail) = some tail from by
      intro tail
      rfl) suffix12239
  | decide +kernel

theorem ok_root_3_11_6_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l suffix12239 = some suffix12240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.l ([7735171707743590] ++ tail) = some tail from by
      intro tail
      rfl) suffix12240
  | decide +kernel

theorem ok_root_3_11_6_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r suffix12240 = some suffix12241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_6.r.r ([655901622763621362] ++ tail) = some tail from by
      intro tail
      rfl) suffix12241
  | decide +kernel

theorem ok_root_3_11_6_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l suffix12241 = some suffix12274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.l ([0, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 259, 191, 259, 1295, 1295, 1295, 1295, 1295, 259, 259, 259, 259, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12274
  | decide +kernel

theorem ok_root_3_11_6_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r suffix12274 = some suffix12307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_6.r.r ([0, 191, 191, 191, 191, 1295, 1295, 1295, 1295, 191, 191, 191, 191, 1295, 1295, 1295, 1295, 191, 191, 191, 191, 1295, 1295, 1295, 1295, 191, 191, 191, 191, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12307
  | decide +kernel

theorem ok_root_3_11_6_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l suffix12307 = some suffix12340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.l ([0, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 707, 1295, 707, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 259, 259, 1295, 707, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12340
  | decide +kernel

theorem ok_root_3_11_6_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r suffix12340 = some suffix12373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_6.r.r ([0, 619, 191, 619, 619, 1295, 619, 619, 619, 707, 191, 707, 619, 1295, 1295, 1295, 619, 191, 191, 619, 619, 1295, 619, 619, 619, 191, 191, 707, 191, 1295, 1295, 707, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12373
  | decide +kernel

theorem ok_root_3_11_6_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l suffix12373 = some suffix12374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.l ([8012063996480558] ++ tail) = some tail from by
      intro tail
      rfl) suffix12374
  | decide +kernel

theorem ok_root_3_11_6_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r suffix12374 = some suffix12375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_6.r.r ([629310823104354882] ++ tail) = some tail from by
      intro tail
      rfl) suffix12375
  | decide +kernel

theorem ok_root_3_11_6_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l suffix12375 = some suffix12376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.l ([7875621902904518] ++ tail) = some tail from by
      intro tail
      rfl) suffix12376
  | decide +kernel

theorem ok_root_3_11_6_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r suffix12376 = some suffix12409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_6.r.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_6.r.r ([0, 1295, 1295, 1295, 619, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 619, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12409
  | decide +kernel

theorem ok_root_3_11_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.r suffix12152 = some suffix12409 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_11.r T5_6.r suffix12153 = some suffix12409
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12201)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12154)
            · exact ok_root_3_11_6_b27_b0
            · exact ok_root_3_11_6_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
            · exact ok_root_3_11_6_b27_b2
            · exact ok_root_3_11_6_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12158)
            · exact ok_root_3_11_6_b27_b4
            · exact ok_root_3_11_6_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12160)
            · exact ok_root_3_11_6_b27_b6
            · exact ok_root_3_11_6_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12197)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12162)
            · exact ok_root_3_11_6_b27_b8
            · exact ok_root_3_11_6_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12164)
            · exact ok_root_3_11_6_b27_b10
            · exact ok_root_3_11_6_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12198)
            · exact ok_root_3_11_6_b27_b12
            · exact ok_root_3_11_6_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12200)
            · exact ok_root_3_11_6_b27_b14
            · exact ok_root_3_11_6_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12202)
            · exact ok_root_3_11_6_b27_b16
            · exact ok_root_3_11_6_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12204)
            · exact ok_root_3_11_6_b27_b18
            · exact ok_root_3_11_6_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12238)
            · exact ok_root_3_11_6_b27_b20
            · exact ok_root_3_11_6_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12240)
            · exact ok_root_3_11_6_b27_b22
            · exact ok_root_3_11_6_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12274)
            · exact ok_root_3_11_6_b27_b24
            · exact ok_root_3_11_6_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12340)
            · exact ok_root_3_11_6_b27_b26
            · exact ok_root_3_11_6_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12374)
            · exact ok_root_3_11_6_b27_b28
            · exact ok_root_3_11_6_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12376)
            · exact ok_root_3_11_6_b27_b30
            · exact ok_root_3_11_6_b27_b31

theorem ok_root_3_11_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.l suffix12409 = some suffix12409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12409
  | decide +kernel

theorem ok_root_3_11_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.r suffix12409 = some suffix12409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12409
  | decide +kernel

theorem ok_root_3_11_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.l suffix12409 = some suffix12410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.l ([7985444325755958] ++ tail) = some tail from by
      intro tail
      rfl) suffix12410
  | decide +kernel

theorem ok_root_3_11_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.r suffix12410 = some suffix12415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_6.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_6.r ([0, 21, 8029372916067374, 7888875979213958, 250990973888203722] ++ tail) = some tail from by
      intro tail
      rfl) suffix12415
  | decide +kernel

theorem ok_root_3_11_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_6.v) T1_2 T2_3 T3_3 T4_11 T5_6 suffix12089 = some suffix12415 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_11 T5_6 suffix12090 = some suffix12415
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12091)
            · exact ok_root_3_11_6_b0
            · exact ok_root_3_11_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12093)
            · exact ok_root_3_11_6_b2
            · exact ok_root_3_11_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
            · exact ok_root_3_11_6_b4
            · exact ok_root_3_11_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12094)
            · exact ok_root_3_11_6_b6
            · exact ok_root_3_11_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
            · exact ok_root_3_11_6_b8
            · exact ok_root_3_11_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12097)
            · exact ok_root_3_11_6_b10
            · exact ok_root_3_11_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_3_11_6_b12
            · exact ok_root_3_11_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
            · exact ok_root_3_11_6_b14
            · exact ok_root_3_11_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12114)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12113)
            · exact ok_root_3_11_6_b16
            · exact ok_root_3_11_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12115)
            · exact ok_root_3_11_6_b18
            · exact ok_root_3_11_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
            · exact ok_root_3_11_6_b20
            · exact ok_root_3_11_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12126)
            · exact ok_root_3_11_6_b22
            · exact ok_root_3_11_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12127)
            · exact ok_root_3_11_6_b24
            · exact ok_root_3_11_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12152)
            · exact ok_root_3_11_6_b26
            · exact ok_root_3_11_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12409)
            · exact ok_root_3_11_6_b28
            · exact ok_root_3_11_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12410)
            · exact ok_root_3_11_6_b30
            · exact ok_root_3_11_6_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
