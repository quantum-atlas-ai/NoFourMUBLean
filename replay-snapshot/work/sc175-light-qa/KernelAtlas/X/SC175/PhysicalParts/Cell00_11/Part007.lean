import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_11.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix8013 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix438 = some suffix8014 := by
  have h12 : allH [] run_root_8_3 suffix8014 = some suffix8014 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

noncomputable def run_root_8_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_4.v).add v.v) T1_0 T2_11 T3_8 T4_4 v

theorem ok_root_8_4_0 : run_root_8_4 T5_0 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_1 : run_root_8_4 T5_1 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix8014 = some suffix8014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8014
  | decide +kernel

theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix8014 = some suffix8015 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_4 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix8015
  | decide +kernel

theorem ok_root_8_4_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.l suffix8016 = some suffix8017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.l ([4607700222282392030] ++ tail) = some tail from by
      intro tail
      rfl) suffix8017
  | decide +kernel

theorem ok_root_8_4_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.r suffix8017 = some suffix8025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_8.r ([0, 21, 21, 21, 21, 21, 21, 4607717625045435270] ++ tail) = some tail from by
      intro tail
      rfl) suffix8025
  | decide +kernel

theorem ok_root_8_4_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.l suffix8025 = some suffix8025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8025
  | decide +kernel

theorem ok_root_8_4_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.r suffix8025 = some suffix8025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.l T4_4.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8025
  | decide +kernel

theorem ok_root_8_4_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.l suffix8025 = some suffix8026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.l ([4057750911871018706] ++ tail) = some tail from by
      intro tail
      rfl) suffix8026
  | decide +kernel

theorem ok_root_8_4_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.r suffix8026 = some suffix8043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.l T5_8.r ([0, 21, 21, 21, 4093779841430120434, 17, 3850585380274522442, 21, 21, 21, 4291937620541954346, 21, 4499103571972220522, 21, 4003707613338609674, 4075765181547841730, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8043
  | decide +kernel

theorem ok_root_8_4_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.l suffix8043 = some suffix8043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8043
  | decide +kernel

theorem ok_root_8_4_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.r suffix8043 = some suffix8044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.l T3_8.r T4_4.r T5_8.r ([4517117463575340770] ++ tail) = some tail from by
      intro tail
      rfl) suffix8044
  | decide +kernel

theorem ok_root_8_4_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.l suffix8044 = some suffix8044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8044
  | decide +kernel

theorem ok_root_8_4_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.r suffix8044 = some suffix8047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.l T5_8.r ([0, 4607366369357939366, 4607542488044741414] ++ tail) = some tail from by
      intro tail
      rfl) suffix8047
  | decide +kernel

theorem ok_root_8_4_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.l suffix8047 = some suffix8047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8047
  | decide +kernel

theorem ok_root_8_4_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.r suffix8047 = some suffix8047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.l T4_4.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8047
  | decide +kernel

theorem ok_root_8_4_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.l suffix8047 = some suffix8048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.l ([3868599894606202538] ++ tail) = some tail from by
      intro tail
      rfl) suffix8048
  | decide +kernel

theorem ok_root_8_4_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.r suffix8048 = some suffix8064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.l T5_8.r ([0, 3949664962030217242, 3742499182105577794, 3643420204582340962, 4210873517624722882, 4264916884507313778, 4562154279567410338, 3895621423801550802, 3895621500892784794, 4030729330976638634, 4093779759893038914, 4093780253160523210, 4048744651189405354, 3805549628437055410, 3733492240129779874, 3958672092624422722] ++ tail) = some tail from by
      intro tail
      rfl) suffix8064
  | decide +kernel

theorem ok_root_8_4_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.l suffix8064 = some suffix8064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8064
  | decide +kernel

theorem ok_root_8_4_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.r suffix8064 = some suffix8065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.l T2_11.r T3_8.r T4_4.r T5_8.r ([4255909208377419530] ++ tail) = some tail from by
      intro tail
      rfl) suffix8065
  | decide +kernel

theorem ok_root_8_4_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.l suffix8065 = some suffix8066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.l ([3924616546531811334] ++ tail) = some tail from by
      intro tail
      rfl) suffix8066
  | decide +kernel

theorem ok_root_8_4_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.r suffix8066 = some suffix8079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.l T5_8.r ([0, 21, 21, 21, 4068916314342645766, 21, 4608679758378107030, 21, 4321793265778475014, 3592272844424208390, 4032957251351871494, 3952375757793935366, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8079
  | decide +kernel

theorem ok_root_8_4_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.l suffix8079 = some suffix8079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8079
  | decide +kernel

theorem ok_root_8_4_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.r suffix8079 = some suffix8080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.l T4_4.r T5_8.r ([4501234588977029126] ++ tail) = some tail from by
      intro tail
      rfl) suffix8080
  | decide +kernel

theorem ok_root_8_4_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.l suffix8080 = some suffix8081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.l ([4607787419710390878] ++ tail) = some tail from by
      intro tail
      rfl) suffix8081
  | decide +kernel

theorem ok_root_8_4_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.r suffix8081 = some suffix8196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.l T5_8.r ([0, 21, 4608252685095027938, 21, 21, 4607646098608511002, 21, 4607690696698897254, 0, 1099, 683, 1099, 1099, 1099, 1099, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 683, 1099, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 21, 21, 4472081605704345218, 0, 21, 21, 21, 21, 21, 4210872715969853882, 21, 21, 1099, 1099, 1099, 1099, 4084772218029807762, 1099, 1099, 1099, 21, 4607689950442829594, 21, 1099, 4607189079921203298, 4427317541899082050, 21, 21, 1099, 683, 1099, 1099, 1099, 1099, 1099, 1099, 21, 4607558506362914146, 21, 4501470981136179878, 4491822045357307466, 4608758237097984166, 0, 21, 683, 21, 21, 21, 4609003596524380958, 21, 1099, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 21, 3745481969897824742, 21, 4438376606106100166, 3808286074386244454, 21, 4177353017339174918, 683, 1099, 1099, 1099, 683, 1099, 1099, 4492209441770848262, 4608041733758108714, 4608555510957856002, 21, 4608713788732785350] ++ tail) = some tail from by
      intro tail
      rfl) suffix8196
  | decide +kernel

theorem ok_root_8_4_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.l suffix8196 = some suffix8196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8196
  | decide +kernel

theorem ok_root_8_4_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.r suffix8196 = some suffix8197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.l T3_8.r T4_4.r T5_8.r ([4608529113004073814] ++ tail) = some tail from by
      intro tail
      rfl) suffix8197
  | decide +kernel

theorem ok_root_8_4_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.l suffix8197 = some suffix8198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.l ([3735334038800998406] ++ tail) = some tail from by
      intro tail
      rfl) suffix8198
  | decide +kernel

theorem ok_root_8_4_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.r suffix8198 = some suffix8211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.l T5_8.r ([0, 3834782502165499910, 4518155634170740742, 4419494178882482182, 4311513040696692742, 4373988248565010438, 4023266183099445358, 3398609796351643654, 3861715444468383750, 3646087684837986310, 3744973388539514886, 3735527208822845446, 3380375993162682374] ++ tail) = some tail from by
      intro tail
      rfl) suffix8211
  | decide +kernel

theorem ok_root_8_4_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.l suffix8211 = some suffix8211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8211
  | decide +kernel

theorem ok_root_8_4_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.r suffix8211 = some suffix8211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.l.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.l T4_4.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8211
  | decide +kernel

theorem ok_root_8_4_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.l suffix8211 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.l ([4607322050948841718] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_8_4_8_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l suffix8213 = some suffix8214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l ([4607453768544559822] ++ tail) = some tail from by
      intro tail
      rfl) suffix8214
  | decide +kernel

theorem ok_root_8_4_8_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r suffix8214 = some suffix8247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r ([0, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 1099, 683, 1099, 1099, 155, 683, 1099, 1099, 683, 683, 1099, 683, 155, 683, 1099, 683, 155, 155, 1099, 683, 155, 155, 1099, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix8247
  | decide +kernel

theorem ok_root_8_4_8_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l suffix8247 = some suffix8248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8248
  | decide +kernel

theorem ok_root_8_4_8_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r suffix8248 = some suffix8249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r ([4607998687940551078] ++ tail) = some tail from by
      intro tail
      rfl) suffix8249
  | decide +kernel

theorem ok_root_8_4_8_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l suffix8249 = some suffix8250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l ([4255909183864915506] ++ tail) = some tail from by
      intro tail
      rfl) suffix8250
  | decide +kernel

theorem ok_root_8_4_8_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r suffix8250 = some suffix8283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r ([0, 1099, 683, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 683, 1099, 1099, 1099, 375, 1099, 375, 1099, 683, 1099, 1099, 1099, 1099, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099] ++ tail) = some tail from by
      intro tail
      rfl) suffix8283
  | decide +kernel

theorem ok_root_8_4_8_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l suffix8283 = some suffix8284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l ([4544139396799923242] ++ tail) = some tail from by
      intro tail
      rfl) suffix8284
  | decide +kernel

theorem ok_root_8_4_8_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r suffix8284 = some suffix8285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r ([4607312782098826418] ++ tail) = some tail from by
      intro tail
      rfl) suffix8285
  | decide +kernel

theorem ok_root_8_4_8_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l suffix8285 = some suffix8286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l ([4607243284319396438] ++ tail) = some tail from by
      intro tail
      rfl) suffix8286
  | decide +kernel

theorem ok_root_8_4_8_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r suffix8286 = some suffix8317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r ([0, 155, 683, 1099, 1099, 155, 155, 1099, 1099, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099] ++ tail) = some tail from by
      intro tail
      rfl) suffix8317
  | decide +kernel

theorem ok_root_8_4_8_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l suffix8317 = some suffix8317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8317
  | decide +kernel

theorem ok_root_8_4_8_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r suffix8317 = some suffix8318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r ([4607858683856261334] ++ tail) = some tail from by
      intro tail
      rfl) suffix8318
  | decide +kernel

theorem ok_root_8_4_8_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l suffix8318 = some suffix8319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l ([4093779918899193346] ++ tail) = some tail from by
      intro tail
      rfl) suffix8319
  | decide +kernel

theorem ok_root_8_4_8_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r suffix8319 = some suffix8352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r ([0, 155, 155, 1099, 1099, 1099, 375, 1099, 375, 155, 155, 1099, 1099, 783, 1099, 783, 1099, 155, 155, 783, 1099, 155, 155, 783, 783, 155, 155, 783, 155, 155, 155, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8352
  | decide +kernel

theorem ok_root_8_4_8_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l suffix8352 = some suffix8353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l ([4382010157595583494] ++ tail) = some tail from by
      intro tail
      rfl) suffix8353
  | decide +kernel

theorem ok_root_8_4_8_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r suffix8353 = some suffix8354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.l T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r ([4490096642663801938] ++ tail) = some tail from by
      intro tail
      rfl) suffix8354
  | decide +kernel

theorem ok_root_8_4_8_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l suffix8354 = some suffix8355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.l ([4509477387417124870] ++ tail) = some tail from by
      intro tail
      rfl) suffix8355
  | decide +kernel

theorem ok_root_8_4_8_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r suffix8355 = some suffix8388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.l T5_8.r.r ([0, 155, 683, 1099, 683, 155, 155, 1099, 683, 155, 155, 1099, 683, 155, 155, 1099, 683, 1099, 683, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 1099, 155, 155, 1099, 683] ++ tail) = some tail from by
      intro tail
      rfl) suffix8388
  | decide +kernel

theorem ok_root_8_4_8_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l suffix8388 = some suffix8389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.l ([4194533139209191430] ++ tail) = some tail from by
      intro tail
      rfl) suffix8389
  | decide +kernel

theorem ok_root_8_4_8_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r suffix8389 = some suffix8390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.l T4_4.l.r T5_8.r.r ([4140894160107184134] ++ tail) = some tail from by
      intro tail
      rfl) suffix8390
  | decide +kernel

theorem ok_root_8_4_8_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l suffix8390 = some suffix8391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.l ([4607743258852442966] ++ tail) = some tail from by
      intro tail
      rfl) suffix8391
  | decide +kernel

theorem ok_root_8_4_8_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r suffix8391 = some suffix8424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.l T5_8.r.r ([0, 155, 155, 1099, 1099, 1099, 1099, 1099, 1099, 155, 155, 1099, 683, 155, 155, 783, 1099, 155, 155, 1099, 1099, 1099, 1099, 1099, 1099, 155, 155, 1099, 155, 155, 155, 783, 1099] ++ tail) = some tail from by
      intro tail
      rfl) suffix8424
  | decide +kernel

theorem ok_root_8_4_8_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l suffix8424 = some suffix8425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.l ([4608103589295112518] ++ tail) = some tail from by
      intro tail
      rfl) suffix8425
  | decide +kernel

theorem ok_root_8_4_8_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r suffix8425 = some suffix8454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.l T3_8.r.r T4_4.l.r T5_8.r.r ([0, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099, 1099] ++ tail) = some tail from by
      intro tail
      rfl) suffix8454
  | decide +kernel

theorem ok_root_8_4_8_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l suffix8454 = some suffix8455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.l ([4284183708970065926] ++ tail) = some tail from by
      intro tail
      rfl) suffix8455
  | decide +kernel

theorem ok_root_8_4_8_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r suffix8455 = some suffix8488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.l T5_8.r.r ([0, 155, 155, 1099, 1099, 155, 155, 155, 155, 155, 155, 1099, 1099, 155, 155, 155, 155, 155, 155, 1099, 1099, 155, 155, 155, 155, 155, 155, 1099, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix8488
  | decide +kernel

theorem ok_root_8_4_8_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l suffix8488 = some suffix8489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.l ([4041358430100684806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8489
  | decide +kernel

theorem ok_root_8_4_8_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r suffix8489 = some suffix8490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.l T4_4.l.r T5_8.r.r ([3861680388475932678] ++ tail) = some tail from by
      intro tail
      rfl) suffix8490
  | decide +kernel

theorem ok_root_8_4_8_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l suffix8490 = some suffix8491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.l ([4607453631424275078] ++ tail) = some tail from by
      intro tail
      rfl) suffix8491
  | decide +kernel

theorem ok_root_8_4_8_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r suffix8491 = some suffix8524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix8524
  | decide +kernel

theorem ok_root_8_4_8_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l suffix8524 = some suffix8525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.l ([4607901811228614774] ++ tail) = some tail from by
      intro tail
      rfl) suffix8525
  | decide +kernel

theorem ok_root_8_4_8_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r suffix8525 = some suffix8558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_0.r.r T2_11.r.r T3_8.r.r T4_4.l.r T5_8.r.r ([0, 783, 1099, 1099, 1099, 783, 783, 783, 1099, 783, 783, 783, 1099, 783, 783, 783, 783, 783, 783, 1099, 1099, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783] ++ tail) = some tail from by
      intro tail
      rfl) suffix8558
  | decide +kernel

theorem ok_root_8_4_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.l.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.r suffix8212 = some suffix8558 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_11.r T3_8.r T4_4.l T5_8.r suffix8213 = some suffix8558
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8214)
            · exact ok_root_8_4_8_b29_b0
            · exact ok_root_8_4_8_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_8_4_8_b29_b2
            · exact ok_root_8_4_8_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
            · exact ok_root_8_4_8_b29_b4
            · exact ok_root_8_4_8_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_8_4_8_b29_b6
            · exact ok_root_8_4_8_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8286)
            · exact ok_root_8_4_8_b29_b8
            · exact ok_root_8_4_8_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
            · exact ok_root_8_4_8_b29_b10
            · exact ok_root_8_4_8_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
            · exact ok_root_8_4_8_b29_b12
            · exact ok_root_8_4_8_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8353)
            · exact ok_root_8_4_8_b29_b14
            · exact ok_root_8_4_8_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8454)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8355)
            · exact ok_root_8_4_8_b29_b16
            · exact ok_root_8_4_8_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8389)
            · exact ok_root_8_4_8_b29_b18
            · exact ok_root_8_4_8_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8391)
            · exact ok_root_8_4_8_b29_b20
            · exact ok_root_8_4_8_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8425)
            · exact ok_root_8_4_8_b29_b22
            · exact ok_root_8_4_8_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8455)
            · exact ok_root_8_4_8_b29_b24
            · exact ok_root_8_4_8_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8489)
            · exact ok_root_8_4_8_b29_b26
            · exact ok_root_8_4_8_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8491)
            · exact ok_root_8_4_8_b29_b28
            · exact ok_root_8_4_8_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8525)
            · exact ok_root_8_4_8_b29_b30
            · exact ok_root_8_4_8_b29_b31

theorem ok_root_8_4_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.l suffix8558 = some suffix8558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.l.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8558
  | decide +kernel

theorem ok_root_8_4_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.r suffix8558 = some suffix8563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_8.r.v).add T4_4.r.v).add T5_8.r.v) T1_0.r T2_11.r T3_8.r T4_4.r T5_8.r ([0, 21, 4607401068700844718, 4608635151510552630, 4329438937755955206] ++ tail) = some tail from by
      intro tail
      rfl) suffix8563
  | decide +kernel

theorem ok_root_8_4_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_8.v).add T4_4.v).add T5_8.v) T1_0 T2_11 T3_8 T4_4 T5_8 suffix8015 = some suffix8563 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_11 T3_8 T4_4 T5_8 suffix8016 = some suffix8563
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8065)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_8_4_8_b0
            · exact ok_root_8_4_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8025)
            · exact ok_root_8_4_8_b2
            · exact ok_root_8_4_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8026)
            · exact ok_root_8_4_8_b4
            · exact ok_root_8_4_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8043)
            · exact ok_root_8_4_8_b6
            · exact ok_root_8_4_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8044)
            · exact ok_root_8_4_8_b8
            · exact ok_root_8_4_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_8_4_8_b10
            · exact ok_root_8_4_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8048)
            · exact ok_root_8_4_8_b12
            · exact ok_root_8_4_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
            · exact ok_root_8_4_8_b14
            · exact ok_root_8_4_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8066)
            · exact ok_root_8_4_8_b16
            · exact ok_root_8_4_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8079)
            · exact ok_root_8_4_8_b18
            · exact ok_root_8_4_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
            · exact ok_root_8_4_8_b20
            · exact ok_root_8_4_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
            · exact ok_root_8_4_8_b22
            · exact ok_root_8_4_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_8_4_8_b24
            · exact ok_root_8_4_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8211)
            · exact ok_root_8_4_8_b26
            · exact ok_root_8_4_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
            · exact ok_root_8_4_8_b28
            · exact ok_root_8_4_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8558)
            · exact ok_root_8_4_8_b30
            · exact ok_root_8_4_8_b31

theorem ok_root_8_4_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.l suffix8564 = some suffix8584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.l ([0, 21, 9, 21, 21, 21, 21, 9, 0, 21, 21, 21, 683, 683, 683, 683, 683, 21, 4371277152480250334, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8584
  | decide +kernel

theorem ok_root_8_4_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.r suffix8584 = some suffix8585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_8.l.v).add T4_4.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_8.l T4_4.l T5_9.r ([4398500738261322410] ++ tail) = some tail from by
      intro tail
      rfl) suffix8585
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
