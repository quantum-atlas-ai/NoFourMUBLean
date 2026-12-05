import MUB6Joint.FirstArithmetic.Parts.Slab11_07.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_3 : run_root_10 T4_3 suffix2675 = some suffix2984 := by
  have h12 : allH [] run_root_10_3 suffix2984 = some suffix2984 := rfl
  have h11 := prepend (f := run_root_10_3) ok_root_10_3_11 h12
  have h10 := prepend (f := run_root_10_3) ok_root_10_3_10 h11
  have h9 := prepend (f := run_root_10_3) ok_root_10_3_9 h10
  have h8 := prepend (f := run_root_10_3) ok_root_10_3_8 h9
  have h7 := prepend (f := run_root_10_3) ok_root_10_3_7 h8
  have h6 := prepend (f := run_root_10_3) ok_root_10_3_6 h7
  have h5 := prepend (f := run_root_10_3) ok_root_10_3_5 h6
  have h4 := prepend (f := run_root_10_3) ok_root_10_3_4 h5
  have h3 := prepend (f := run_root_10_3) ok_root_10_3_3 h4
  have h2 := prepend (f := run_root_10_3) ok_root_10_3_2 h3
  have h1 := prepend (f := run_root_10_3) ok_root_10_3_1 h2
  have h0 := prepend (f := run_root_10_3) ok_root_10_3_0 h1
  exact h0

noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_7 T3_10 T4_4 v

theorem ok_root_10_4_0 : run_root_10_4 T5_0 suffix2984 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_0 ([0, 2472235921789948790, 0, 3147096954306659786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_1 : run_root_10_4 T5_1 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_2 : run_root_10_4 T5_2 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_3 : run_root_10_4 T5_3 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_4 : run_root_10_4 T5_4 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_5 : run_root_10_4 T5_5 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_6 : run_root_10_4 T5_6 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_7 : run_root_10_4 T5_7 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_8 : run_root_10_4 T5_8 suffix2988 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_4_9 : run_root_10_4 T5_9 suffix2988 = some suffix2989 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_9 ([2216996613438566806] ++ tail) = some tail from by
      intro tail
      rfl) suffix2989
  | decide +kernel

theorem ok_root_10_4_10 : run_root_10_4 T5_10 suffix2989 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_4 T5_10 ([0, 609119966359998470, 878641276017102854, 5, 5, 5, 5, 1, 1775881736106225670, 646023561407885510, 5, 1316962937830633910, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_10_4_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.l T4_4.l T5_11.l suffix3003 = some suffix3004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.l T4_4.l T5_11.l ([276262646804107270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3004
  | decide +kernel

theorem ok_root_10_4_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.l T4_4.l T5_11.r suffix3004 = some suffix3005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.l T4_4.l T5_11.r ([6600634244567230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3005
  | decide +kernel

theorem ok_root_10_4_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.l T4_4.r T5_11.l suffix3005 = some suffix3005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.l T4_4.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3005
  | decide +kernel

theorem ok_root_10_4_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.l T4_4.r T5_11.r suffix3005 = some suffix3005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3005
  | decide +kernel

theorem ok_root_10_4_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.r T4_4.l T5_11.l suffix3005 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.r T4_4.l T5_11.l ([0, 5285695463093246, 13518984737240146, 1, 644709208456245254, 1288037842189586806, 923246393202012278, 5, 5409064229679542, 5, 1226301531313803270, 5, 121737583494427046, 1514105219627970566] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_4_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.r T4_4.l T5_11.r suffix3019 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.r T4_4.l T5_11.r ([0, 5223629150533074, 663334531812254030, 978080644480139782, 6028733638013734, 0, 320132809110082594, 535936172320830610, 572747293513237930, 21, 4669805717665450, 5425741679159226, 671043830522131326, 563555895996535478, 789628058035684450, 1532110728217170030, 644022709549339302, 861285481380947058, 1720795762586546198, 1811759965869392366, 5267940143592730, 6037044550215242, 779833866154709398, 1005914794222060414, 4687569710953810, 5610511289616042, 914335010457112886, 1140662108869804902, 285690723333105170, 1478607925214310406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_10_4_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.r T4_4.r T5_11.l suffix3049 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.l T3_10.r T4_4.r T5_11.l ([2226926415540473862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_10_4_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.r T4_4.r T5_11.r suffix3050 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.l T3_10.r T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_10_4_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.l T4_4.l T5_11.l suffix3050 = some suffix3051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.l T4_4.l T5_11.l ([6459513644741658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3051
  | decide +kernel

theorem ok_root_10_4_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.l T4_4.l T5_11.r suffix3051 = some suffix3051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.l T4_4.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3051
  | decide +kernel

theorem ok_root_10_4_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.l T4_4.r T5_11.l suffix3051 = some suffix3052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.l T4_4.r T5_11.l ([1515524585460592894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3052
  | decide +kernel

theorem ok_root_10_4_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.l T4_4.r T5_11.r suffix3052 = some suffix3052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3052
  | decide +kernel

theorem ok_root_10_4_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.r T4_4.l T5_11.l suffix3052 = some suffix3064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.r T4_4.l T5_11.l ([0, 5, 5, 5931932839318730, 5, 5, 5, 5452614405616898, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3064
  | decide +kernel

theorem ok_root_10_4_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.r T4_4.l T5_11.r suffix3064 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.r T4_4.l T5_11.r ([0, 6397752220112354, 132559436496499070, 6116114001393274, 6854212955310218, 888987684695962382, 13, 21, 583191132070999730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_10_4_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.r T4_4.r T5_11.l suffix3073 = some suffix3074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.l T2_7.r T3_10.r T4_4.r T5_11.l ([1920909694793150966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3074
  | decide +kernel

theorem ok_root_10_4_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.r T4_4.r T5_11.r suffix3074 = some suffix3075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.l T2_7.r T3_10.r T4_4.r T5_11.r ([2254764104000443350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3075
  | decide +kernel

theorem ok_root_10_4_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.l T4_4.l T5_11.l suffix3075 = some suffix3076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.l T4_4.l T5_11.l ([1326269334236913670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3076
  | decide +kernel

theorem ok_root_10_4_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.l T4_4.l T5_11.r suffix3076 = some suffix3077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.l T4_4.l T5_11.r ([1115039999640158214] ++ tail) = some tail from by
      intro tail
      rfl) suffix3077
  | decide +kernel

theorem ok_root_10_4_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.l T4_4.r T5_11.l suffix3077 = some suffix3078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.l T4_4.r T5_11.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3078
  | decide +kernel

theorem ok_root_10_4_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.l T4_4.r T5_11.r suffix3078 = some suffix3078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.l T4_4.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3078
  | decide +kernel

theorem ok_root_10_4_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.r T4_4.l T5_11.l suffix3078 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.r T4_4.l T5_11.l ([0, 1, 1, 1, 1, 1676305883567534086, 1, 861251313852002310, 609449854199345158, 1, 1, 1234566417794199614, 1838980474571927558, 1, 2127381821123817478, 1, 1, 1, 1, 1, 1, 2542404736954109958, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_10_4_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.r T4_4.l T5_11.r suffix3101 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.r T4_4.l T5_11.r ([0, 1298940050085912582, 0, 1, 1, 2379512749288947910, 1658431694944641030, 1776311985867071942, 1, 1856176730770804742, 1929100156022768006, 1, 2649913118282842118, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2379284556972474374, 2470094957996539910, 1, 1, 1857922274365333982, 1, 258758250209386502, 412724388385612390, 1830803703950360582, 0, 870108594042966190, 1123298999200260854, 1, 2037634769866776710, 968484347495174150, 2819, 2216868831269359622, 2262533233309138958, 5435289299751718, 69492111286043834, 1262163151453302790, 1389151676617171390, 4723106228695814, 2819, 1559000521572560902, 1586975757147332918, 1541800045075791878, 1569727065406349534, 1, 1, 2819, 2819, 1, 2749484847983697926, 195004597204905990, 367477397548663390, 1929346609014874118, 1966192850582577158, 2819, 2819, 2867, 2819, 0, 1362789605439751378, 1470691235593602274, 1714667875044243122, 2371437076900684334, 529808452459226826, 1624138666049373158, 529650071245301562, 980902098688710930, 1813157754384909254, 1822781152596661102, 1, 2029902686271107886, 2264788546277610946, 2966545340252332086, 3066332080671003302, 935945911497610610, 2147220121688654366, 999128136006866338, 1670533288881559618, 2480530242650997126, 2661456431483696234, 0, 1, 1, 1, 1, 2298983899069988870, 2469329516979523590, 2559990281267806214, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2965798015172263942, 1, 1, 2534173266950856710, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2885750021184720902, 1, 1, 1498012973151952902, 1444994179478577158, 1, 0, 1, 1, 1, 1, 2819, 2819, 1, 1, 1371367250726862854, 1255772755200458758, 1, 1, 2819, 2819, 1, 2819, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2714020308606156806, 3003899278366187534, 1, 1, 0, 2499275292405739854, 1, 2904695912603324678, 2805396508633994634, 1, 3665926437086458262, 1751897741992318018, 2904704244882477062, 2121192842230740170, 2373244449531631506, 3328051255280627718, 3184041336609363002, 3445251046530716166, 5, 1, 17, 17, 2886804803768644842, 17, 1, 17, 1, 3219235221435949062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_10_4_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.r T4_4.r T5_11.l suffix3285 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.l T3_10.r T4_4.r T5_11.l ([2551572762522152966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_10_4_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.r T4_4.r T5_11.r suffix3286 = some suffix3287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.l T3_10.r T4_4.r T5_11.r ([2813203272354963462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3287
  | decide +kernel

theorem ok_root_10_4_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.l T4_4.l T5_11.l suffix3287 = some suffix3288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.l T4_4.l T5_11.l ([7057815407284230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3288
  | decide +kernel

theorem ok_root_10_4_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.l T4_4.l T5_11.r suffix3288 = some suffix3289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.l T4_4.l T5_11.r ([7506094195847694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3289
  | decide +kernel

theorem ok_root_10_4_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.l T4_4.r T5_11.l suffix3289 = some suffix3290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.l T4_4.r T5_11.l ([2200546837674856454] ++ tail) = some tail from by
      intro tail
      rfl) suffix3290
  | decide +kernel

theorem ok_root_10_4_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.l T4_4.r T5_11.r suffix3290 = some suffix3291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.l.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.l T4_4.r T5_11.r ([2237076470972690438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3291
  | decide +kernel

theorem ok_root_10_4_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.r T4_4.l T5_11.l suffix3291 = some suffix3314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.r T4_4.l T5_11.l ([0, 5, 6248815375684214, 5, 1190932225923559430, 5, 456344826116305646, 5, 1686160835468062822, 6600241838691746, 5, 258704977462031906, 5, 718591594835161094, 1, 1, 1713218574073459078, 1398617511099887646, 5, 2479568296525402118, 1435093891324833982, 1097245285823804594, 2173719078852620782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3314
  | decide +kernel

theorem ok_root_10_4_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.r T4_4.l T5_11.r suffix3314 = some suffix3496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.l.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.r T4_4.l T5_11.r ([0, 6846498934453214, 1060969436463779846, 0, 5896791206876866, 21, 104575645765333398, 285866610834318246, 5470360773949250, 2823, 779939486959137534, 2823, 5984421332809282, 21, 5931905928542634, 21, 5, 6599392047044690, 6231300137874786, 7242134069667570, 906933140180381702, 692078871023525982, 2823, 2819, 2823, 2823, 21, 21, 6398043452568642, 7610959991137818, 6248813714536810, 7154137454701274, 726762713727890802, 2823, 0, 7364515223693898, 863241083069171290, 7803443743787626, 21, 1265059763512779842, 8547426383051306, 945752789848456018, 1499598328295408630, 2049133981638932370, 21, 540428500924287378, 0, 1622714488769269766, 1659551805277544646, 1, 1946670136349782022, 1965523694880231430, 5, 2812393715097567238, 5, 502346414390825686, 5, 5, 673174924566721110, 5, 13, 2217761273405403142, 2317622647991042054, 1, 1, 2532819681446064134, 2677760955456897030, 1, 3164105554241626118, 1371111051768074246, 1282392498788970502, 5, 2624086753537695750, 1929354974542688622, 1876726597985800198, 5, 3029304960416194566, 1922628030429139310, 21, 259671406290137846, 7162555809724274, 7957777912433066, 341469500228499074, 1463164110252439330, 332165776967544838, 2047811830665904134, 2210912647155826694, 0, 6961924918481558, 8566177569440978, 1866956066352418822, 1913288696738652166, 753745098268680198, 2819, 1632862193386676230, 2823, 7049369689053138, 17, 628756907049349598, 549436983603577766, 6891442546825466, 8240685717556002, 1443617974492591014, 2823, 1053041787497779206, 17, 1, 1, 1921730370109403846, 2085165090702124354, 3056425173007687686, 3400083339432747014, 1796240243783495686, 17, 1498162756961966066, 17, 2471291737943282374, 2616589047667205298, 0, 17, 17, 2819, 1197954960937796574, 17, 17, 1905019500593629210, 17, 3202056296455853114, 17, 0, 1, 1, 1, 1, 1, 3218711905374134278, 1, 1, 2236461774817095686, 2399843834573348870, 1, 1, 2713711324616691718, 1224976253177655806, 1, 3493624485379661830, 1, 1, 1, 1, 1, 1, 17, 1, 1, 3362854124255408134, 3764962191307202566, 1, 1, 0, 1, 3638790291950174214, 3436242486027752430, 1, 17, 3012904292179174418, 17, 3882019323293401238, 17, 1, 17, 1, 17, 1, 1228987550672973830, 333185386723407122, 1166429521635944554, 2337268130453123358, 0, 17, 3301134135428179122, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3496
  | decide +kernel

theorem ok_root_10_4_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.r T4_4.r T5_11.l suffix3496 = some suffix3509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.l.v) T1_11.r T2_7.r T3_10.r T4_4.r T5_11.l ([0, 5, 5, 5, 5, 5, 5, 1, 1, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3509
  | decide +kernel

theorem ok_root_10_4_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.r T4_4.r T5_11.r suffix3509 = some suffix3525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.r.v).add T3_10.r.v).add T4_4.r.v).add T5_11.r.v) T1_11.r T2_7.r T3_10.r T4_4.r T5_11.r ([0, 2290548152710025222, 2749950039319654406, 13, 1840627285728686286, 2534216228088574534, 13, 13, 1, 1, 3674484664684855302, 1, 2624715681424683014, 3363665963730530310, 3417893473727734734, 3674088685453152262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3525
  | decide +kernel

theorem ok_root_10_4_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_10.v).add T4_4.v).add T5_11.v) T1_11 T2_7 T3_10 T4_4 T5_11 suffix3002 = some suffix3525 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_7 T3_10 T4_4 T5_11 suffix3003 = some suffix3525
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3075)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3050)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3005)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3005)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3004)
            · exact ok_root_10_4_11_b0
            · exact ok_root_10_4_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3005)
            · exact ok_root_10_4_11_b2
            · exact ok_root_10_4_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3049)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3019)
            · exact ok_root_10_4_11_b4
            · exact ok_root_10_4_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3050)
            · exact ok_root_10_4_11_b6
            · exact ok_root_10_4_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3051)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3051)
            · exact ok_root_10_4_11_b8
            · exact ok_root_10_4_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3052)
            · exact ok_root_10_4_11_b10
            · exact ok_root_10_4_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3073)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3064)
            · exact ok_root_10_4_11_b12
            · exact ok_root_10_4_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3074)
            · exact ok_root_10_4_11_b14
            · exact ok_root_10_4_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3287)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3078)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3077)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3076)
            · exact ok_root_10_4_11_b16
            · exact ok_root_10_4_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3078)
            · exact ok_root_10_4_11_b18
            · exact ok_root_10_4_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3101)
            · exact ok_root_10_4_11_b20
            · exact ok_root_10_4_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3286)
            · exact ok_root_10_4_11_b22
            · exact ok_root_10_4_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3291)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3288)
            · exact ok_root_10_4_11_b24
            · exact ok_root_10_4_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3290)
            · exact ok_root_10_4_11_b26
            · exact ok_root_10_4_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3496)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3314)
            · exact ok_root_10_4_11_b28
            · exact ok_root_10_4_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3509)
            · exact ok_root_10_4_11_b30
            · exact ok_root_10_4_11_b31

theorem ok_root_10_4 : run_root_10 T4_4 suffix2984 = some suffix3525 := by
  have h12 : allH [] run_root_10_4 suffix3525 = some suffix3525 := rfl
  have h11 := prepend (f := run_root_10_4) ok_root_10_4_11 h12
  have h10 := prepend (f := run_root_10_4) ok_root_10_4_10 h11
  have h9 := prepend (f := run_root_10_4) ok_root_10_4_9 h10
  have h8 := prepend (f := run_root_10_4) ok_root_10_4_8 h9
  have h7 := prepend (f := run_root_10_4) ok_root_10_4_7 h8
  have h6 := prepend (f := run_root_10_4) ok_root_10_4_6 h7
  have h5 := prepend (f := run_root_10_4) ok_root_10_4_5 h6
  have h4 := prepend (f := run_root_10_4) ok_root_10_4_4 h5
  have h3 := prepend (f := run_root_10_4) ok_root_10_4_3 h4
  have h2 := prepend (f := run_root_10_4) ok_root_10_4_2 h3
  have h1 := prepend (f := run_root_10_4) ok_root_10_4_1 h2
  have h0 := prepend (f := run_root_10_4) ok_root_10_4_0 h1
  exact h0

theorem ok_root_10_5 : run_root_10 T4_5 suffix3525 = some suffix3534 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([2154350641676251142, 3045038347383731314, 0, 5, 5, 0, 3155388139900047366, 3056467131693215750, 3344995853360877822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3534
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix3534 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 5, 5, 5, 5, 3071462359759706626, 3323820732550477250, 3415540519659148474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix3543 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0, 654599992899530854, 0, 1031762799509894242, 1783838094370271294, 969372442172584446, 1900905003371984026, 1216964851272774134, 1981952148627256482, 1148979822735651614, 17, 2963375711671654642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix3555 = some suffix3555 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3555
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix3555 = some suffix3556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([7391710440082338] ++ tail) = some tail from by
      intro tail
      rfl) suffix3556
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix2672 = some suffix3556 := by
  have h12 : allH [] run_root_10 suffix3556 = some suffix3556 := rfl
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

noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_7.v).add T3_11.v).add v.v) T1_11 T2_7 T3_11 v L5

theorem ok_root_11_0 : run_root_11 T4_0 suffix3556 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_0 ([6723138534173702, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_11_1 : run_root_11 T4_1 suffix3558 = some suffix3558 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3558
  | decide +kernel

theorem ok_root_11_2 : run_root_11 T4_2 suffix3558 = some suffix3560 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3560
  | decide +kernel

noncomputable def run_root_11_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_7.v).add T3_11.v).add T4_3.v).add v.v) T1_11 T2_7 T3_11 T4_3 v

theorem ok_root_11_3_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_3.l T5_0.l suffix3561 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_3.l T5_0.l ([5729640342085574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_11_3_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_3.l T5_0.r suffix3562 = some suffix3562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3562
  | decide +kernel

theorem ok_root_11_3_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_3.r T5_0.l suffix3562 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.l T4_3.r T5_0.l ([0, 6221942697008822, 772035270693731638, 744424660158701566, 1424519804073345022, 6871642400431798, 1, 1114430856888741886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_11_3_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_3.r T5_0.r suffix3570 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.l T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_11_3_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_3.l T5_0.l suffix3570 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_3.l T5_0.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_11_3_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_3.l T5_0.r suffix3571 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_11_3_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_3.r T5_0.l suffix3571 = some suffix3586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.l T3_11.r T4_3.r T5_0.l ([0, 1, 1, 2216924179559231486, 13, 1, 1, 2658122796086988798, 13, 1, 2037448387759943678, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3586
  | decide +kernel

theorem ok_root_11_3_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_3.r T5_0.r suffix3586 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.l T3_11.r T4_3.r T5_0.r ([2776601118389850062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_11_3_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_3.l T5_0.l suffix3587 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_11_3_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_3.l T5_0.r suffix3587 = some suffix3587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3587
  | decide +kernel

theorem ok_root_11_3_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_3.r T5_0.l suffix3587 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.l T4_3.r T5_0.l ([0, 817703248124129278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_11_3_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_3.r T5_0.r suffix3589 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.l T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_11_3_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_3.l T5_0.l suffix3589 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_11_3_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_3.l T5_0.r suffix3589 = some suffix3589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3589
  | decide +kernel

theorem ok_root_11_3_0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_3.r T5_0.l suffix3589 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.l T2_7.r T3_11.r T4_3.r T5_0.l ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_11_3_0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_3.r T5_0.r suffix3592 = some suffix3592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_7.r.v).add T3_11.r.v).add T4_3.r.v).add T5_0.r.v) T1_11.l T2_7.r T3_11.r T4_3.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3592
  | decide +kernel

theorem ok_root_11_3_0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_3.l T5_0.l suffix3592 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_3.l T5_0.l ([1479312315722505806] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_11_3_0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_3.l T5_0.r suffix3593 = some suffix3593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3593
  | decide +kernel

theorem ok_root_11_3_0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_3.r T5_0.l suffix3593 = some suffix3730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.l T4_3.r T5_0.l ([0, 1159838088801819926, 1867184026893163322, 1524286232564105214, 2020367616748560038, 0, 1588022070619413654, 5, 2470955467719842154, 1533424532235231110, 1975647773558578558, 2776645616116423410, 2768535557641345810, 1115346479712575102, 1633664730532945190, 1984769043537599378, 2237344378861394770, 1218427816098881534, 1, 2191529267475521182, 2399420699211996374, 5, 5, 2939756623347849378, 5, 2317772206303616318, 5, 3353907043864943034, 5, 1849820246450379998, 5, 2597641406797322826, 5, 1903696178361409358, 2165252101968502150, 2827, 2832030472047958914, 2669210598276865510, 187482876093144870, 1142658365667679622, 1164481866549010430, 0, 701173720521334782, 1264532297181306526, 1399551771621203518, 1877205933424123118, 1, 1, 1624252099108323326, 1976319794034515710, 1, 953783527697383422, 1463077034610663134, 1, 1, 1354071721695563774, 1616014471648878590, 1426697428337172174, 5, 2192528554770570334, 2354745999232080850, 1579498706188017662, 1850193650361835294, 2827, 2525970389234883902, 1088989105809022974, 1481048203552890606, 1706421252316471030, 2039661129323519342, 1, 1, 2827, 2174927069442482014, 2453490325059018710, 5, 5, 2524868055268334958, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2525593208772107646, 5, 2827, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1678657810545515726, 2426610920517016346, 2264208928936042318, 0, 2057438887415913822, 5, 2715174964046076722, 5, 2183583570860187550, 5, 2827, 2913420951947320342, 1679374055708303198, 5, 2373138886407757126, 2463087613779647598, 1877242159103967230, 2048730385470201718, 2670622429419675606, 2652414457535274454, 5, 5, 5, 2706238673355021830, 5, 3445092268283796378, 5, 5, 2841645317521153062, 5, 2418237063729070078, 5, 3139005882852048270, 5, 3075163579008163126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3730
  | decide +kernel

theorem ok_root_11_3_0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_3.r T5_0.r suffix3730 = some suffix3731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.l.v).add T4_3.r.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.l T4_3.r T5_0.r ([2758984000218340774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3731
  | decide +kernel

theorem ok_root_11_3_0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_0.l suffix3731 = some suffix3732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_0.l ([1493077740056043518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3732
  | decide +kernel

theorem ok_root_11_3_0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_0.r suffix3732 = some suffix3733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.l.v).add T5_0.r.v) T1_11.r T2_7.l T3_11.r T4_3.l T5_0.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3733
  | decide +kernel

theorem ok_root_11_3_0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_0.l suffix3733 = some suffix3893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_7.l.v).add T3_11.r.v).add T4_3.r.v).add T5_0.l.v) T1_11.r T2_7.l T3_11.r T4_3.r T5_0.l ([0, 2172487403423309822, 1, 0, 1838912842180304894, 1, 3234991915586780462, 13, 1, 1, 3526709941704445598, 13, 1, 1, 2604901520722997246, 2669297580248579694, 1, 1, 2919392846410870782, 13, 2551378655272288254, 2615334661332672062, 4105470872314436610, 3538910277217033106, 2748789439052722174, 1, 4329630505987657078, 3754524352277347454, 2827, 1, 3610453144456453958, 3237397774395776390, 1, 1, 3843637689812848638, 3466531470125588054, 3155475378995625982, 1, 1, 3316250830408732670, 3326268970676531102, 1, 1, 0, 1, 1, 2145077223665569790, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2827, 2877400006019522558, 1, 1, 3046853017515905022, 1, 1, 1, 2827, 1, 1, 1, 1, 1, 2948599937929953278, 1, 1, 3226847048307306494, 1, 3065106083342450686, 3029560582350053150, 0, 3173711092144676446, 5, 4439630493926824562, 5, 3443232117541838846, 3399220286841692030, 4609971206833011642, 4322756358970735630, 2804618335319433214, 2759964634759831094, 4169766342045474070, 3521371296262790146, 2966061860506415102, 1, 4610402016786579174, 4079799473025564158, 5, 5, 5, 5, 4061135661363887958, 5, 4610635732305566322, 5, 3318569720810053262, 5, 4323258620083968858, 5, 3389998428104523454, 3476371105600511846, 4610987515049655438, 4368470005533121758, 3700978727979589198, 3316929129337688062, 1, 4312549015625494526, 4079135367780491182, 2876420919491551230, 1, 0, 2399259364571168766, 1, 2827, 3282917975677476334, 1, 1, 3700701838380978038, 3728703505327071230, 1, 1, 2922199511106158590, 2967868319941623806, 1, 1, 3047601161367072558, 1, 2958317063388872614, 5, 4008200245392596374, 3539746634403421342, 2957573862248902254, 1, 3791095330705173766, 3999192599603969614, 2570752554766802758, 2661431022842929150, 3327770029932125726, 3283120688751336990, 1, 1, 3255000124158872902, 3512619413692612358, 3800576381839040510, 1, 1, 3952753609054678838, 3854162094229352278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3893
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_07
