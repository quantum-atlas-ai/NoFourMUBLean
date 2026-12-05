import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Part006

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_2_10 : run_root_9_2 T5_10 suffix6125 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_10 ([0, 6810154295823398] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_2_11 : run_root_9_2 T5_11 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix5391 = some suffix6127 := by
  have h12 : allH [] run_root_9_2 suffix6127 = some suffix6127 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_3.v).add v.v) T1_0 T2_11 T3_9 T4_3 v

theorem ok_root_9_3_0 : run_root_9_3 T5_0 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix6127 = some suffix6127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6127
  | decide +kernel

theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix6127 = some suffix6134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_8 ([0, 0, 3907112576444576938, 0, 3408273411048329222, 3138092359902906018, 2777378432036448266] ++ tail) = some tail from by
      intro tail
      rfl) suffix6134
  | decide +kernel

theorem ok_root_9_3_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.l suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.r suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.l suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.r suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.l suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.r suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.l suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.r suffix6135 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_3_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.l suffix6135 = some suffix6144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.l ([0, 4122431441750857762, 4230138685980367402, 2921298662958380914, 2390119299885644194, 3798884683395675738, 3307859287820204314, 9, 3245539530977864482] ++ tail) = some tail from by
      intro tail
      rfl) suffix6144
  | decide +kernel

theorem ok_root_9_3_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.r suffix6144 = some suffix6147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.l T5_9.r ([0, 2443237987945495370, 2831409571869826470] ++ tail) = some tail from by
      intro tail
      rfl) suffix6147
  | decide +kernel

theorem ok_root_9_3_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.l suffix6147 = some suffix6147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6147
  | decide +kernel

theorem ok_root_9_3_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.r suffix6147 = some suffix6147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6147
  | decide +kernel

theorem ok_root_9_3_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.l suffix6147 = some suffix6148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6148
  | decide +kernel

theorem ok_root_9_3_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.r suffix6148 = some suffix6149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.l T5_9.r ([2616191268650643038] ++ tail) = some tail from by
      intro tail
      rfl) suffix6149
  | decide +kernel

theorem ok_root_9_3_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.l suffix6149 = some suffix6149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6149
  | decide +kernel

theorem ok_root_9_3_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.r suffix6149 = some suffix6149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6149
  | decide +kernel

theorem ok_root_9_3_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.l suffix6149 = some suffix6150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.l ([342271012390320698] ++ tail) = some tail from by
      intro tail
      rfl) suffix6150
  | decide +kernel

theorem ok_root_9_3_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.r suffix6150 = some suffix6151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.l T5_9.r ([8836780785355790] ++ tail) = some tail from by
      intro tail
      rfl) suffix6151
  | decide +kernel

theorem ok_root_9_3_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.l suffix6151 = some suffix6151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6151
  | decide +kernel

theorem ok_root_9_3_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.r suffix6151 = some suffix6151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6151
  | decide +kernel

theorem ok_root_9_3_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.l suffix6151 = some suffix6151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6151
  | decide +kernel

theorem ok_root_9_3_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.r suffix6151 = some suffix6152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.l T5_9.r ([900716765382765686] ++ tail) = some tail from by
      intro tail
      rfl) suffix6152
  | decide +kernel

theorem ok_root_9_3_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.l suffix6152 = some suffix6152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6152
  | decide +kernel

theorem ok_root_9_3_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.r suffix6152 = some suffix6152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6152
  | decide +kernel

theorem ok_root_9_3_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.l suffix6152 = some suffix6299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.l ([0, 1598775350882170042, 657522149123881026, 9, 1427638084130466530, 0, 2796573118624166254, 2345940365749514966, 9, 2850774574318466538, 3300387093406019774, 2804656754472776294, 5, 3746560277944120570, 3584579589285492090, 3237626342563779826, 1202457533709226358, 2067149112036164650, 1688846541716993226, 1958666846252535814, 1418340062210134022, 1950054281813815326, 2382401060173898558, 1941047992051119078, 2328356890241921894, 0, 5, 5, 2400414259696309970, 1904763162985109474, 2345056350398051286, 1894581849850639642, 5, 2985240045050058458, 27, 2877100878210610658, 2552674579582826170, 711564925536662102, 5, 1265507962264368514, 819651384708413018, 5, 900302685276729662, 440776996365005534, 1625548783896801718, 5, 19, 27, 1986083052533961754, 1688616770378978626, 2408744109745428058, 0, 9, 9, 3475922461498165554, 9, 9, 17, 2148213973498365842, 9, 2832761279748368114, 2490487459178366882, 2697652325231298090, 9, 9, 17, 0, 9, 2499353057094970050, 9, 3327382447790311970, 3075356206402710394, 3327751111140386850, 2967252035129239730, 9, 9, 9, 9, 1787925814565161018, 1391608854347368682, 2130198798149658346, 1841968259007350650, 9, 1950055546625215274, 9, 31, 31, 2409421708792211138, 2085162295363495794, 2670569991318465346, 2301336115562179622, 2823753183013366042, 2553536990857734578, 2589354286981425370, 8925322081568522, 630501294936934762, 900717900307751214, 0, 99075990930960926, 21, 567450514672665770, 21, 8863287071977678, 8476241798943486, 522414475726119918, 36025497237267666, 1238486159222403974, 918730405500253258, 21, 21, 8978168482980726, 21, 21, 0, 17, 17, 17, 1490688781074916914, 17, 17, 17, 0, 1017810674289821426, 666529757552600978, 17, 17, 1152918757121632650, 17, 1107882632611563226, 693551269601912722, 1625795906918483394, 1328558159923119722, 1643811219416131930, 1292530268344355322, 17, 1751896747587848282, 17, 17, 17, 468371829776532938, 108083713776191090, 17, 17, 17, 621494242440284282, 17, 1706860408127907786] ++ tail) = some tail from by
      intro tail
      rfl) suffix6299
  | decide +kernel

theorem ok_root_9_3_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.r suffix6299 = some suffix6371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.l T5_9.r ([0, 8932850681764562, 873694802362412070, 0, 1490238483694360770, 5, 5, 1939916749465385210, 1552563201440512426, 5, 5, 387305623214380874, 8378458295981146, 5, 288138024191530794, 53757329806809170, 1418242463280371266, 5, 557342451177626546, 13, 0, 2022111847803575242, 2552815315908946982, 2066285819264298070, 13, 13, 3039037731018714486, 1, 13, 990788298834889114, 21, 1535723338543786010, 1580760197077502906, 1098874303453760090, 612485295009114930, 1778776723378006058, 13, 1868990285390671086, 1418630073948253590, 2238284811043482186, 1923032657028369106, 972271750465645886, 2156683267882314226, 21, 8476090799122602, 21, 0, 21, 21, 21, 21, 21, 17, 279219898010691682, 21, 1035824021145044754, 756600707010455490, 927738509817301658, 567450359524322098, 1472673416290207978, 1193450093582494066, 21, 21, 21, 21, 21, 21, 17, 21, 36024947061058574, 1337564878241769826, 1089805145939823202] ++ tail) = some tail from by
      intro tail
      rfl) suffix6371
  | decide +kernel

theorem ok_root_9_3_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.l suffix6371 = some suffix6371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6371
  | decide +kernel

theorem ok_root_9_3_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.r suffix6371 = some suffix6372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_3.r T5_9.r ([2102455355129866594] ++ tail) = some tail from by
      intro tail
      rfl) suffix6372
  | decide +kernel

theorem ok_root_9_3_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.l suffix6372 = some suffix6381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.l ([0, 9, 2499213440591711318, 9, 17, 2031121336483637778, 1571753599528405802, 17, 2112185897763814510] ++ tail) = some tail from by
      intro tail
      rfl) suffix6381
  | decide +kernel

theorem ok_root_9_3_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.r suffix6381 = some suffix6392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.l T5_9.r ([0, 1995091014718262750, 1517708930914758262, 2409395019625597890, 882702719249066914, 1175436360364248058, 837666023667149966, 1697853191449537202, 1445651363527461698, 1778919070583717046, 2067148781204695994] ++ tail) = some tail from by
      intro tail
      rfl) suffix6392
  | decide +kernel

theorem ok_root_9_3_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.l suffix6392 = some suffix6392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6392
  | decide +kernel

theorem ok_root_9_3_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.r suffix6392 = some suffix6393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_3.r T5_9.r ([2012752798052911866] ++ tail) = some tail from by
      intro tail
      rfl) suffix6393
  | decide +kernel

theorem ok_root_9_3_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_3.v).add T5_9.v) T1_0 T2_11 T3_9 T4_3 T5_9 suffix6134 = some suffix6393 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_11 T3_9 T4_3 T5_9 suffix6135 = some suffix6393
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6149)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
            · exact ok_root_9_3_9_b0
            · exact ok_root_9_3_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
            · exact ok_root_9_3_9_b2
            · exact ok_root_9_3_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
            · exact ok_root_9_3_9_b4
            · exact ok_root_9_3_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6135)
            · exact ok_root_9_3_9_b6
            · exact ok_root_9_3_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6147)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6147)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6144)
            · exact ok_root_9_3_9_b8
            · exact ok_root_9_3_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6147)
            · exact ok_root_9_3_9_b10
            · exact ok_root_9_3_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6149)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6148)
            · exact ok_root_9_3_9_b12
            · exact ok_root_9_3_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6149)
            · exact ok_root_9_3_9_b14
            · exact ok_root_9_3_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6152)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6151)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6151)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6150)
            · exact ok_root_9_3_9_b16
            · exact ok_root_9_3_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6151)
            · exact ok_root_9_3_9_b18
            · exact ok_root_9_3_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6152)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6151)
            · exact ok_root_9_3_9_b20
            · exact ok_root_9_3_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6152)
            · exact ok_root_9_3_9_b22
            · exact ok_root_9_3_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6372)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6371)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6299)
            · exact ok_root_9_3_9_b24
            · exact ok_root_9_3_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6371)
            · exact ok_root_9_3_9_b26
            · exact ok_root_9_3_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6392)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6381)
            · exact ok_root_9_3_9_b28
            · exact ok_root_9_3_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6392)
            · exact ok_root_9_3_9_b30
            · exact ok_root_9_3_9_b31

theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix6393 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_10 ([0, 197441509122436406, 1053838015691754758] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix6127 = some suffix6396 := by
  have h12 : allH [] run_root_9_3 suffix6396 = some suffix6396 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

theorem ok_root_9_4 : run_root_9 T4_4 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix6396 = some suffix6396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6396
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix6396 = some suffix6397 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([1238118932617301206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6397
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix6397 = some suffix6398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([1071837839233543026] ++ tail) = some tail from by
      intro tail
      rfl) suffix6398
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix6398 = some suffix6398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6398
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix5388 = some suffix6398 := by
  have h12 : allH [] run_root_9 suffix6398 = some suffix6398 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix6398 = some suffix6409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1759591227220282374, 2399458641843391274, 2209573061036698386, 2660170492515060378, 0, 2597819155198245810, 0, 0, 9, 2139206731502201998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6409
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix6409 = some suffix6416 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([260433098710265726, 1160506640196259366, 1265262962719166278, 1914027479791619158, 1840853211051372014, 2453624278299798530, 81061513009278934] ++ tail) = some tail from by
      intro tail
      rfl) suffix6416
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_11.v) T1_0 T2_11 L3 L4 L5 suffix0 = some suffix6416 := by
  have h12 : allH [] run_root suffix6416 = some suffix6416 := rfl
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


end MUB6Joint.Seed0Native.Slab00_11
