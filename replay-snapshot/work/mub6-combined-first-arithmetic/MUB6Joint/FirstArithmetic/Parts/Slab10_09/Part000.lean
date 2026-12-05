import MUB6Joint.FirstArithmetic.Parts.Slab10_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_9.v).add v.v) T1_10 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1032582163502390830, 123092533369601550, 896344126222499350, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 942153929238060806, 0, 338047486356618998, 0, 950606974842265502, 1, 0, 365288557050167262, 815156728700821078, 4552905474276998, 734092524019719358, 5423778384707238, 4781775615581990, 4535643782414070, 5389379957890238, 761114465154571582, 4659416250211670, 0, 5477873614662530, 0, 0, 671043013999225834, 0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix31 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 17, 0, 878207917910260750, 4606759716633766, 761114928952310746, 0, 4677661262773106, 0, 17, 0, 653029036362951362, 5312616828454202, 1657332130690501066, 716080723980798154, 635015766729034434] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix48 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 2279506024328425478, 0, 0, 4607949663183317762, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add v.v) T1_10 T2_9 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix54 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([0, 2576065493034292530, 0, 2260813931645039510, 1414137476787057802, 986533853083472510, 1954569346012656666, 923245418210637074, 608389899957879750, 1094812723100643774, 302267579110298366, 77536821255762286, 916029430611009542, 952331000826544174, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

noncomputable def run_root_7_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add T4_8.v).add v.v) T1_10 T2_9 T3_7 T4_8 v

theorem ok_root_7_8_0 : run_root_7_8 T5_0 suffix69 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_7_8_1 : run_root_7_8 T5_1 suffix69 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_1 ([0, 17, 17, 2729187708280751930, 17, 17, 3143518676480808386, 3661432401301415818, 2783230448836638242, 0, 17, 17, 17, 17, 17, 17, 3490295323693373066, 17, 3323661824141129482, 3625402981730572298, 17, 17, 3053445958042302370, 17, 2053647884602431226, 1616969829971918682] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_7_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.l suffix96 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.l ([2774224039553467922] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_7_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.r suffix97 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.l T5_2.r ([2576066205990020178] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_7_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.l suffix98 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_7_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.r suffix99 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.l T4_8.r T5_2.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_7_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.l suffix100 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.l ([2305849884591146658] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_7_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.r suffix101 = some suffix102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.l T5_2.r ([1909533873598432634] ++ tail) = some tail from by
      intro tail
      rfl) suffix102
  | decide +kernel

theorem ok_root_7_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.l suffix102 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.l ([2819260104332331010] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_7_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.r suffix103 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_7.r T4_8.r T5_2.r ([2495001695870830490] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_7_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.l suffix104 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_7_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.r suffix105 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.l T5_2.r ([2287835915662148954] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_7_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.l suffix106 = some suffix107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix107
  | decide +kernel

theorem ok_root_7_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.r suffix107 = some suffix107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix107
  | decide +kernel

theorem ok_root_7_8_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.l suffix107 = some suffix108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.l ([1954569345609566010] ++ tail) = some tail from by
      intro tail
      rfl) suffix108
  | decide +kernel

theorem ok_root_7_8_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.r suffix108 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.l T5_2.r ([1513217265337099882] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_7_8_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.l suffix109 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_7_8_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.r suffix110 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_7.r T4_8.r T5_2.r ([2170742599938336882] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_7_8_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.l suffix111 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.l ([2918339159145067430] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_7_8_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.r suffix112 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.l T5_2.r ([2765525348294733830] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_7_8_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.l suffix113 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.l ([4499103661417370294] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_7_8_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.r suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.l T4_8.r T5_2.r ([3458771732627292990] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_7_8_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.l suffix115 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.l ([0, 3179547318981743962, 3161533229869233134, 2873302398509848026, 9, 2711172975183926370, 2621101326460433006, 17, 2927346135036318874, 1828590929091187558, 2594079333206578802, 2413935769228137802, 3242597550732604422, 3242597954711187878, 2828266119053882498, 2639185862121280046, 2990396074553324714, 2927346092288357006, 1540861870112436710, 2440956679840109914, 2125705281785312054] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_7_8_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.r suffix136 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.l T5_2.r ([0, 2936353867168813622, 2197781361462199014, 2423708847520481286, 2819691388477902854, 1829084403653013686, 1839222677796020230] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_7_8_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.l suffix143 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.l ([0, 17, 17, 17, 17, 17, 3071461288793884154, 17, 17, 17, 17, 17, 17, 17, 2801245396925253306, 17, 17, 3449763236351735178, 3472281612588209134, 3670439660786427554, 3706468870214321530, 3188554234860901906, 3107489965805671530, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3544338665187849682, 17, 17, 3215575347084367746, 3269618873434093234, 17, 3413734181634557770, 17, 17, 17, 17, 17, 3170539539780753242, 17, 17, 0, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 3341677403983693242, 17, 17, 3679447023463969962, 3922641953281925830, 3805547941749089602, 4075764503644767134, 3368698537875187050, 3580368519652582166, 3553346294244697642, 3850584763372487714, 3580367685519840602, 3787533783904617398, 3706468603792385522, 3949663533518029954, 3233590359916353106, 3386713460546421866, 3422741707298170642, 3652426096023897466, 3251604938500068890, 3224583727379289274, 17, 3490296182355060282, 2891316770972718810, 0, 17, 3296641021021393870, 17, 17, 2729186862558729818, 9, 17, 2972381916771042754, 17, 3152525772673512578, 17, 17, 2585071622817560322, 2495000081543443866, 17, 2801245044847244962, 3233590136511714426, 3350684190897762854, 3359691080491103570, 3508310332180575118, 2657129088283497850, 2540115268843737838, 2900323678320916066, 2909331487812924514, 3107489303869945122, 3188554535408554774, 3251604646358808050, 3377705882685469786, 2486071449882719834, 2296841586505331722, 2756208434251249442, 1009042509665982010, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3062453071301335026, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3481288407692645890, 3661432873907373194, 17, 3823562632089757010, 3098482242087024418, 2715, 2715, 3472281921674004138, 17, 3535332024027059538, 17, 17, 2972381392227678178, 2715, 17, 2715] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_7_8_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.r suffix332 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.l.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.l T3_7.r T4_8.r T5_2.r ([0, 3431749740036441006, 17, 3089476366285120562, 3413735642190530066, 3179548229447115914, 17, 2711174109053953370, 2648503411415175742, 17, 3197766841233765650, 3643419051615355062, 3913635106121843526, 3062613244585066806, 3643419455391384518, 3305649216708076014, 3625404875667842138, 13, 0, 3508310916832665782, 3670440580383122054, 13, 9, 3062507725828121350, 9, 3314656029567005126, 13, 17, 13, 2315182548741481214, 2091195919739535454, 2819260440291599442, 2658271670158430582, 3297231166824726534, 3823598375541702662, 13, 2315851275149254806, 9, 2828795757566419230, 2559983946046238726, 3224927230609379334, 13, 3643419119915651350, 13, 1991398519213015318, 1830637948695371782, 2567252727644488110, 2253774535978061982, 2262139586376548358, 0, 17, 13, 17, 3422743116675286154, 3243801047952528110, 17, 5, 17, 13, 17, 13, 17, 3072594039212626910, 17, 17, 4039736127583019446, 13, 4273923548442952430, 13, 3472300850575385006, 2920210523595313630, 4003708563762787190, 3019438990697698418, 3868599264144343750, 13, 4138815499156964350, 13, 2013148615686436286, 2659080909688673062, 3706470876125541762, 13, 2793608356508873662] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_7_8_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.l suffix414 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.l ([2513015501709694090] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_7_8_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.r suffix415 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.l T5_2.r ([2260814661688881422] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_7_8_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.l suffix416 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.l ([3373204277613319786] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_7_8_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.r suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.l T4_8.r T5_2.r ([2981390446496605458] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_7_8_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.l suffix418 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.l ([0, 2278827943641453358, 17, 2684151901053031738, 21, 2278827539587036946, 2026626398716999202, 17, 21, 1594281109208004378, 5, 2576065527285519206, 21, 1972582558952486466, 1504208825064805474, 2170741869753783362, 797302442336187890] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_7_8_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.r suffix435 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.l T5_2.r ([0, 2621102047670448942, 1049979380563178094, 1657332080103605282, 1433032966637609318, 13, 21, 1040339295991256458, 13, 2432118255494205446, 941699831942304094, 1042086170858700806, 5145146970157942, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_7_8_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.l suffix449 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.l ([0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2972382336969356674, 17, 17, 2531029015326021546, 0, 17, 17, 17, 17, 17, 2287834472721815170, 17, 17, 17, 17, 17, 17, 17, 2071661733348120418, 17, 17, 2972381323500443066, 3017417740777354206, 17, 3233590685818483994, 2306041891080107810, 2044771974177092962, 2603086046748800986, 653029856290924610, 2810330987467109970, 2819329794389308602, 17, 3089475549047477714, 21, 1810760826714322578, 2431949307968919698, 486396969765804514, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2715, 17, 17, 17, 17, 17, 17, 17, 1351087968872033314, 17, 17, 2693159425982994026, 17, 2116698158552086714, 1675346073682884642, 2359893319475931642] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_7_8_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.r suffix537 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_9.r.v).add T3_7.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.r T2_9.r T3_7.r T4_8.r T5_2.r ([0, 17, 17, 2314857547777361538, 13, 17, 13, 13, 1891519483162888146, 13, 17, 13, 2954368694516519694, 13, 3368699954152916346, 13, 0, 3125504819221312182, 13, 17, 13, 1972618697402037182, 1631758706831245486, 2549044427971110322, 13, 13, 13, 13, 13, 1585274022066992418, 13, 17, 13, 3116559390253740038, 13, 3449764335632740910, 13, 1513770719647232390, 1335330294145220614, 896647333660632326, 13, 13, 13, 13, 13, 761370746541830710, 13, 1657332337122358522, 13, 13, 0, 17, 13, 17, 13, 17, 13, 17, 13, 13, 13, 17, 13, 17, 13, 17, 13, 3724484092913001422, 13, 13, 13, 2715, 13, 3404729777751291818, 13, 13, 13, 13, 13, 1540547729692932458, 13, 17, 13, 13, 13, 13, 743102638889870970, 13, 1828593387777796602, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_7_8_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_7.v).add T4_8.v).add T5_2.v) T1_10 T2_9 T3_7 T4_8 T5_2 suffix95 = some suffix627 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_9 T3_7 T4_8 T5_2 suffix96 = some suffix627
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix104)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix100)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix97)
            · exact ok_root_7_8_2_b0
            · exact ok_root_7_8_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix99)
            · exact ok_root_7_8_2_b2
            · exact ok_root_7_8_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix102)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix101)
            · exact ok_root_7_8_2_b4
            · exact ok_root_7_8_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix103)
            · exact ok_root_7_8_2_b6
            · exact ok_root_7_8_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix107)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix106)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix105)
            · exact ok_root_7_8_2_b8
            · exact ok_root_7_8_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix107)
            · exact ok_root_7_8_2_b10
            · exact ok_root_7_8_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix108)
            · exact ok_root_7_8_2_b12
            · exact ok_root_7_8_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix110)
            · exact ok_root_7_8_2_b14
            · exact ok_root_7_8_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix414)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix115)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix112)
            · exact ok_root_7_8_2_b16
            · exact ok_root_7_8_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
            · exact ok_root_7_8_2_b18
            · exact ok_root_7_8_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix143)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
            · exact ok_root_7_8_2_b20
            · exact ok_root_7_8_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix332)
            · exact ok_root_7_8_2_b22
            · exact ok_root_7_8_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix418)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix416)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix415)
            · exact ok_root_7_8_2_b24
            · exact ok_root_7_8_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix417)
            · exact ok_root_7_8_2_b26
            · exact ok_root_7_8_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix449)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_7_8_2_b28
            · exact ok_root_7_8_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_7_8_2_b30
            · exact ok_root_7_8_2_b31

theorem ok_root_7_8_3 : run_root_7_8 T5_3 suffix627 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_3 ([0, 2009616984283660766, 1396854756119749614, 1909851696864786202, 1983399764805959686, 2550730636214702582, 1068844049007157646, 1758009140376966450] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_7_8_4 : run_root_7_8 T5_4 suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_4 ([1857448972592607790] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_7_8_5 : run_root_7_8 T5_5 suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_5 ([744202244946806722] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_6 : run_root_7_8 T5_6 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_7 : run_root_7_8 T5_7 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_8 : run_root_7_8 T5_8 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_9 : run_root_7_8 T5_9 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_10 : run_root_7_8 T5_10 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8_11 : run_root_7_8 T5_11 suffix637 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix69 = some suffix637 := by
  have h12 : allH [] run_root_7_8 suffix637 = some suffix637 := rfl
  have h11 := prepend (f := run_root_7_8) ok_root_7_8_11 h12
  have h10 := prepend (f := run_root_7_8) ok_root_7_8_10 h11
  have h9 := prepend (f := run_root_7_8) ok_root_7_8_9 h10
  have h8 := prepend (f := run_root_7_8) ok_root_7_8_8 h9
  have h7 := prepend (f := run_root_7_8) ok_root_7_8_7 h8
  have h6 := prepend (f := run_root_7_8) ok_root_7_8_6 h7
  have h5 := prepend (f := run_root_7_8) ok_root_7_8_5 h6
  have h4 := prepend (f := run_root_7_8) ok_root_7_8_4 h5
  have h3 := prepend (f := run_root_7_8) ok_root_7_8_3 h4
  have h2 := prepend (f := run_root_7_8) ok_root_7_8_2 h3
  have h1 := prepend (f := run_root_7_8) ok_root_7_8_1 h2
  have h0 := prepend (f := run_root_7_8) ok_root_7_8_0 h1
  exact h0

theorem ok_root_7_9 : run_root_7 T4_9 suffix637 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 17, 17, 4409029496584939802, 0, 17, 17, 4607416329247943122, 4075762720852240714, 4607547806937639714, 17, 17, 4608304502320155410, 0, 17, 17, 17, 4138814347845969938, 4291937946373342730, 21, 0, 17, 17, 17, 17, 17, 17, 17, 17, 4012713232181069738, 4057749743917606578, 21, 21, 3940655432169105554, 0, 17, 21, 21, 17, 17, 17, 21, 17, 17, 3985692081336575426, 21, 21, 5, 3805548079417911034, 4273923574911931666, 4309951581162334274, 17, 4183850954474472738, 21, 21, 3652425468518655986, 4039736067510920842, 4093778498070006130, 4256454752386160690, 4607364029665217194, 4607488265963641370, 17, 3841577081752709002, 4400022953881111018, 21, 3643418011088071010, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 21, 17, 3832570260965844962, 17, 4571187790846368274, 17, 17, 17, 17, 17, 17, 17, 17, 4345979517951601602, 4445059886498135010, 0, 17, 21, 4336974205607654970, 4057750697106253370, 3796542584731113506, 13, 3689665612616833626, 4607875267305340014, 3298388877709941450, 3742498035308554514, 0, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4057750747185647046, 17, 0, 17, 13, 3296643643695938210, 13, 3415008122547215454, 2585813850726141038, 13, 0, 2848337199940769474, 2271920874292590730, 2622981469185774858] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix779 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix54 = some suffix780 := by
  have h12 : allH [] run_root_7 suffix780 = some suffix780 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_9.v).add T3_8.v).add v.v) T1_10 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix781 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([6368804975467322, 0, 5628889143838362, 0, 1750101453022507206, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_9.v).add T3_8.v).add T4_8.v).add v.v) T1_10 T2_9 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix788 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix788 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([0, 1262059702035259390] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_8_8_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.l suffix791 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_8_8_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.r suffix791 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.l T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.l suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.r suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.l T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.l suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.r suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.l suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.r suffix792 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.l.v).add T3_8.r.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.l T3_8.r T4_8.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_8_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.l suffix792 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.l ([887216723876063354] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_8_8_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.r suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.l.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.l T5_2.r ([121605899988027458] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_8_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.l suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.l.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.l ([1855490419868338586] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_8_8_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.r suffix795 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_9.r.v).add T3_8.l.v).add T4_8.r.v).add T5_2.r.v) T1_10.l T2_9.r T3_8.l T4_8.r T5_2.r ([1261016304410126890] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_09
