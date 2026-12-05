import MUB6Joint.FirstArithmetic.Parts.Slab06_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_7.v).add v.v) T1_6 T2_7 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_0.v).add v.v) T1_6 T2_7 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([0, 0, 8619259053949382, 89534957153697798, 8197458913976926, 8152666817750026, 7985863424443086, 1, 7770341713888402, 8162197073797286, 1769121427046653958, 8126669078635546, 8011457382212606, 0, 1577671641425809526, 1, 7832885085995534, 1613770806747661594, 1795462310620864518, 7330301817233886, 1794942461729906694, 6996199838500370, 1031368293969274826, 375984519095226374, 2341880308442113178, 2382628503152042258] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

noncomputable def run_root_0_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_0.v).add T4_6.v).add v.v) T1_6 T2_7 T3_0 T4_6 v

theorem ok_root_0_6_0 : run_root_0_6 T5_0 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_1 : run_root_0_6 T5_1 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_2 : run_root_0_6 T5_2 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_3 : run_root_0_6 T5_3 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_4 : run_root_0_6 T5_4 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_5 : run_root_0_6 T5_5 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_6 : run_root_0_6 T5_6 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_7 : run_root_0_6 T5_7 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_6_8 : run_root_0_6 T5_8 suffix26 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_6 T5_8 ([342270436613250174] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_0_6_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.l T4_6.l T5_9.l suffix28 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.l T4_6.l T5_9.l ([504401133568001098] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_0_6_9_b1_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.l suffix30 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.l ([117092355921584886] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_6_9_b1_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.r suffix31 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.r ([162128837920448790] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_0_6_9_b1_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.l suffix32 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_0_6_9_b1_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.r suffix33 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.r ([0, 17, 378301826434839270, 17, 17, 17, 17, 17, 17, 18013830098285618, 17, 5, 17, 17, 17, 17, 17, 8592690967999786, 17, 882703090657163570, 17, 639510157542932822, 17, 17, 17, 8416712874870322, 17, 495393762882124146, 17, 225179060250927822, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_0_6_9_b1_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.l suffix65 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.l ([981783380710768830] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_0_6_9_b1_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.r suffix66 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.r ([1427164961215504390] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_0_6_9_b1_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.l suffix67 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_0_6_9_b1_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.r suffix68 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.r ([0, 17, 1, 17, 17, 17, 17, 17, 17, 1769535152001990662, 17, 17, 17, 1, 17, 17, 17, 1193452893389709350, 17, 17, 17, 1, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_0_6_9_b1_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.l suffix92 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.l ([8742210621138074] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_0_6_9_b1_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.r suffix93 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.r ([8707494718866262] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_0_6_9_b1_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.l suffix94 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_0_6_9_b1_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.r suffix95 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.r ([0, 17, 17, 17, 5, 17, 17, 17, 17, 5, 17, 17, 17, 8328700120057562, 17, 207163583997245850, 17, 8935891953222698, 17, 17, 17, 8284676495722322, 17, 17, 17, 8759866829137250, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_0_6_9_b1_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.l suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_0_6_9_b1_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.r suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.r ([864558574677000198] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_0_6_9_b1_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.l suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_0_6_9_b1_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.r suffix126 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.l T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.r ([0, 17, 17, 17, 17, 17, 819654158493221310, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_0_6_9_b1_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.l suffix144 = some suffix145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.l ([8495387952424170] ++ tail) = some tail from by
      intro tail
      rfl) suffix145
  | decide +kernel

theorem ok_root_0_6_9_b1_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.r suffix145 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.l T5_9.r.r ([8381348316120014] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_0_6_9_b1_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.l suffix146 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.l ([162127269989295746] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_0_6_9_b1_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.r suffix147 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.l T4_6.l.r T5_9.r.r ([0, 8442413775177506, 8161239978378970, 17, 135105252185037442, 36026969672123642, 8856294196585318, 17, 1125897023326963682, 8328141707626370, 8073313101924194, 17, 8802478465112666, 8803156098344410, 1611, 17, 1611, 8195968627337186, 7914674466744290, 8714130745313810, 8538157969578746, 8626916762617442, 1611, 387306546731616474, 459363943804447058, 8108102035474466, 7857585518315554, 8556032797960698, 8362562153671330, 8459911103325938, 1611, 126097991523150114, 1611] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_0_6_9_b1_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.l suffix180 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.l ([315250361351348686] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_0_6_9_b1_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.r suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.l T5_9.r.r ([639166813613555718] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_0_6_9_b1_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.l suffix182 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.l ([999796636859532490] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_0_6_9_b1_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.r suffix183 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.l T3_0.l.r T4_6.l.r T5_9.r.r ([0, 17, 990790511296552974, 17, 2967869103300456974, 1, 1, 17, 17, 17, 1611, 17, 1615, 17, 1562518981836869638, 17, 17, 351278676973429810, 306243024708092358, 17, 2391407496987038258, 1089869006710575710, 1490443366577582086, 17, 2238285855127618566, 63048463879546090, 1611, 17, 1611, 801638776436806454, 918732744764461182, 17, 1796933374928692458] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_0_6_9_b1_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.l suffix216 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.l ([8222820494673466] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_0_6_9_b1_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.r suffix217 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.l T5_9.r.r ([8082366717232514] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_0_6_9_b1_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.l suffix218 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.l ([8785237720909730] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_0_6_9_b1_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.r suffix219 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.l.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.l T4_6.l.r T5_9.r.r ([0, 8249036857436114, 8038145683359674, 17, 8617983497964058, 17, 8434089734546930, 17, 369292843754825906, 21, 8020570501138426, 17, 8512584757488114, 17, 8354916131325602, 17, 126098661235771634, 21, 7840053268981834, 8441872407964138, 8266028192123482, 8354443752220506, 8117164274009882, 17, 8775995043391890, 21, 21, 8204609958619682, 21, 8073226599245690, 17, 8617897087658378] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_0_6_9_b1_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.l suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.l ([8873868264129414] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_0_6_9_b1_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.r suffix252 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.l.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.l T5_9.r.r ([8733624990531942] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_0_6_9_b1_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.l suffix253 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.l.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_0_6_9_b1_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.r suffix254 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_0.l.r.v).add T4_6.l.r.v).add T5_9.r.r.v) T1_6.l.r T2_7.l.r T3_0.l.r T4_6.l.r T5_9.r.r ([0, 17, 189150017715118830, 17, 1161926317321643690, 17, 1089869899506061502, 17, 17, 17, 8935680905012282, 17, 17, 17, 774617976995500590, 17, 17, 8838254135363010, 8618652717475034, 17, 621494113239590858, 17, 531423322680111598, 17, 1400616856673060274, 8688797779486322, 8486745547630034, 17, 333263986019911730, 17, 225178650959696694, 17, 1080861506333877866] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_0_6_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.l T4_6.l T5_9.r suffix29 = some suffix287 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_6.l T2_7.l T3_0.l T4_6.l T5_9.r suffix30 = some suffix287
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix144)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix92)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix65)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix32)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix31)
            · exact ok_root_0_6_9_b1_b0
            · exact ok_root_0_6_9_b1_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix33)
            · exact ok_root_0_6_9_b1_b2
            · exact ok_root_0_6_9_b1_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix66)
            · exact ok_root_0_6_9_b1_b4
            · exact ok_root_0_6_9_b1_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix68)
            · exact ok_root_0_6_9_b1_b6
            · exact ok_root_0_6_9_b1_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix94)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix93)
            · exact ok_root_0_6_9_b1_b8
            · exact ok_root_0_6_9_b1_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix95)
            · exact ok_root_0_6_9_b1_b10
            · exact ok_root_0_6_9_b1_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_0_6_9_b1_b12
            · exact ok_root_0_6_9_b1_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_0_6_9_b1_b14
            · exact ok_root_0_6_9_b1_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix216)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix180)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix146)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix145)
            · exact ok_root_0_6_9_b1_b16
            · exact ok_root_0_6_9_b1_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix147)
            · exact ok_root_0_6_9_b1_b18
            · exact ok_root_0_6_9_b1_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
            · exact ok_root_0_6_9_b1_b20
            · exact ok_root_0_6_9_b1_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix183)
            · exact ok_root_0_6_9_b1_b22
            · exact ok_root_0_6_9_b1_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix251)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix217)
            · exact ok_root_0_6_9_b1_b24
            · exact ok_root_0_6_9_b1_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix219)
            · exact ok_root_0_6_9_b1_b26
            · exact ok_root_0_6_9_b1_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix253)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix252)
            · exact ok_root_0_6_9_b1_b28
            · exact ok_root_0_6_9_b1_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix254)
            · exact ok_root_0_6_9_b1_b30
            · exact ok_root_0_6_9_b1_b31

theorem ok_root_0_6_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.l T4_6.r T5_9.l suffix287 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.l T4_6.r T5_9.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_0_6_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.l T4_6.r T5_9.r suffix288 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.l T4_6.r T5_9.r ([0, 17, 1850976726315276274, 17, 17, 17, 1589768248223226074, 17, 17, 1391608881768003898, 2463209518306950090, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2409227894935538306, 17, 17, 17, 17, 17, 17, 1977076059284851418, 17, 17, 17, 17, 17, 17, 17, 17, 1008803295349746210, 2193248755926097062, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1580759695610399458, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_0_6_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.r T4_6.l T5_9.l suffix357 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.r T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_0_6_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.r T4_6.l T5_9.r suffix357 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.r T4_6.l T5_9.r ([0, 2616378440351596550, 2481481866241646814, 1, 2391382618758963206, 1499081756873031686, 2049135778263351766] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_6_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.r T4_6.r T5_9.l suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.l T3_0.r T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_6_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.r T4_6.r T5_9.r suffix364 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.l T3_0.r T4_6.r T5_9.r ([0, 17, 3139005183449924858, 2895811172263962242] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_0_6_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.l T4_6.l T5_9.l suffix368 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.l T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_0_6_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.l T4_6.l T5_9.r suffix368 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.l T4_6.l T5_9.r ([0, 8408418605573458, 252200554540975930, 333266206115340702, 1238488747345847602, 7897708616533714, 8416299979581530, 8355426930844754, 351279217434207882, 8909300523468866] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_0_6_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.l T4_6.r T5_9.l suffix378 = some suffix378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.l T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix378
  | decide +kernel

theorem ok_root_0_6_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.l T4_6.r T5_9.r suffix378 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.l T4_6.r T5_9.r ([0, 17, 17, 585465393830849274, 1562746228458727898] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_0_6_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.r T4_6.l T5_9.l suffix383 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.r T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_0_6_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.r T4_6.l T5_9.r suffix383 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.r T4_6.l T5_9.r ([1697248428300862682] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_0_6_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.r T4_6.r T5_9.l suffix384 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.l T2_7.r T3_0.r T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_0_6_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.r T4_6.r T5_9.r suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.l T2_7.r T3_0.r T4_6.r T5_9.r ([2499297218224531570] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_0_6_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.l T4_6.l T5_9.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.l T4_6.l T5_9.l ([8485664364832386] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_6_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.l T4_6.l T5_9.r suffix386 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.l T4_6.l T5_9.r ([0, 21, 7914734538130874, 8591157275789242, 0, 8028722651228274, 7751774930520210, 8432612877814370, 8212642331470642, 8362870889039714, 8055162679691050, 8968804908444098, 8836636487559818, 21, 7716693436418218, 8309690746137146, 8089805977602770, 8231066798475194, 7949755349116818, 8740432722913722, 8555663657331266, 9, 8178024187217946, 7874653836175386, 13, 13, 21, 7913815414622970, 21, 7795660588001362, 13, 8247731774491314, 8407350015418870, 405320988241733146, 0, 8925725959390570, 8688429469197346, 684543851245234218, 873694700998141994, 711566397736596350, 837667393662972070, 1328558618905912954, 1778918302604289402, 8688411702167098, 8415947893925242, 414328101093738626, 423335128876755098, 414329002576213042, 342271692157358574, 1062846446906935026, 1328558670395254330, 8617682507851442, 8318710253749786, 13, 13, 288227844330803790, 13, 8424374493939506, 8125445080450778, 13, 8898148359883226, 8802692125520854, 13, 882701942523832210, 7716951025739490, 21, 0, 21, 21, 8028456430021250, 21, 7905877778720738, 8582352005687730, 8388872637458954, 21, 21, 21, 8292347349608930, 21, 21, 21, 8142504840956514, 21, 8029297967809682, 8960549428307810, 0, 8521414674687690, 8266534395438674, 171133953001425098, 63047510664825066, 144113188008547562, 8952740582888270, 17, 936745820473886426, 21, 8187455314962154, 8960609155098882, 8811135929608466, 8715323321799874, 17, 612486922038544234, 21, 8028851089786706, 8810740952115578, 8617184241035706, 8521431771149626, 486385694704265282, 468371158890113042, 21, 8459197996263842, 8372035527931426, 144112329165850738, 7637348433364730, 8036686061865130, 7874705514882242, 8625118082123546, 7786426567747890, 8124586288507010] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_0_6_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.l T4_6.r T5_9.l suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.l T4_6.r T5_9.l ([963765989271636426] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_0_6_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.l T4_6.r T5_9.r suffix505 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.l T4_6.r T5_9.r ([0, 13, 810643705644362442, 13, 13, 1958700806825847090, 13, 198154859996728034, 270212248261643178, 13, 1053838479230093850, 1382600822740896410, 13, 13, 13, 13, 1201717837428124506, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_6_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.r T4_6.l T5_9.l suffix523 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.r T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_0_6_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.r T4_6.l T5_9.r suffix523 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.r T4_6.l T5_9.r ([0, 1399799602926899206, 1959062558458736950, 566968386793754630, 1373595078650917734, 1409402389827097518, 495268954407695834] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_0_6_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.r T4_6.r T5_9.l suffix530 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.l T3_0.r T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_0_6_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.r T4_6.r T5_9.r suffix530 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.l T3_0.r T4_6.r T5_9.r ([0, 2895291198890108722, 13, 2607465442250139778, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_0_6_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.l T4_6.l T5_9.l suffix537 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.l T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_0_6_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.l T4_6.l T5_9.r suffix537 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.l T4_6.l T5_9.r ([0, 7932137175042314, 7822718295197274, 8406979523971130, 7874455571974474] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_0_6_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.l T4_6.r T5_9.l suffix542 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.l T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_0_6_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.l T4_6.r T5_9.r suffix542 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.l.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.l T4_6.r T5_9.r ([0, 8740295325436906, 837665937282067362, 2300816047858371790, 62914061727968630] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_0_6_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.r T4_6.l T5_9.l suffix547 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.r T4_6.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_0_6_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.r T4_6.l T5_9.r suffix547 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.l.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.r T4_6.l T5_9.r ([0, 756602513057658314] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_0_6_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.r T4_6.r T5_9.l suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.l.v) T1_6.r T2_7.r T3_0.r T4_6.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_0_6_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.r T4_6.r T5_9.r suffix549 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_0.r.v).add T4_6.r.v).add T5_9.r.v) T1_6.r T2_7.r T3_0.r T4_6.r T5_9.r ([1445291146908203778] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_0_6_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_0.v).add T4_6.v).add T5_9.v) T1_6 T2_7 T3_0 T4_6 T5_9 suffix27 = some suffix550 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_7 T3_0 T4_6 T5_9 suffix28 = some suffix550
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix368)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix287)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix29)
            · exact ok_root_0_6_9_b0
            · exact ok_root_0_6_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix288)
            · exact ok_root_0_6_9_b2
            · exact ok_root_0_6_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix357)
            · exact ok_root_0_6_9_b4
            · exact ok_root_0_6_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
            · exact ok_root_0_6_9_b6
            · exact ok_root_0_6_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix383)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix378)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix368)
            · exact ok_root_0_6_9_b8
            · exact ok_root_0_6_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix378)
            · exact ok_root_0_6_9_b10
            · exact ok_root_0_6_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix383)
            · exact ok_root_0_6_9_b12
            · exact ok_root_0_6_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix384)
            · exact ok_root_0_6_9_b14
            · exact ok_root_0_6_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix504)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_6_9_b16
            · exact ok_root_0_6_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix505)
            · exact ok_root_0_6_9_b18
            · exact ok_root_0_6_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix523)
            · exact ok_root_0_6_9_b20
            · exact ok_root_0_6_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix530)
            · exact ok_root_0_6_9_b22
            · exact ok_root_0_6_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix542)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_0_6_9_b24
            · exact ok_root_0_6_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix542)
            · exact ok_root_0_6_9_b26
            · exact ok_root_0_6_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
            · exact ok_root_0_6_9_b28
            · exact ok_root_0_6_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_0_6_9_b30
            · exact ok_root_0_6_9_b31


end MUB6Joint.Seed0Native.Slab06_07
