import MUB6Joint.FirstArithmetic.Parts.Slab08_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_11.v).add v.v) T1_8 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2255782880461695698, 1625339852446747678, 99077045096394038, 8916335721680662, 1070621654821772870, 7838159323327494, 7838943943077734, 3173571025090648802, 2670507548401999702, 1079813041519685630] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 5, 0, 5, 0, 3475416971439250606, 3173579160085863426, 2651570024543690462, 1, 1, 0, 3434883126803083046] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_2.v).add v.v) T1_8 T2_11 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix23 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 5, 0, 1688615974615390670, 0, 5, 1017811722032995582, 0, 5, 0, 2570542712776300826, 1733884804996831490, 3363362059562521786, 2670414328818459438, 0, 0, 873696644558874858, 1895653566365549650] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_2.v).add T4_10.v).add v.v) T1_8 T2_11 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix41 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix41 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_2_10_2 : run_root_2_10 T5_2 suffix41 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_2_10_3 : run_root_2_10 T5_3 suffix41 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_2_10_4 : run_root_2_10 T5_4 suffix41 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_4 ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_2_10_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.l T4_10.l T5_5.l suffix44 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.l T4_10.l T5_5.l ([3700746717549829478] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_2_10_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.l T4_10.l T5_5.r suffix45 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.l T4_10.l T5_5.r ([3435060640858926566] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_2_10_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.l T4_10.r T5_5.l suffix46 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.l T4_10.r T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_10_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.l T4_10.r T5_5.r suffix47 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.l T4_10.r T5_5.r ([3308616623276838206] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_10_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.r T4_10.l T5_5.l suffix48 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.r T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_10_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.r T4_10.l T5_5.r suffix48 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.r T4_10.l T5_5.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_2_10_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.r T4_10.r T5_5.l suffix49 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.l T3_2.r T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_2_10_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.r T4_10.r T5_5.r suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.l T3_2.r T4_10.r T5_5.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.l T4_10.l T5_5.l suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.l T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.l T4_10.l T5_5.r suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.l T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.l T4_10.r T5_5.l suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.l T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.l T4_10.r T5_5.r suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.l T4_10.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.r T4_10.l T5_5.l suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.r T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.r T4_10.l T5_5.r suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.r T4_10.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.r T4_10.r T5_5.l suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.l T2_11.r T3_2.r T4_10.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_10_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.r T4_10.r T5_5.r suffix50 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.l T2_11.r T3_2.r T4_10.r T5_5.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_10_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.l T4_10.l T5_5.l suffix51 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.l T4_10.l T5_5.l ([0, 5, 3556908073668845422, 5, 4106338877919207214, 5, 5, 1, 5, 5, 5, 3272350968729050758, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_2_10_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.l T4_10.l T5_5.r suffix64 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.l T4_10.l T5_5.r ([0, 2877225436394298934, 3174383111933370366, 3399828131161316718, 2841645221686578518, 3529965785874112078, 3012104360472374654, 9, 2129170862945869390, 1, 1, 2498374154005257542, 1571595304095268862, 2372070306392932350, 2192264592629231614, 2696589737149341542, 2111359004931973118] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_10_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.l T4_10.r T5_5.l suffix81 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.l T4_10.r T5_5.l ([0, 9, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_2_10_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.l T4_10.r T5_5.r suffix85 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.l T4_10.r T5_5.r ([0, 3466426937346084374, 3110774302021250454, 9, 1, 3056098084826476542, 2552028778521939966, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_2_10_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.r T4_10.l T5_5.l suffix98 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.r T4_10.l T5_5.l ([0, 9, 9, 5, 3798929703952195046, 4437922692586560550, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_10_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.r T4_10.l T5_5.r suffix105 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.r T4_10.l T5_5.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 5, 2868738872131459554, 5, 3201925675682691690, 9, 9, 9, 9, 5, 9, 9, 5, 2084391404322167562, 5, 2309553578508819470, 5, 2687944539263473922, 5, 3075201210005854658, 5, 5, 5, 5, 5, 9, 0, 2571553678155078162, 2877798014411160226, 2526516839833733874, 9, 9, 9, 9, 9, 9, 9, 1652643836691749894, 1247495379713809534, 1841961768448957862, 1445653239089102230, 2418432197045295442, 2013107676615784858, 2787551036305652250, 2328359212076243570, 5, 1841592650688371870, 1418632242636504470, 9, 9, 9, 9, 0, 9, 3408642099452557986, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2930386170447666366, 2696880317179895358, 3691133334294962174, 3227833562691280894, 3745406306446482098, 2235, 4240203559583005618, 2235, 5, 2372612734790409422, 2957583672473034142, 2760053882582212406, 9, 9, 9, 9, 0, 3102564038242380498, 2796459614522903362, 9, 3021278462156819314, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2235, 1706861183850794814, 2687862702203179006, 2156745225398243326, 2235, 2243, 2243, 2243, 2012949037677813326, 1625797326944140950, 2345994854582558534, 1931891863297617814, 9, 9, 9, 9, 3835707323511576626, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3210749295150560730, 2841585577475827258, 3462519401869203074, 3093408473637447378, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 4024717254977398602, 9, 4204332894670981122, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2243, 2239, 2243, 2243, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 2237900698341613014, 9, 2561481919398186462, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_10_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.r T4_10.r T5_5.l suffix310 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.l T3_2.r T4_10.r T5_5.l ([0, 4158618989365141502, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_2_10_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.r T4_10.r T5_5.r suffix313 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.l.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.l T3_2.r T4_10.r T5_5.r ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3528624811185655518, 0, 9, 9, 1, 13, 9, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 1, 1, 1, 1, 3682072031188798386, 3299643805236399074, 3915765986358418510, 3564906981212306550, 1, 1, 1, 1, 9, 9, 9, 9, 3564257397472218886, 3154842977171017318, 3618354391760792514, 0, 9, 9, 9, 9, 9, 21, 9, 9, 9, 9, 9, 9, 9, 4051112736705890466, 3745210605945956546, 9, 3915968665865320834, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3271708526194191354, 9, 2723131698007797134, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_2_10_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.l T4_10.l T5_5.l suffix400 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.l T4_10.l T5_5.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_2_10_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.l T4_10.l T5_5.r suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.l T4_10.l T5_5.r ([2894506280100044294] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_2_10_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.l T4_10.r T5_5.l suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.l T4_10.r T5_5.l ([3565726989467787150] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_2_10_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.l T4_10.r T5_5.r suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.l.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.l T4_10.r T5_5.r ([3029534776572657566] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_2_10_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.r T4_10.l T5_5.l suffix404 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.r T4_10.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_2_10_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.r T4_10.l T5_5.r suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.l.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.r T4_10.l T5_5.r ([2930526675068911134] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_2_10_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.r T4_10.r T5_5.l suffix405 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.l.v) T1_8.r T2_11.r T3_2.r T4_10.r T5_5.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_2_10_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.r T4_10.r T5_5.r suffix406 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_11.r.v).add T3_2.r.v).add T4_10.r.v).add T5_5.r.v) T1_8.r T2_11.r T3_2.r T4_10.r T5_5.r ([0, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_2_10_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_2.v).add T4_10.v).add T5_5.v) T1_8 T2_11 T3_2 T4_10 T5_5 suffix43 = some suffix413 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_11 T3_2 T4_10 T5_5 suffix44 = some suffix413
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix51)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix46)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix45)
            · exact ok_root_2_10_5_b0
            · exact ok_root_2_10_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix47)
            · exact ok_root_2_10_5_b2
            · exact ok_root_2_10_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix49)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix48)
            · exact ok_root_2_10_5_b4
            · exact ok_root_2_10_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix49)
            · exact ok_root_2_10_5_b6
            · exact ok_root_2_10_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
            · exact ok_root_2_10_5_b8
            · exact ok_root_2_10_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
            · exact ok_root_2_10_5_b10
            · exact ok_root_2_10_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
            · exact ok_root_2_10_5_b12
            · exact ok_root_2_10_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix50)
            · exact ok_root_2_10_5_b14
            · exact ok_root_2_10_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix400)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix81)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix64)
            · exact ok_root_2_10_5_b16
            · exact ok_root_2_10_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
            · exact ok_root_2_10_5_b18
            · exact ok_root_2_10_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix310)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix105)
            · exact ok_root_2_10_5_b20
            · exact ok_root_2_10_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
            · exact ok_root_2_10_5_b22
            · exact ok_root_2_10_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix402)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix401)
            · exact ok_root_2_10_5_b24
            · exact ok_root_2_10_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
            · exact ok_root_2_10_5_b26
            · exact ok_root_2_10_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix405)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
            · exact ok_root_2_10_5_b28
            · exact ok_root_2_10_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix406)
            · exact ok_root_2_10_5_b30
            · exact ok_root_2_10_5_b31

theorem ok_root_2_10_6 : run_root_2_10 T5_6 suffix413 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_6 ([0, 9, 9, 9, 0, 567450427040059206, 1399991203879292926, 1526183717463465734, 0, 9, 9, 9, 9, 9, 0, 9, 1089868404738108878, 756601637226548798, 1643812034784307754, 1896013115407575794, 1508703109459823530, 1751898494384126898, 900312513474083578, 0, 2481312828651400154, 2733188479896398850, 9, 9, 9, 9, 9, 9, 9, 9, 1292529558731255598, 945752018166091630, 1697500822338383846, 1436133714612317966, 2247, 1814832851769175142, 2597834501118454770, 2192721194211433654, 1292530533704797878, 1517709763043577846, 1202431066000986110, 2013018847716887614, 1661825633994132702, 2327856872685423686, 2003729262953344222, 1597842269228375026, 0, 9, 9, 9, 9, 9, 9, 9, 2445365124909336314, 2058125496203356154, 2724262391098304386, 2346065163198982250, 9, 9, 9, 9, 9, 9, 9, 9, 1877022427732891570, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2239, 2615964009046395106, 3209915689245378714, 2876838059158067546, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2236945025054619938, 2039099254938430750, 9, 9, 9, 0, 1921789584823990610, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2277765885289299522, 2083865669001419966, 2785881810153774566, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3425736133717481778, 3110712506033043930, 3619047389030627802, 3326585774307842666, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2497880866860341834, 2974796182891535250, 2713842310813317962, 2344952259863186702, 1993768056973503646, 2551853710823738654, 2281778307461467334, 9, 9, 9, 9, 1418506344598551534, 2182559108314705310, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_10_7 : run_root_2_10 T5_7 suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_10_8 : run_root_2_10 T5_8 suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_10_9 : run_root_2_10 T5_9 suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_10_10 : run_root_2_10 T5_10 suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_10_11 : run_root_2_10 T5_11 suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix41 = some suffix597 := by
  have h12 : allH [] run_root_2_10 suffix597 = some suffix597 := rfl
  have h11 := prepend (f := run_root_2_10) ok_root_2_10_11 h12
  have h10 := prepend (f := run_root_2_10) ok_root_2_10_10 h11
  have h9 := prepend (f := run_root_2_10) ok_root_2_10_9 h10
  have h8 := prepend (f := run_root_2_10) ok_root_2_10_8 h9
  have h7 := prepend (f := run_root_2_10) ok_root_2_10_7 h8
  have h6 := prepend (f := run_root_2_10) ok_root_2_10_6 h7
  have h5 := prepend (f := run_root_2_10) ok_root_2_10_5 h6
  have h4 := prepend (f := run_root_2_10) ok_root_2_10_4 h5
  have h3 := prepend (f := run_root_2_10) ok_root_2_10_3 h4
  have h2 := prepend (f := run_root_2_10) ok_root_2_10_2 h3
  have h1 := prepend (f := run_root_2_10) ok_root_2_10_1 h2
  have h0 := prepend (f := run_root_2_10) ok_root_2_10_0 h1
  exact h0

theorem ok_root_2_11 : run_root_2 T4_11 suffix597 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([4216206564045606910, 0, 9, 3416236001475842046, 3055641391685692670, 2966176260836617766, 9, 0, 9, 0, 1, 9, 9, 2200505402934025190, 2407650836695493942, 0, 9, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1409477154641477078, 2776761425625533298, 1417723492797594986] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix23 = some suffix626 := by
  have h12 : allH [] run_root_2 suffix626 = some suffix626 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_3.v).add v.v) T1_8 T2_11 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix626 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix628 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 2031123213166850494, 2128771300133115418, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix632 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 9, 9, 9, 0, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 2966168203479299690, 2624052652236216042, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 2371938802105644962, 2173833023260907594, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3037926429706762314, 2767938918555121762, 3118762284062685618, 2884847593344711074, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2542899494286481586, 2371859319440881938, 5, 9, 9, 2857931677545896042, 5, 9, 9, 9, 9, 9, 9, 9, 9, 2686769319470871762, 2569816183179679250, 0, 0, 9, 9, 9, 9, 9, 9, 5, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 2146539124570069034, 2290478511044270330, 2524867950267553578, 9, 2497732037653600322, 2479954867367892962, 0, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2497898931492919298, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix804 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 2776330863744232098, 9, 0, 9, 2849118146955970834, 2894312472904210402, 3038656204779816738, 0, 9, 9, 9, 0, 9, 5, 9, 5, 0, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3285235260203203046, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 0, 2948452193527531698, 3029587295435036570, 3210086878052357962, 3273119861037963034, 2173545377909308010, 3438357811132626774, 2588041189705078946, 1364586384470412066, 2596890136594667906, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 9, 9, 9, 5, 9, 9, 9, 2723122652808010082, 9, 9, 9, 2840233895435237538, 0, 9, 9, 3074693351215224962, 9, 5, 9, 2768264090528938202, 0, 9, 9, 3191751774334601306, 5, 5, 2993250746829379746, 2939304119345707218, 2078908213515246054, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix626 = some suffix948 := by
  have h12 : allH [] run_root_3 suffix948 = some suffix948 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_4.v).add v.v) T1_8 T2_11 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix948 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix950 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([1543182105942295786] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix951 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([2586134907338107506, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix953 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0, 400777546019462718, 2075075077831052486, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix958 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 2750145049437049590, 0, 9, 9, 9, 3182885458597132082, 9, 3336043107609011994, 3128710639501088282, 3290989459019826978, 9, 3466731111225820954, 9, 9, 2705117540018263538, 2741225261356078882, 9, 9, 9, 2966396515350877898, 9, 2741075933933229698, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 3363297084578994170, 9, 3502812195176671362, 3417384402306197554, 3254908220449221090, 0, 9, 9, 9, 9, 3620107833634883594, 17, 3701199534897399490, 3629379057413744730, 3539350637308963894, 9, 2714405570004441074, 9, 2975456224875563106, 1, 0, 9, 9, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 2966971955068782818, 9, 9, 9, 3129057741577390274, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 576373470551023614, 1233256674222079998, 2075460144294129262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_4.v).add T4_11.v).add v.v) T1_8 T2_11 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix1077 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_11
