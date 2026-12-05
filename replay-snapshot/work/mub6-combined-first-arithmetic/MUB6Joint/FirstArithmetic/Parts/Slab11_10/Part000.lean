import MUB6Joint.FirstArithmetic.Parts.Slab11_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_10.v).add v.v) T1_11 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2308033242645212814, 2326206014264266750, 1542738421663092734, 3146696766456700926, 1002834597375434750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 1, 1, 1, 1, 0, 1, 329977431000948734, 6299457225252190, 960055099125420030, 0, 1, 21, 1, 1, 21, 1, 5816299940613758, 1, 1, 1686422144850857846, 691531247774793630, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 286296230569471998, 1722170498220707838, 853389247398572030, 1, 1, 1, 2227549188632072190, 1606588873333010430, 2569611748929138686, 2110789807869206526, 1, 1, 1, 1, 0, 6388011242023898, 0, 7355074495909022, 7214294883315046, 1116378144027549494, 0, 0, 1513320992517345278, 0, 1, 347513856980176678, 1, 1, 0, 1, 1, 1, 0, 2136149919404273662, 1460970719109668862, 2559105774996029438, 2127204689039597254, 1, 1, 1, 1, 2929662328071700478, 2650975601942405118, 5, 1, 2191627160991653886, 1, 5, 3028435379410705446, 1, 2173138460469190654, 5, 0, 5931036082637830, 1307313720489466418, 845987280316476154, 5, 1263851665123974454, 8846266730702294, 0, 1470123492455263682, 1011605389664110710] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_10.v).add T3_2.v).add v.v) T1_11 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix105 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix105 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix105 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix105 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix105 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix105 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_10.v).add T3_2.v).add T4_6.v).add v.v) T1_11 T2_10 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix106 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix106 = some suffix107 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix107
  | decide +kernel

theorem ok_root_2_6_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_6.l T5_2.l suffix108 = some suffix108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix108
  | decide +kernel

theorem ok_root_2_6_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_6.l T5_2.r suffix108 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_6.l T5_2.r ([5903976284863686] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_2_6_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_6.r T5_2.l suffix109 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_6.r T5_2.l ([1405129219556511518] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_2_6_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_6.r T5_2.r suffix110 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_6.r T5_2.r ([0, 644021810855939358, 4801124165766206, 248170651699077118, 5798955987168454, 869201328049180510, 4959092978904526, 842180029952245254, 5012117559999542, 1504209192841403542, 653029164411247546, 1, 5667487003938414, 4836693940055622] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_2_6_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_6.l T5_2.l suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_2_6_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_6.l T5_2.r suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_2_6_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_6.r T5_2.l suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_2_6_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_6.r T5_2.r suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_6.r T5_2.r ([1234206196714113362] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_6.l T5_2.l suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_6.l T5_2.r suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_6.r T5_2.l suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_6.r T5_2.r suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_6.l T5_2.l suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_6.l T5_2.r suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_6.r T5_2.l suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_6.r T5_2.r suffix125 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_6_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_6.l T5_2.l suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_6.l T5_2.l ([1947349979676278782] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_2_6_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_6.l T5_2.r suffix126 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_6.l T5_2.r ([0, 952283783417454590, 7011870623358622, 1361654518843965062, 628086964364508270, 2047449328744849406, 1174432483596754942, 9, 1786329408684604494] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_6_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_6.r T5_2.l suffix135 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_6.r T5_2.l ([0, 1, 1, 2648122766807646094, 1, 2758270617087832062, 3010129226296020990, 3351730317012447230, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_2_6_2_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.l suffix145 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.l ([0, 1, 1, 1, 1, 1, 1, 1, 698707265036017662, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1604849139482341374, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_2_6_2_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.r suffix169 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.r ([0, 1, 42355578028380158, 6687455644274078, 5913878994370398, 21, 5408164202913662, 5993019109928150, 1, 1, 21, 1, 196875813518258174, 1052049414687633406, 295928402879746046, 826368664741597182, 7100612561825790, 592136456474402814, 2879, 1, 1, 1, 1, 21, 1, 205136332155228158] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_2_6_2_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.l suffix195 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.l ([0, 1, 1, 1, 1, 1, 896267506223890430, 17, 1432151710245899822, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2144651341827371006, 1, 2288353620446031870, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_2_6_2_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.r suffix227 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.r ([0, 204115660582572030, 6423521934429614, 473878528481824766, 6018825213726214, 4642973466918886, 5522480276688030, 761115546793733622, 4801253056457886, 1, 6678985850826446, 1, 6441500415307598, 1, 6046070486634038, 365520453586112510, 5650324079554182, 1042711357954265086, 475992914746351614, 1668558277342838782, 827079756200640510, 2879, 2879, 2879, 2879, 1, 493814777522515966, 1, 709846719596724222, 1, 331017194078908414, 2879, 2879] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_2_6_2_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.l suffix260 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.l ([1639940920692416510] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_2_6_2_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.r suffix261 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.r ([0, 5, 5, 464098425974029710, 5144732459957262, 5, 5, 5, 5215366464151542, 5747333206793646, 5, 5, 231445565643161254, 1180882514856640214, 2879, 5, 5, 5, 5, 1, 69615406921572350, 834655494457204734, 87313240848277502, 1316175771336252822, 654195292387458502] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_6_2_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.l suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.l ([2170741335382081318] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_2_6_2_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.r suffix287 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.r ([0, 941259943048805438, 130612298405198682, 1423144888973892354, 860195159419427322, 5, 1004328183505353042, 17, 1432152354533767298, 103740516477632510, 5312055811857830, 644022715475369614, 4705297661685206, 824166888756788558, 130612864246308062, 1243001396995193886, 725087697839307666, 2879, 2879, 2879, 2879, 2044958149391153842, 1630855802782742858, 2350886179403758010, 2879, 996367301327552510, 167929524002021374, 2879, 2879, 1351553859335274014, 626509864620785126, 1630310835223690630, 986296432409205998] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_2_6_2_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.l suffix320 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_2_6_2_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.r suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.r ([69922386927316990] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_2_6_2_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.l suffix322 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_2_6_2_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.r suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.r ([636927425642237950] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_6_2_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_6_2_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.r suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.r ([51371992568725502] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_2_6_2_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.l suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.l ([1757246382091702270] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_2_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.r suffix326 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.r ([365912676966772734] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_2_6_2_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.l suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.l ([2416401519750057982] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_2_6_2_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.r suffix328 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.l T5_2.r.r ([0, 1732844452308684798, 1264944951617753086, 2012111300789284862, 1517348429075951614, 1777410221898616814, 1219469523471052798, 2101598721633898494, 267, 1, 1165523438179381246, 1, 971477708148223998, 1, 1124582400490090494, 13, 13, 13, 2552473057992453822, 2273900431201685358, 2994036403721072446, 2724444682780970702, 1, 1949668093941759998, 2291181210642067406, 1967383729493643262] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_2_6_2_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.l suffix354 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.l ([0, 1, 2696099737623916542, 1, 3137293811174256638, 1, 2893502008590348286, 3509694601557078014, 3451560939674136574, 1, 1, 1, 1, 1, 1, 1, 1, 13, 13, 13, 13, 3537903465259339454, 3637492400959745862, 4105180598373846830, 3934492413822701038, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_2_6_2_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.r suffix387 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_6.r.r T5_2.r.r ([0, 2408454053069631486, 1967760782570037062, 2867631885008879358, 2498851287785962846, 2879, 267, 271, 271, 1, 1381740020780228606, 1, 1678994974152261630, 1813131637326450686, 2879, 2879, 2879, 13, 13, 13, 13, 3435309736623140398, 3138511966534298790, 3727775432315505790, 3485016459695991530, 1, 2238065321347366910, 2841098941788340222, 2607386664833654630, 2597456527008321534, 2300781764451438590, 2993751020868440062, 2769287681015373822] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_2_6_2_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.l suffix420 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.l ([2704183981631643206] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_2_6_2_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.r suffix421 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.l T5_2.r.r ([0, 2019945496095874390, 1560912542689361278, 2289941399613955438, 267, 5, 5, 5, 2109472508833766098, 9, 1200625105075203742, 1767665155852455566, 1236565923984002838, 9, 9, 1623312859812519102, 2587882353224076486, 2372087665671269582, 2921139671858416806, 2777543191277808774, 9, 5, 2902589261430799130, 2785785864879544978, 1930594757405806022, 2371639580322909614, 2110800177712688630, 9, 2245345628897725478] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_6_2_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.l suffix450 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.l ([3306900856966848510] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_2_6_2_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.r suffix451 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_6.r.r T5_2.r.r ([0, 2879, 267, 271, 271, 2829349030968834818, 2879, 3351124344498551314, 2879, 1938555590958321462, 2879, 2879, 2879, 2163243351895383262, 1758086665818365126, 2432918395586673990, 2879, 3484053989936049294, 267, 4411645275394403390, 267, 3343748304708311698, 267, 4077456434012838370, 267, 2641811405701221878, 267, 3074059938027441806, 267, 2677321671319039022, 2497450365107866626, 3019357636818455606, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_2_6_2_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.l suffix484 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_2_6_2_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.r suffix485 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.l T5_2.r.r ([1291171236904267774] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_2_6_2_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.l suffix486 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_2_6_2_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.r suffix487 = some suffix509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_6.r.r T5_2.r.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2021137109830459390, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix509
  | decide +kernel

theorem ok_root_2_6_2_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.l suffix509 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_2_6_2_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.r suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.l T5_2.r.r ([1705115923623194038] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_2_6_2_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.l ([2640967281418842046] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_6_2_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.r suffix512 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_6.r.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_6.r.r T5_2.r.r ([0, 1, 1069845163588898814, 1, 1254290421326950398, 9, 1371050034445733414, 1901955735087804014, 1433748731536862934, 1, 1, 1, 9, 1141313964654104486, 1, 1858528642152197950, 2371499083352190806, 2074710108748214270, 9, 2452062834350632294, 2227146813082029446, 9, 1, 1, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_2_6_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_6.r T5_2.r suffix144 = some suffix537 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_10.l T3_2.l T4_6.r T5_2.r suffix145 = some suffix537
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix327)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix320)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix260)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix195)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix169)
            · exact ok_root_2_6_2_b19_b0
            · exact ok_root_2_6_2_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix227)
            · exact ok_root_2_6_2_b19_b2
            · exact ok_root_2_6_2_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix286)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix261)
            · exact ok_root_2_6_2_b19_b4
            · exact ok_root_2_6_2_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix287)
            · exact ok_root_2_6_2_b19_b6
            · exact ok_root_2_6_2_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix322)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
            · exact ok_root_2_6_2_b19_b8
            · exact ok_root_2_6_2_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix323)
            · exact ok_root_2_6_2_b19_b10
            · exact ok_root_2_6_2_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix325)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
            · exact ok_root_2_6_2_b19_b12
            · exact ok_root_2_6_2_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix326)
            · exact ok_root_2_6_2_b19_b14
            · exact ok_root_2_6_2_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix484)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix420)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix354)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix328)
            · exact ok_root_2_6_2_b19_b16
            · exact ok_root_2_6_2_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_2_6_2_b19_b18
            · exact ok_root_2_6_2_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix450)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix421)
            · exact ok_root_2_6_2_b19_b20
            · exact ok_root_2_6_2_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
            · exact ok_root_2_6_2_b19_b22
            · exact ok_root_2_6_2_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix509)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix486)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix485)
            · exact ok_root_2_6_2_b19_b24
            · exact ok_root_2_6_2_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix487)
            · exact ok_root_2_6_2_b19_b26
            · exact ok_root_2_6_2_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix511)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix510)
            · exact ok_root_2_6_2_b19_b28
            · exact ok_root_2_6_2_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_2_6_2_b19_b30
            · exact ok_root_2_6_2_b19_b31

theorem ok_root_2_6_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_6.l T5_2.l suffix537 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_2_6_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_6.l T5_2.r suffix537 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_6.l T5_2.r ([1830935221034113546] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_2_6_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_6.r T5_2.l suffix538 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_2_6_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_6.r T5_2.r suffix538 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_6.r T5_2.r ([0, 5, 2558051452785851378, 1999684573289511386, 1130481928286174918, 2533162416879630770, 3351651980836043822, 3248087451607881838, 3243764232017065826, 2469910364791081898] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_6_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_6.l T5_2.l suffix548 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_6_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_6.l T5_2.r suffix548 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_6_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_6.r T5_2.l suffix548 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_6_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_6.r T5_2.r suffix548 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_6.r T5_2.r ([1254378012965687294] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_6_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_6.l T5_2.l suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_6_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_6.l T5_2.r suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_6_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_6.r T5_2.l suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_6_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_6.r T5_2.r suffix549 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_6.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_6_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_10.v).add T3_2.v).add T4_6.v).add T5_2.v) T1_11 T2_10 T3_2 T4_6 T5_2 suffix107 = some suffix549 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_10 T3_2 T4_6 T5_2 suffix108 = some suffix549
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix109)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix108)
            · exact ok_root_2_6_2_b0
            · exact ok_root_2_6_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix110)
            · exact ok_root_2_6_2_b2
            · exact ok_root_2_6_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_2_6_2_b4
            · exact ok_root_2_6_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_2_6_2_b6
            · exact ok_root_2_6_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_2_6_2_b8
            · exact ok_root_2_6_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_2_6_2_b10
            · exact ok_root_2_6_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_2_6_2_b12
            · exact ok_root_2_6_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_2_6_2_b14
            · exact ok_root_2_6_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix135)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_2_6_2_b16
            · exact ok_root_2_6_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix144)
            · exact ok_root_2_6_2_b18
            · exact ok_root_2_6_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix538)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
            · exact ok_root_2_6_2_b20
            · exact ok_root_2_6_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix538)
            · exact ok_root_2_6_2_b22
            · exact ok_root_2_6_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
            · exact ok_root_2_6_2_b24
            · exact ok_root_2_6_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
            · exact ok_root_2_6_2_b26
            · exact ok_root_2_6_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_2_6_2_b28
            · exact ok_root_2_6_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix549)
            · exact ok_root_2_6_2_b30
            · exact ok_root_2_6_2_b31


end MUB6Joint.Seed0Native.Slab11_10
