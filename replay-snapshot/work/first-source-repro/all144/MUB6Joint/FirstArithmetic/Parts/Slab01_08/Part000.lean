import MUB6Joint.FirstArithmetic.Parts.Slab01_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_8.v).add v.v) T1_1 T2_8 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_0.v).add v.v) T1_1 T2_8 T3_0 v L5

noncomputable def run_root_0_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_0.v).add T4_0.v).add v.v) T1_1 T2_8 T3_0 T4_0 v

theorem ok_root_0_0_0 : run_root_0_0 T5_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_0_1 : run_root_0_0 T5_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_0_2 : run_root_0_0 T5_2 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_0_3 : run_root_0_0 T5_3 suffix0 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_3 ([0, 5, 5, 2227823358454538078, 5, 2660020951890008802, 5, 3466977471428041974] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_0_4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.l T4_0.l T5_4.l suffix9 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.l T4_0.l T5_4.l ([1812807670193724098] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_0_4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.l T4_0.l T5_4.r suffix10 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.l T4_0.l T5_4.r ([754787329985485250] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_0_0_4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.l T4_0.r T5_4.l suffix11 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.l T4_0.r T5_4.l ([565706625139088678] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_0_0_4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.l T4_0.r T5_4.r suffix12 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.l T4_0.r T5_4.r ([7383043397311186] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_0_0_4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.r T4_0.l T5_4.l suffix13 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.r T4_0.l T5_4.l ([0, 9, 5, 1308254583876754410, 1622943118598872374, 5, 5, 1776743379904764626, 5, 5, 2118559125536250810, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_0_4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.r T4_0.l T5_4.r suffix26 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.r T4_0.l T5_4.r ([0, 646208164798143306, 9, 9, 9, 1263350915679656378, 565372486770948010, 9, 1586976452828469802, 9, 1398704851432511970, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_0_0_4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.r T4_0.r T5_4.l suffix39 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.l T3_0.r T4_0.r T5_4.l ([0, 1, 466547620634959262, 1, 691260567628865534, 250584801643393022, 1741154051904511206, 1151218003321297974, 8108548458454774, 2164298061050814222, 0, 1983934431915679070, 1650650802559130742, 1, 1070258153376980454, 1, 2118558421346164126, 1, 1560727535963086798, 1740845794329631846, 1290943168044342662, 2127820629888474446, 1, 2110096828350340382, 1776822020856617998, 1705335699709894310, 1210001760303717758, 2596097984630365790, 2289756831226010918, 1, 1777032319345893214, 5, 1858000991526329374, 1, 1435146359823932718, 5, 2262999030269222134, 1, 1885224220636487294, 1, 0, 1, 21, 1, 1, 1, 1, 188779749026406398, 21, 1, 1219399465644572670, 1, 729219537137430526, 728859611901206286, 1, 1345517736163590142, 1345022003211410330, 1642153286981131470, 701845917363494910] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_0_0_4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.r T4_0.r T5_4.r suffix98 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.l T3_0.r T4_0.r T5_4.r ([0, 21, 6625979104058710, 21, 21, 250294978721709254, 223600068366703394, 21, 21, 0, 1191284061792901962, 21, 21, 1659086179137494070, 9, 772589406929296982, 21, 1380558150800776074, 9, 21, 9, 9, 1164551910347251142, 21, 1335487305162431138, 691525949665056930, 503060374375898082, 21, 1848316614080994170, 1352903655875238082, 423, 427, 1515745355881257754, 1060926195215899082, 953331989627280398, 21, 1920681856399842242, 9, 1362824720268926246, 601796175682607938, 6899250777622506, 0, 21, 21, 21, 423, 21, 21, 21, 260564115255205878, 21, 21, 21, 638053928423922410, 827010963499654058, 268503423853885722, 8010813210836182] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.l T4_0.l T5_4.l suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.l T4_0.l T5_4.r suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.l T4_0.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.l T4_0.r T5_4.l suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.l T4_0.r T5_4.r suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.r T4_0.l T5_4.l suffix155 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.r T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_0_0_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.r T4_0.l T5_4.r suffix155 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.r T4_0.l T5_4.r ([1191890374239615210] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_0_0_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.r T4_0.r T5_4.l suffix156 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.l T2_8.r T3_0.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_0_0_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.r T4_0.r T5_4.r suffix156 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.l T2_8.r T3_0.r T4_0.r T5_4.r ([125104138107107682] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_0_0_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.l T4_0.l T5_4.l suffix157 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.l T4_0.l T5_4.l ([0, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_0_0_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.l T4_0.l T5_4.r suffix162 = some suffix163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.l T4_0.l T5_4.r ([2119773832150521250] ++ tail) = some tail from by
      intro tail
      rfl) suffix163
  | decide +kernel

theorem ok_root_0_0_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.l T4_0.r T5_4.l suffix163 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.l T4_0.r T5_4.l ([0, 5, 1408240283342084698, 1886039915314026650] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_0_0_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.l T4_0.r T5_4.r suffix167 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.l T4_0.r T5_4.r ([422915601535604378] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_0_0_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.r T4_0.l T5_4.l suffix168 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.r T4_0.l T5_4.l ([0, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 2766725173150227322, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3036888374192380634, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 2740267143395285210, 5, 5, 3500644760807283154, 5, 5, 5, 5, 5, 3361834492472858170, 4581205128857524082, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_0_0_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.r T4_0.l T5_4.r suffix246 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.r T4_0.l T5_4.r ([0, 5, 1758931716946270154, 1043044636169409602, 2604570289434007370, 9, 0, 5, 9, 1947554693752297762, 1506193688663979754, 9, 9, 2487361723057576346, 2118119776932247314, 9, 9, 5, 9, 9, 9, 2406710096743635554, 9, 5, 2136328140459627850, 2109710840407005154, 1650361910996112610, 2928384736214841306, 9, 2766514634339915858, 2334266333975860554, 5, 9, 5, 1758702817217877850, 5, 9, 2586871708359072170, 2262569044743894890, 1722357528656565254, 5, 1281910689371264714, 2128155731910727874, 1632795301481961026, 2704467882514846810, 2335753383740183626, 1, 3199177583556039630, 1, 0, 5, 1, 2361956713579419002, 1857615875692433758, 3225516844404561450, 2847355634101072798, 3225758805681911290, 2649465767557165670, 5, 5, 5, 1884909404789151058, 5, 5, 2866086114957990018, 2505781145657111930, 1, 1, 2929507693683200006, 1, 3671206202006238070, 1, 4067716680829677894, 1, 5, 1, 5, 1, 1, 3388477335102559810, 2884118879117251134, 2407247710635892742, 5, 1750663407096304550, 2623859571172578962, 2182639187969331846] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_0_0_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.r T4_0.r T5_4.l suffix332 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.l T3_0.r T4_0.r T5_4.l ([0, 5, 0, 5, 5, 17, 593585687169604418, 5, 1498012723915528938, 1399487341646585158, 890699795117644794, 5, 5, 5, 5, 1192269120087792654, 5, 5, 17, 17, 5, 1570263977819118130, 1462894072199912758, 846112639644867418, 17, 5, 5, 17, 17, 1643310666414563262, 567223653389835830, 2741040347831344694, 0, 5, 427, 1858634017172102822, 427, 2794300322753814078, 427, 2497730966219579390, 423, 5, 5, 5, 1552380721773944046, 5, 2416182990125145262, 2425787721667583870, 2056492939063860798, 5, 431, 2048115028711710430, 435, 3100606566752067142, 435, 2813176329133162494, 435, 5, 5, 5, 1669716230119890094, 5, 2614420504068496478, 2660159486773174206, 2281892745138150942, 2408587054352818174, 0, 1328031583173009406, 351278873985711958, 954760552936411078, 441350728277585294, 2084046260843479038, 423, 1, 900716962103816094, 1436021071714246654, 828229117353664238, 1, 1507911170810757118, 1053680883150770174, 1490627336101068798, 882703655169367310, 17, 17, 2336546790516600830, 423, 1958578848750612142, 1454378430121659646, 17, 936746550741319318, 17, 2282468368324378622, 1715490057777217534, 17, 1337566023181111022, 5, 2182805204263508890, 1490556324751089438, 2813631049643334506, 0, 5, 5, 17, 17, 5, 1660718887798315234, 1526718693990497582, 945755033981811122, 17, 5, 5, 17, 17, 5, 1134907060430050658, 5, 1823887185489696106, 2004100176394947186, 1481683277194888946, 5, 5, 17, 17, 2480962475282808006, 1751898906625424058, 3673870229374508470, 0, 2786050162202516622, 431, 2391153747695771534, 431, 3663635426901499510, 431, 3317913471811166206, 431, 5, 5, 5, 1814315219980131414, 5, 459, 3011730279132938238, 2642589518376476198, 3565718134247660566, 431, 2805335422137543658, 431, 4609566861632568806, 431, 3809047636872736246, 431, 5, 5, 5, 2130200503068826338, 5, 471, 3575124039196671998, 3476775223720779294, 3021173428730744118, 0, 1922849814678523246, 1364588806079703738, 17, 17, 2651983464510435006, 435, 9, 1895414688874334914, 17, 17, 2562043199263506430, 2058141774740602598, 17, 17, 9, 1904642460469299290, 17, 9, 2534749879740762434, 9, 9, 17, 17, 2868428702169460342, 2481436253126118430, 17, 5, 2795747640178907714, 2454458594029698050] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_0_0_4_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.l suffix523 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.l ([0, 746246494989850946, 21, 1043246378425260394, 385879781381510994, 179342783323052594, 21, 5, 1290917587349150258, 845167177064519906, 719501522945186538, 21, 674466286956189698, 17, 1034485753087793170, 332136073788503314, 8742988226304170, 8373647019161042, 17, 5, 836362511203702698, 692796764666731050, 8470138156283906] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_0_0_4_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.r suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.r ([7916045176722682] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_0_0_4_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.l suffix547 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.l ([8443267960863266] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_0_0_4_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.r suffix548 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_0_0_4_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.l suffix548 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.l ([0, 427, 745718962192389914, 427, 7933516541622154, 427, 427, 423, 427, 1623919767888861842, 1160111051719579882, 1052587189000477570, 332183395612236178, 2082881845980044082, 1614499230276131114, 427, 427, 427, 691949003926934570, 427, 8338531567899874, 427, 427, 427, 427, 1732146982216014290, 1218833961950648218, 1097917982979398338, 251523531643295746, 459, 459, 459, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_0_0_4_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.r suffix581 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.r ([0, 250385100020667374, 21, 1087332715429098486, 736149088065093934, 7331147899454294, 21, 493710888709133978, 21, 9, 9, 7585839895230050, 21, 565769100845879726, 1, 8021975424901686, 1209018252845670582, 1159610477586612230, 259770513199464454, 619794282515472390, 484932731478791266, 205701033350599126, 8153590808638722, 21, 1299388719849559162, 943666317076038078, 7951264177075038, 7700781483958478] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_0_0_4_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.l suffix609 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.l ([0, 8698057970293578, 21, 21, 423, 423, 234184947741781094, 21, 8820928939072814, 21, 17, 387087168381656966, 8433798103194298, 333263873980632550, 21, 243193230036134282, 8681036839732770, 360286484624017794, 21, 423, 427, 756602572775295602, 135106537549059794, 333264871057980330, 8759910155098226, 17, 17, 459, 427, 783623904997157934, 189149433145968922] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_0_0_4_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.r suffix640 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.r ([0, 21, 21, 21, 8276528541245990, 21, 21, 21, 8408118318564634, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_0_0_4_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.l suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.l ([1219203040880367978] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_0_0_4_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.r suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.r ([269238640331200322] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_0_0_4_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.l suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_0_0_4_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.r suffix654 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_0_0_4_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.l suffix654 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.l ([0, 5, 1380831070160689634, 1309186548398300106, 827398566480714378, 2101072011605318546, 1740784428281502258, 1705265305829252254, 1182918590613953298, 9, 1795345991390469278, 1408071977444318090, 5, 1462019085989583146, 1390436093819624290, 872658974644640186, 5, 1875998013109836146, 1849556398413716534, 1300223355743377970, 5, 5, 17, 17, 5, 5, 5, 1525315109801433866] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_0_0_4_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.r suffix682 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.r ([283003452488889670] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_0_0_4_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.l suffix683 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.l ([0, 17, 17, 1026061616690503278, 170607030598376606, 17, 21, 764721275338759342, 17, 17, 1143533404281642542, 180115701317508018, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_0_0_4_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.r suffix699 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.l T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.r ([8284050457626514] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_0_0_4_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.l suffix700 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.l ([1535296127589422098] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_0_0_4_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.r suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.l T5_4.r.r ([999112591434481670] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_0_0_4_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.l suffix702 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.l ([918733410297841258] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_0_0_4_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.r suffix703 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.l T4_0.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_0_0_4_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.l suffix703 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.l ([0, 431, 1151474546470883590, 431, 404919344055312774, 431, 447, 431, 443, 459, 1237174193825518882, 1089535546394417506, 135107721132463346, 459, 459, 459, 459, 431, 1813441602763194374, 431, 1246854532523622406, 431, 447, 431, 447, 2102203477122880970, 1327849362797375494, 1481683024810407546, 828661916864127470, 459, 459, 459, 447] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_0_0_4_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.r suffix736 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.l T5_4.r.r ([0, 1, 485482657285849094, 1758615392606937094, 1, 1227938320796385286, 1, 647300087210774862, 1, 8567384815239638, 1, 1452687364048326926, 1, 476545638806683654, 764252423813365766, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1444506712339054598, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_0_0_4_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.l suffix762 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.l ([0, 810646739510937402, 243193852610438022, 17, 342272571337590050, 435, 443, 1418244715642333274, 729528894204974314, 17, 270215073074980450, 17, 459, 443, 1202458712831412834, 675538201035204418, 1337541438336697578, 828661709092852022, 17, 17, 447, 443, 1868323203402897122, 1409185272406135766, 17, 17, 463, 447, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_0_0_4_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.r suffix792 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.l T3_0.r.r T4_0.r.r T5_4.r.r ([0, 8743124711825606, 575782823260377094, 800456926678953990, 144096793116799262, 21, 8769187109249958, 8936209781146038, 125458217624551430, 126099682537423870, 21, 1, 1363613312662081542, 1, 1017372611975311574, 306244368135069950, 819390413343211526, 1, 639510005245440534, 459049700662194182] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_0_0_4_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.l suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.l ([1733031298345211722] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_0_0_4_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.r suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.l T5_4.r.r ([801305725690188590] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_0_0_4_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.l suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_0_0_4_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.r suffix815 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.l.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.l T4_0.r.r T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_0_0_4_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.l suffix815 = some suffix847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.l ([0, 5, 1525280707197278210, 17, 846042185949255794, 5, 2038285989465561146, 2029999390290090922, 1905019935294879094, 5, 5, 17, 17, 5, 5, 5, 1633621403049663074, 5, 1597721171715954130, 17, 17, 5, 2290777951353968098, 2336864134437542570, 459, 5, 17, 17, 5, 5, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix847
  | decide +kernel

theorem ok_root_0_0_4_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.r suffix847 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.l.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.l T5_4.r.r ([0, 953500116793169242, 1, 8681322155423026, 8338403352204046, 1497942682826274042, 1133160342894613070, 377756229050569794, 8250511779000486, 5, 17, 1660124538811193282, 9, 1061827562646280210, 233429891985470666, 1, 17, 1687393213511717206, 1, 693448213239902214, 1, 17, 17, 1768457332200576482, 1, 1053357096814253506, 143938810944901374] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_0_0_4_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.l suffix874 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.l.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.l ([0, 17, 17, 1382602372995677462, 720574052842518890, 17, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_0_0_4_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.r suffix888 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_0.r.r.v).add T4_0.r.r.v).add T5_4.r.r.v) T1_1.r.r T2_8.l.r T3_0.r.r T4_0.r.r T5_4.r.r ([0, 17, 36027721659295090, 8522691176497878, 17, 17, 17, 17, 17, 621495616762872598, 251981090848489478, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_0_0_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.l T3_0.r T4_0.r T5_4.r suffix522 = some suffix903 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_1.r T2_8.l T3_0.r T4_0.r T5_4.r suffix523 = some suffix903
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix700)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix651)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix547)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
            · exact ok_root_0_0_4_b23_b0
            · exact ok_root_0_0_4_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix548)
            · exact ok_root_0_0_4_b23_b2
            · exact ok_root_0_0_4_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix609)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix581)
            · exact ok_root_0_0_4_b23_b4
            · exact ok_root_0_0_4_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix640)
            · exact ok_root_0_0_4_b23_b6
            · exact ok_root_0_0_4_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix654)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix653)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix652)
            · exact ok_root_0_0_4_b23_b8
            · exact ok_root_0_0_4_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix654)
            · exact ok_root_0_0_4_b23_b10
            · exact ok_root_0_0_4_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix683)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix682)
            · exact ok_root_0_0_4_b23_b12
            · exact ok_root_0_0_4_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix699)
            · exact ok_root_0_0_4_b23_b14
            · exact ok_root_0_0_4_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix812)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix702)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix701)
            · exact ok_root_0_0_4_b23_b16
            · exact ok_root_0_0_4_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix703)
            · exact ok_root_0_0_4_b23_b18
            · exact ok_root_0_0_4_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix736)
            · exact ok_root_0_0_4_b23_b20
            · exact ok_root_0_0_4_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix792)
            · exact ok_root_0_0_4_b23_b22
            · exact ok_root_0_0_4_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix815)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix814)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix813)
            · exact ok_root_0_0_4_b23_b24
            · exact ok_root_0_0_4_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix815)
            · exact ok_root_0_0_4_b23_b26
            · exact ok_root_0_0_4_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix874)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix847)
            · exact ok_root_0_0_4_b23_b28
            · exact ok_root_0_0_4_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
            · exact ok_root_0_0_4_b23_b30
            · exact ok_root_0_0_4_b23_b31

theorem ok_root_0_0_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.l T4_0.l T5_4.l suffix903 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_0_0_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.l T4_0.l T5_4.r suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.l T4_0.l T5_4.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_0_0_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.l T4_0.r T5_4.l suffix904 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_0_0_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.l T4_0.r T5_4.r suffix904 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.l.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_0_0_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.r T4_0.l T5_4.l suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.r T4_0.l T5_4.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_0_0_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.r T4_0.l T5_4.r suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.l.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.r T4_0.l T5_4.r ([2309126300557645418] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_0_0_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.r T4_0.r T5_4.l suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.l.v) T1_1.r T2_8.r T3_0.r T4_0.r T5_4.l ([2670200480965073106] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_0_0_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.r T4_0.r T5_4.r suffix907 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_0.r.v).add T4_0.r.v).add T5_4.r.v) T1_1.r T2_8.r T3_0.r T4_0.r T5_4.r ([0, 1651538898800613906, 890589270094387274, 747260515520093138, 8486051845257506, 5, 1471971410422273466, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_0_0_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_0.v).add T4_0.v).add T5_4.v) T1_1 T2_8 T3_0 T4_0 T5_4 suffix8 = some suffix916 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_8 T3_0 T4_0 T5_4 suffix9 = some suffix916
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix157)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix13)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix11)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix10)
            · exact ok_root_0_0_4_b0
            · exact ok_root_0_0_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix12)
            · exact ok_root_0_0_4_b2
            · exact ok_root_0_0_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix39)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix26)
            · exact ok_root_0_0_4_b4
            · exact ok_root_0_0_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix98)
            · exact ok_root_0_0_4_b6
            · exact ok_root_0_0_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
            · exact ok_root_0_0_4_b8
            · exact ok_root_0_0_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
            · exact ok_root_0_0_4_b10
            · exact ok_root_0_0_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix155)
            · exact ok_root_0_0_4_b12
            · exact ok_root_0_0_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
            · exact ok_root_0_0_4_b14
            · exact ok_root_0_0_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix168)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix163)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
            · exact ok_root_0_0_4_b16
            · exact ok_root_0_0_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix167)
            · exact ok_root_0_0_4_b18
            · exact ok_root_0_0_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix332)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix246)
            · exact ok_root_0_0_4_b20
            · exact ok_root_0_0_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix522)
            · exact ok_root_0_0_4_b22
            · exact ok_root_0_0_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_0_0_4_b24
            · exact ok_root_0_0_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
            · exact ok_root_0_0_4_b26
            · exact ok_root_0_0_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
            · exact ok_root_0_0_4_b28
            · exact ok_root_0_0_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix907)
            · exact ok_root_0_0_4_b30
            · exact ok_root_0_0_4_b31


end MUB6Joint.Seed0Native.Slab01_08
